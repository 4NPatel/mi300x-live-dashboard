#!/usr/bin/env python3
"""
MI300X 32-Way Live Telemetry Collector & GitHub Pages Publisher
Tracks final_paper_suite_* (2 page sizes x 4 benchmarks x 4 configs = 32 runs),
including live Stage 2 calibration progress on mrt_45ms.
Read-only, zero-interference daemon (runs at nice 19, incremental log tailing).
"""
import argparse
import glob
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import time
import urllib.request
from datetime import datetime, timezone

HOME = os.path.expanduser("~")
POINTER_FILE = os.path.join(HOME, ".last_final_paper_suite")

PAGE_SIZES = ("64kb", "2mb")
BENCHMARKS = ("atax", "bicg", "kmeans", "polybench_mvt")
CONFIGS = ("sram", "uniform", "mrt_100us", "mrt_45ms")

PORT_RE = re.compile(r"http://localhost:(\d+)")
TS_RE = re.compile(r"^\[(\d+\.\d+)s\]", re.M)
FILL_RE = re.compile(r"L3TLB\s+(?:SRAM|UNIFORM STT-RAM)\s+FILL:")
STEER_RE = re.compile(r"L3TLB\s+STEER:\s*Page\s+([0-9a-fA-F]+).*?Zone\s+([01])")
LAT_RE = re.compile(r"Latency:\s*(\d+)\s*cycles")
MIG_EVENT_RE = re.compile(r"MIGRAT|SWAP|PROMOTE|RETENTION", re.I)

TEL_WR_RE = re.compile(r"ZoneWrites\s*:\s*Z0=(\d+),\s*Z1=(\d+)")
TEL_WRCYC_RE = re.compile(r"ZoneWriteCycles\s*:\s*Z0=(\d+),\s*Z1=(\d+)")
TEL_UNICYC_RE = re.compile(r"UniformWriteCycles\s*:\s*(\d+)")
TEL_MIG_RE = re.compile(
    r"ProactiveMigrations\s*:\s*(\d+)\s*\(Z0_swap=(\d+),\s*Z1_mig=(\d+),\s*BankCycles=(\d+)\)"
)
TEL_RET_RE = re.compile(r"RetentionFailures\s*:\s*(\d+)")
TEL_STALL_RE = re.compile(r"BankStalls\s*:\s*Read=(\d+),\s*Write=(\d+)")


def resolve_suite_dir(override=""):
    if override and os.path.isdir(override):
        return os.path.realpath(override)
    if os.path.isfile(POINTER_FILE):
        p = open(POINTER_FILE).read().strip()
        if p and os.path.isdir(p):
            return os.path.realpath(p)
    cands = sorted(
        glob.glob(os.path.join(HOME, "23bec118/src/research/final_paper_suite_*")),
        key=os.path.getmtime,
        reverse=True,
    )
    if cands:
        return os.path.realpath(cands[0])
    return os.path.realpath(os.path.join(HOME, "23bec118/src/research/runs_16way_ab"))


class IncrementalLogTracker:
    """Tracks log growth, unique pages, & L3 TLB events in O(delta) without re-reading multi-GB logs."""

    def __init__(self):
        self.state = {}

    def inspect(self, path, now_ts):
        if not os.path.isfile(path):
            return {
                "size_mb": 0.0,
                "port": None,
                "log_vtime_ms": None,
                "fills_est": 0,
                "z0_steers": 0,
                "z1_steers": 0,
                "uniq_pages": 0,
                "mig_events": 0,
                "last_latency_cyc": None,
                "mb_per_hr": 0.0,
                "recent_lines": [],
                "tel": None,
                "err": None,
            }

        sz = os.path.getsize(path)
        st = self.state.get(path)
        if st is None or sz < st["offset"]:
            st = {
                "offset": 0,
                "port": None,
                "fills_est": 0,
                "z0_steers": 0,
                "z1_steers": 0,
                "pages": set(),
                "mig_events": 0,
                "last_latency_cyc": None,
                "prev_sz": sz,
                "prev_ts": now_ts,
                "mb_per_hr": 0.0,
                "initialized": False,
            }
            self.state[path] = st

        with open(path, "rb") as f:
            if st["port"] is None and sz > 0:
                head = f.read(min(8192, sz)).decode("utf-8", errors="replace")
                m = PORT_RE.search(head)
                if m:
                    st["port"] = int(m.group(1))

            if not st["initialized"]:
                if sz <= 8 * 1024 * 1024:
                    f.seek(0)
                    chunk = f.read().decode("utf-8", errors="replace")
                    st["fills_est"] = len(FILL_RE.findall(chunk))
                    for pg_hex, z in STEER_RE.findall(chunk):
                        val = int(pg_hex, 16)
                        if val <= 0x10000000000:
                            st["pages"].add(val)
                        if z == "0":
                            st["z0_steers"] += 1
                        else:
                            st["z1_steers"] += 1
                    st["mig_events"] = len(MIG_EVENT_RE.findall(chunk))
                else:
                    f.seek(0)
                    head_c = f.read(2 * 1024 * 1024).decode("utf-8", errors="replace")
                    sample_sz = min(2 * 1024 * 1024, sz)
                    f.seek(sz - sample_sz)
                    tail_c = f.read(sample_sz).decode("utf-8", errors="replace")
                    for c_part in (head_c, tail_c):
                        for pg_hex, _ in STEER_RE.findall(c_part):
                            val = int(pg_hex, 16)
                            if val <= 0x10000000000:
                                st["pages"].add(val)
                    s_fills = len(FILL_RE.findall(tail_c))
                    st["fills_est"] = int(round((s_fills / max(sample_sz, 1)) * sz))
                    z0_t = sum(1 for _, z in STEER_RE.findall(tail_c) if z == "0")
                    z1_t = sum(1 for _, z in STEER_RE.findall(tail_c) if z == "1")
                    st["z0_steers"] = int(round((z0_t / max(sample_sz, 1)) * sz))
                    st["z1_steers"] = int(round((z1_t / max(sample_sz, 1)) * sz))
                st["offset"] = sz
                st["initialized"] = True
            else:
                delta = sz - st["offset"]
                if delta > 0:
                    read_len = min(delta, 2 * 1024 * 1024)
                    f.seek(sz - read_len)
                    chunk = f.read(read_len).decode("utf-8", errors="replace")
                    scale = delta / read_len
                    st["fills_est"] += int(round(len(FILL_RE.findall(chunk)) * scale))
                    z0_d, z1_d = 0, 0
                    for pg_hex, z in STEER_RE.findall(chunk):
                        val = int(pg_hex, 16)
                        if val <= 0x10000000000:
                            st["pages"].add(val)
                        if z == "0":
                            z0_d += 1
                        else:
                            z1_d += 1
                    st["z0_steers"] += int(round(z0_d * scale))
                    st["z1_steers"] += int(round(z1_d * scale))
                    st["mig_events"] += int(round(len(MIG_EVENT_RE.findall(chunk)) * scale))
                    st["offset"] = sz

                dt = now_ts - st["prev_ts"]
                if dt >= 10.0:
                    d_mb = (sz - st["prev_sz"]) / (1024 * 1024)
                    st["mb_per_hr"] = round(max(0.0, d_mb * (3600.0 / dt)), 2)
                    st["prev_sz"] = sz
                    st["prev_ts"] = now_ts

            tail_sz = min(98304, sz)
            f.seek(max(0, sz - tail_sz))
            tail = f.read(tail_sz).decode("utf-8", errors="replace")

        ts_all = TS_RE.findall(tail)
        log_vtime_ms = float(ts_all[-1]) * 1e3 if ts_all else None

        lats = LAT_RE.findall(tail)
        if lats:
            st["last_latency_cyc"] = int(lats[-1])

        tel = None
        if "L3 TLB TELEMETRY" in tail:
            w = TEL_WR_RE.search(tail)
            wc = TEL_WRCYC_RE.search(tail)
            uc = TEL_UNICYC_RE.search(tail)
            mg = TEL_MIG_RE.search(tail)
            rf = TEL_RET_RE.search(tail)
            st_m = TEL_STALL_RE.search(tail)
            tel = {
                "z0_writes": int(w.group(1)) if w else 0,
                "z1_writes": int(w.group(2)) if w else 0,
                "write_cycles": (
                    (int(wc.group(1)) + int(wc.group(2)) if wc else 0)
                    + (int(uc.group(1)) if uc else 0)
                ),
                "migrations": int(mg.group(1)) if mg else 0,
                "z0_swaps": int(mg.group(2)) if mg else 0,
                "z1_migs": int(mg.group(3)) if mg else 0,
                "mig_bank_cycles": int(mg.group(4)) if mg else 0,
                "retention_failures": int(rf.group(1)) if rf else 0,
                "read_stalls": int(st_m.group(1)) if st_m else 0,
                "write_stalls": int(st_m.group(2)) if st_m else 0,
            }

        err = None
        for tok in ("Panic:", "panic:", "FATAL", "Mismatch", "ERROR:"):
            if tok in tail:
                for ln in reversed(tail.splitlines()):
                    if tok in ln:
                        err = ln.strip()[:140]
                        break
                break

        recent = [ln.strip() for ln in tail.splitlines() if ln.strip()][-14:]

        return {
            "size_mb": round(sz / (1024 * 1024), 2),
            "port": st["port"],
            "log_vtime_ms": round(log_vtime_ms, 4) if log_vtime_ms is not None else None,
            "fills_est": st["fills_est"],
            "z0_steers": st["z0_steers"],
            "z1_steers": st["z1_steers"],
            "uniq_pages": len(st["pages"]),
            "mig_events": st["mig_events"],
            "last_latency_cyc": st["last_latency_cyc"],
            "mb_per_hr": st["mb_per_hr"],
            "recent_lines": recent,
            "tel": tel,
            "err": err,
        }


def query_rtm_now_ms(port):
    if not port:
        return None
    try:
        with urllib.request.urlopen(f"http://localhost:{port}/api/now", timeout=0.6) as resp:
            d = json.loads(resp.read().decode("utf-8", errors="replace"))
            if d.get("now") is not None:
                return float(d["now"]) / 1e9
    except Exception:
        return None
    return None


def parse_etime_hours(etime_s):
    if not etime_s or etime_s == "-":
        return 0.0
    days = 0
    if "-" in etime_s:
        d_part, etime_s = etime_s.split("-", 1)
        days = int(d_part)
    parts = [int(x) for x in etime_s.split(":")]
    if len(parts) == 3:
        h, m, s = parts
    elif len(parts) == 2:
        h, m, s = 0, parts[0], parts[1]
    else:
        return 0.0
    return days * 24.0 + h + m / 60.0 + s / 3600.0


def get_live_procs(suite_dir):
    out = subprocess.check_output(
        ["ps", "-eo", "pid=,pcpu=,rss=,etime=,args="], text=True, errors="replace"
    )
    bin_marker = os.path.join(suite_dir, "binaries")
    procs_by_cwd = {}
    for line in out.splitlines():
        parts = line.strip().split(None, 4)
        if len(parts) < 5:
            continue
        pid_s, pcpu, rss_kb, etime, args = parts
        if bin_marker not in args:
            continue
        try:
            pid = int(pid_s)
            cwd = os.path.realpath(os.readlink(f"/proc/{pid}/cwd"))
        except OSError:
            continue
        procs_by_cwd[cwd] = {
            "pid": pid,
            "pcpu": float(pcpu),
            "rss_gb": round(int(rss_kb) / (1024 * 1024), 2),
            "etime": etime,
            "etime_hr": round(parse_etime_hours(etime), 3),
        }
    return procs_by_cwd


def read_sqlite_metrics(workdir):
    dbs = glob.glob(os.path.join(workdir, "*.sqlite3"))
    if not dbs:
        return None, None
    db = max(dbs, key=os.path.getmtime)
    try:
        conn = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
        cols = [r[1] for r in conn.execute("PRAGMA table_info(mgpusim_metrics)").fetchall()]
        loc_c = next((x for x in cols if x.lower() in ("location", "where", "wherecol", "component")), cols[1])
        what_c = next((x for x in cols if x.lower() == "what"), cols[2])
        val_c = next((x for x in cols if x.lower() == "value"), cols[-1])
        kt, l2m = None, 0
        for loc, w, v in conn.execute(f"SELECT {loc_c},{what_c},{val_c} FROM mgpusim_metrics"):
            wl = str(w).lower()
            if wl == "kernel_time" and v is not None:
                fv = float(v) * 1e3
                if kt is None or fv > kt:
                    kt = round(fv, 4)
            if "l2tlb" in str(loc).lower() and wl == "miss" and v is not None:
                l2m += int(float(v))
        conn.close()
        return kt, (l2m if l2m > 0 else None)
    except Exception:
        pass
    return None, None


def classify_phase(ps, cfg, state, vtime_ms, size_mb, fills_est, is_cal=False, cal_active=False):
    if state == "DONE":
        return "Completed & Verified"
    if state == "ERROR":
        return "Fault / Panic Detected"
    if state == "FINISHING":
        return "Writing Final Telemetry"
    if state == "WAITING":
        if cal_active:
            return "Awaiting 1-Iter Calibration"
        return "Queued"
    if state != "RUNNING":
        return "Inactive"
    if is_cal:
        if vtime_ms is None and size_mb < 0.05:
            dma_lbl = "1.15 GB DMA" if ps == "2mb" else "40-64 MB DMA"
            return f"Stage 2 Cal: H2D ({dma_lbl})"
        return "Stage 2 Calibrating (1-iter)"
    if vtime_ms is None and size_mb < 0.05:
        dma_lbl = "1.15 GB DMA" if ps == "2mb" else "40-64 MB DMA"
        return f"MemCopyH2D ({dma_lbl})"
    if cfg == "sram" and (size_mb >= 1.0 or fills_est > 1000):
        return "L3 TLB Thrashing (256-entry)"
    if vtime_ms is not None and vtime_ms >= 150.0:
        return "Target Met (>=150ms VTime)"
    if cfg.startswith("mrt") and vtime_ms is not None and vtime_ms >= 45.0:
        return "Kernel Active (>45ms Retention)"
    return "Kernel Active"


def get_host_health():
    l1, l5, l15 = os.getloadavg()
    mem = {}
    with open("/proc/meminfo") as f:
        for ln in f:
            k, v = ln.split(":", 1)
            mem[k.strip()] = int(v.split()[0]) / (1024 * 1024)
    tot_ram = round(mem.get("MemTotal", 0.0), 1)
    avail_ram = round(mem.get("MemAvailable", 0.0), 1)
    used_ram = round(tot_ram - avail_ram, 1)

    du = shutil.disk_usage(HOME)
    disk_total_gb = round(du.total / (1024 ** 3), 1)
    disk_used_gb = round(du.used / (1024 ** 3), 1)
    disk_free_gb = round(du.free / (1024 ** 3), 1)

    return {
        "hostname": os.uname().nodename,
        "cpu_count": os.cpu_count() or 1,
        "load_1m": round(l1, 2),
        "load_5m": round(l5, 2),
        "load_15m": round(l15, 2),
        "ram_used_gib": used_ram,
        "ram_total_gib": tot_ram,
        "ram_avail_gib": avail_ram,
        "disk_used_gb": disk_used_gb,
        "disk_total_gb": disk_total_gb,
        "disk_free_gb": disk_free_gb,
        "disk_pct": round((du.used / max(du.total, 1)) * 100.0, 1),
    }


def collect_snapshot(tracker, history_buf, suite_override=""):
    now_ts = time.time()
    iso_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    local_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    suite_dir = resolve_suite_dir(suite_override)
    run_root = os.path.join(suite_dir, "runs")
    cal_root = os.path.join(suite_dir, "calibration")
    procs = get_live_procs(suite_dir)

    cal_procs = {}
    for ps in PAGE_SIZES:
        for bench in BENCHMARKS:
            cwd_cal = os.path.realpath(os.path.join(cal_root, f"{ps}_{bench}_mrt45ms_1iter"))
            if cwd_cal in procs:
                cal_procs[(ps, bench)] = (cwd_cal, procs[cwd_cal])

    jobs = []
    for ps in PAGE_SIZES:
        for bench in BENCHMARKS:
            cal_active = (ps, bench) in cal_procs
            cal_wd = os.path.realpath(os.path.join(cal_root, f"{ps}_{bench}_mrt45ms_1iter"))
            cal_lp = os.path.join(cal_wd, f"{bench}_{ps}_mrt_45ms.log")
            cal_rc_p = os.path.join(cal_wd, "rc.txt")

            for cfg in CONFIGS:
                wd = os.path.realpath(os.path.join(run_root, ps, cfg, bench))
                lp = os.path.join(wd, f"{bench}_{ps}_{cfg}.log")
                proc = procs.get(wd)
                is_cal = False

                if proc is None and not os.path.isfile(lp) and cfg == "mrt_45ms":
                    if cal_active:
                        wd, proc = cal_procs[(ps, bench)]
                        lp = cal_lp
                        is_cal = True
                    elif os.path.isfile(cal_rc_p) and open(cal_rc_p).read().strip() != "0":
                        wd, lp, is_cal = cal_wd, cal_lp, True

                linfo = tracker.inspect(lp, now_ts)
                vtime_ms = None
                vsrc = ""
                rate = None
                ktime_ms = None
                l2_miss = None
                state = "WAITING"

                if proc:
                    rtm_ms = query_rtm_now_ms(linfo["port"])
                    if rtm_ms is not None:
                        vtime_ms, vsrc = round(rtm_ms, 3), "R"
                    elif linfo["log_vtime_ms"] is not None:
                        vtime_ms, vsrc = round(linfo["log_vtime_ms"], 3), "L"
                    if vtime_ms is not None and proc["etime_hr"] > 0.005:
                        rate = round(vtime_ms / proc["etime_hr"], 3)
                    state = "FINISHING" if linfo["tel"] else "RUNNING"
                elif linfo["err"] or (is_cal and os.path.isfile(cal_rc_p) and open(cal_rc_p).read().strip() != "0"):
                    state = "ERROR"
                    vtime_ms = linfo["log_vtime_ms"]
                else:
                    kt, l2m = read_sqlite_metrics(wd)
                    l2_miss = l2m
                    if kt is not None or linfo["tel"]:
                        state = "DONE"
                        ktime_ms = kt
                        vtime_ms = kt if kt is not None else linfo["log_vtime_ms"]
                        vsrc = "S" if kt is not None else "L"
                    elif os.path.isfile(lp) and linfo["size_mb"] > 0:
                        state = "STOPPED"
                        vtime_ms = linfo["log_vtime_ms"]

                phase = classify_phase(
                    ps, cfg, state, vtime_ms, linfo["size_mb"], linfo["fills_est"],
                    is_cal=is_cal, cal_active=cal_active
                )
                job_id = f"{ps}/{bench}/{cfg}"
                jobs.append({
                    "id": job_id,
                    "ps": ps,
                    "bench": bench,
                    "cfg": cfg,
                    "state": state,
                    "phase": phase,
                    "is_cal": is_cal,
                    "pid": proc["pid"] if proc else None,
                    "pcpu": round(proc["pcpu"], 1) if proc else 0.0,
                    "rss_gb": proc["rss_gb"] if proc else 0.0,
                    "etime": proc["etime"] if proc else "-",
                    "etime_hr": proc["etime_hr"] if proc else 0.0,
                    "port": linfo["port"],
                    "log_mb": linfo["size_mb"],
                    "log_mb_per_hr": linfo["mb_per_hr"],
                    "vtime_ms": vtime_ms,
                    "vsrc": vsrc,
                    "rate_ms_hr": rate,
                    "ktime_ms": ktime_ms,
                    "uniq_pages": linfo["uniq_pages"],
                    "l2tlb_miss": l2_miss,
                    "fills_est": linfo["fills_est"],
                    "z0_steers": linfo["z0_steers"],
                    "z1_steers": linfo["z1_steers"],
                    "mig_events": linfo["mig_events"],
                    "last_latency_cyc": linfo["last_latency_cyc"],
                    "tel": linfo["tel"],
                    "err": linfo["err"],
                    "recent_lines": linfo["recent_lines"],
                })

    point = {
        "t": iso_utc,
        "v": {j["id"]: j["vtime_ms"] for j in jobs},
        "r": {j["id"]: j["rate_ms_hr"] for j in jobs},
        "rss": round(sum(j["rss_gb"] for j in jobs), 2),
        "cpu": round(sum(j["pcpu"] for j in jobs), 1),
    }
    history_buf.append(point)
    if len(history_buf) > 180:
        del history_buf[:-180]

    summary = {
        "total": len(jobs),
        "running": sum(1 for j in jobs if j["state"] in ("RUNNING", "FINISHING")),
        "done": sum(1 for j in jobs if j["state"] == "DONE"),
        "errors": sum(1 for j in jobs if j["state"] == "ERROR"),
        "calibrating": sum(1 for j in jobs if j.get("is_cal")),
        "total_rss_gib": round(sum(j["rss_gb"] for j in jobs), 2),
        "total_cpu_pct": round(sum(j["pcpu"] for j in jobs), 1),
        "total_log_mb": round(sum(j["log_mb"] for j in jobs), 1),
    }

    return {
        "schema": "mi300x-live-v1",
        "suite_dir": os.path.basename(suite_dir),
        "updated_utc": iso_utc,
        "updated_local": local_str,
        "host": get_host_health(),
        "summary": summary,
        "jobs": jobs,
        "history": history_buf,
    }


def push_telemetry_branch(json_path, repo_url, push_dir):
    """Force-pushes a single-commit orphan 'telemetry' branch (zero git history bloat)."""
    os.makedirs(push_dir, exist_ok=True)
    dst = os.path.join(push_dir, "telemetry.json")
    shutil.copy2(json_path, dst)

    def run_git(*args):
        subprocess.run(
            ["git", "-C", push_dir, *args],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            text=True,
        )

    if not os.path.isdir(os.path.join(push_dir, ".git")):
        run_git("init", "-b", "telemetry")
        run_git("config", "user.name", "MI300X Telemetry Bot")
        run_git("config", "user.email", "telemetry@local.mi300x")
        run_git("remote", "add", "origin", repo_url)
    else:
        run_git("remote", "set-url", "origin", repo_url)

    run_git("checkout", "--orphan", "telemetry_tmp")
    run_git("add", "-f", "telemetry.json")
    run_git("commit", "-m", f"telemetry snapshot {datetime.now(timezone.utc).strftime('%H:%M:%SZ')}")
    run_git("branch", "-M", "telemetry")
    run_git("push", "--force", "origin", "telemetry")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True, help="Output path for local telemetry.json")
    ap.add_argument("--interval", type=int, default=60, help="Seconds between polls")
    ap.add_argument("--repo-url", default="", help="GitHub remote URL for telemetry branch push")
    ap.add_argument("--push-dir", default="/tmp/mi300x_telemetry_git", help="Scratch git repo for orphan push")
    ap.add_argument("--suite-dir", default="", help="Optional override for final_paper_suite_* dir")
    ap.add_argument("--once", action="store_true", help="Run one cycle and exit")
    args = ap.parse_args()

    try:
        os.nice(19)
    except OSError:
        pass

    tracker = IncrementalLogTracker()
    history_buf = []
    if os.path.isfile(args.out):
        try:
            prev = json.load(open(args.out))
            if prev.get("suite_dir") == os.path.basename(resolve_suite_dir(args.suite_dir)):
                history_buf = prev.get("history", [])[-180:]
        except Exception:
            history_buf = []

    while True:
        t0 = time.time()
        snap = collect_snapshot(tracker, history_buf, args.suite_dir)
        tmp = args.out + ".tmp"
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(tmp, "w") as f:
            json.dump(snap, f, separators=(",", ":"))
        os.replace(tmp, args.out)

        push_status = "local-only"
        if args.repo_url:
            try:
                push_telemetry_branch(args.out, args.repo_url, args.push_dir)
                push_status = "pushed->github:telemetry"
            except Exception as e:
                push_status = f"push-error: {e}"

        s = snap["summary"]
        dt_ms = (time.time() - t0) * 1000.0
        print(
            f"[{snap['updated_local']}] {s['running']}/{s['total']} active (cal={s['calibrating']}) | "
            f"{s['done']} done | RSS={s['total_rss_gib']}G | CPU={s['total_cpu_pct']}% | "
            f"cycle={dt_ms:.0f}ms | {push_status}",
            flush=True,
        )
        if args.once:
            break
        time.sleep(max(5, args.interval))


if __name__ == "__main__":
    main()
