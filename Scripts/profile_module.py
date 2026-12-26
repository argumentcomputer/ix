#!/usr/bin/env python3
"""Single-module Lean + Clang deep phase profiler (`Scripts/profile_module.py`).

Runs read-only against `.lake/build` (writes `.c`, `.o`, `.ff.json` strictly to `/tmp`),
captures Lean's `-Dprofiler=true` phase table, Firefox Profiler JSON flamegraph,
`--stats` environment metrics, optional `-Dtrace.profiler.useHeartbeats=true`,
and benchmarks `clang -O3` vs `clang -O0` on the emitted `.c`.

Example:
  python3 Scripts/profile_module.py --dir IxCCAiur IxCCAiur/IxCCAiur/Compression/Groth16X86.lean
  python3 Scripts/profile_module.py --dir IxCC IxCC/IxCC/Xv/Select/Proof/Rules.lean --out /tmp/prof-rules
"""

from __future__ import annotations

import argparse
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

CUMULATIVE_HEADER = "cumulative profiling times:"
PHASE_RE = re.compile(r"^\s+(.+?)\s+([0-9.]+)(ms|s)\s*$")
EVENT_RE = re.compile(r"^\[([^\]]+)\]\s+\[([0-9.]+)(ms|s)\]\s+(.*)$")
STAT_RE = re.compile(r"^(number of [^:]+|direct imports):\s+([0-9]+)")


def to_ms(val: str, unit: str) -> float:
    x = float(val)
    return x * 1000.0 if unit == "s" else x


def run_timed(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> tuple[int, str, str, float, float]:
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    wall_ms = (time.monotonic() - t0) * 1000.0
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    # Note: ru_maxrss is cumulative high-water mark for children; for single-child accuracy use /usr/bin/time if present.
    _ = r0, r1
    return p.returncode, p.stdout, p.stderr, wall_ms, 0.0


def run_with_rss(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> tuple[int, str, str, float, float]:
    """Run subprocess and measure exact wall_ms and peak RSS (MiB) via `/usr/bin/time -f`."""
    time_bin = "/usr/bin/time"
    if not os.path.exists(time_bin):
        return run_timed(cmd, cwd, env)
    with tempfile.NamedTemporaryFile(prefix="ix-rss-", delete=False) as tf:
        rss_file = tf.name
    try:
        t0 = time.monotonic()
        p = subprocess.run(
            [time_bin, "-f", "%M", "-o", rss_file, *cmd],
            cwd=cwd,
            env=env,
            text=True,
            capture_output=True,
        )
        wall_ms = (time.monotonic() - t0) * 1000.0
        rss_mb = 0.0
        try:
            txt = Path(rss_file).read_text(encoding="utf-8").strip().splitlines()
            if txt:
                rss_mb = int(txt[-1].strip()) / 1024.0
        except (OSError, ValueError):
            pass
        return p.returncode, p.stdout, p.stderr, wall_ms, rss_mb
    finally:
        try:
            os.unlink(rss_file)
        except OSError:
            pass


def parse_lean_profile(output: str) -> tuple[dict[str, float], list[dict[str, Any]], dict[str, int]]:
    phases: dict[str, float] = {}
    events: list[dict[str, Any]] = []
    stats: dict[str, int] = {}
    in_cum = False
    for line in output.splitlines():
        if CUMULATIVE_HEADER in line:
            in_cum = True
            continue
        if in_cum:
            m = PHASE_RE.match(line)
            if m:
                phases[m.group(1).strip()] = round(to_ms(m.group(2), m.group(3)), 2)
                continue
            elif line.strip():
                in_cum = False
        ms = STAT_RE.match(line.strip())
        if ms:
            stats[ms.group(1)] = int(ms.group(2))
            continue
        me = EVENT_RE.match(line.strip())
        if me:
            events.append({
                "category": me.group(1),
                "dur_ms": round(to_ms(me.group(2), me.group(3)), 2),
                "detail": me.group(4)[:160],
            })
    events.sort(key=lambda e: e["dur_ms"], reverse=True)
    return phases, events[:25], stats


def find_setup_json(pkg_dir: Path, lean_file: Path) -> Path | None:
    """Locate an existing `.setup.json` for `lean_file` if one has already been built."""
    rel = lean_file.resolve()
    ir_root = pkg_dir / ".lake" / "build" / "ir"
    if not ir_root.is_dir():
        return None
    stem = lean_file.stem
    candidates = list(ir_root.rglob(f"{stem}.setup.json"))
    if len(candidates) == 1:
        return candidates[0]
    for c in candidates:
        parts = c.relative_to(ir_root).with_suffix("").with_suffix("").parts
        if str(rel).endswith("/".join(parts) + ".lean"):
            return c
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description="Deep single-module Lean + Clang phase profiler.")
    ap.add_argument("file", type=Path, help="Path to the .lean file to profile")
    ap.add_argument("--dir", type=Path, default=Path("."), help="Lake package directory (e.g. ., IxCC, IxCK, IxCCAiur)")
    ap.add_argument("--threshold", type=int, default=50, help="Profiler event threshold in ms (default 50)")
    ap.add_argument("--out", type=Path, default=None, help="Directory to save JSON report + .ff.json flamegraph")
    ap.add_argument("--skip-clang", action="store_true", help="Skip clang -O3 vs -O0 benchmark")
    ap.add_argument("--heartbeats", action="store_true", help="Also run deterministic heartbeat profile")
    args = ap.parse_args()

    pkg_dir = args.dir.resolve()
    lean_file = args.file.resolve()
    if not lean_file.is_file():
        raise SystemExit(f"error: file not found: {lean_file}")

    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=pkg_dir, text=True).strip())
    out_dir = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="ix-mod-prof-"))
    out_dir.mkdir(parents=True, exist_ok=True)

    c_out = out_dir / f"{lean_file.stem}.c"
    ff_out = out_dir / f"{lean_file.stem}.ff.json"

    lean_cmd = [
        "lake", "env", "lean",
        "-Dprofiler=true",
        f"-Dprofiler.threshold={args.threshold}",
        "-Dtrace.profiler=true",
        f"-Dtrace.profiler.threshold={args.threshold}",
        f"-Dtrace.profiler.output={ff_out}",
        "--stats",
        "-c", str(c_out),
    ]
    setup = find_setup_json(pkg_dir, lean_file)
    if setup:
        lean_cmd.extend(["--setup", str(setup)])
    lean_cmd.append(str(lean_file))

    rc, stdout, stderr, lean_wall_ms, lean_rss_mb = run_with_rss(lean_cmd, cwd=pkg_dir)
    combined = stdout + "\n" + stderr
    phases, top_events, stats = parse_lean_profile(combined)
    c_bytes = c_out.stat().st_size if c_out.exists() else 0

    clang_res: dict[str, Any] = {}
    if not args.skip_clang and rc == 0 and c_out.exists() and c_bytes > 0:
        clang_bin = str(prefix / "bin" / "clang")
        base_flags = [
            "-c",
            "-I", str(prefix / "include"),
            "-fstack-clash-protection",
            "-ffp-contract=off",
            "-fdata-sections",
            "-ffunction-sections",
            "-fPIC",
            "-fvisibility=hidden",
            "-Wno-unused-command-line-argument",
            "--sysroot", str(prefix),
            "-nostdinc",
            "-isystem", str(prefix / "include" / "clang"),
            "-DNDEBUG",
            "-DLEAN_EXPORTING",
        ]
        for opt in ("-O3", "-O0"):
            o_out = out_dir / f"{lean_file.stem}.{opt[1:]}.o"
            crc, _, cerr, c_wall_ms, c_rss_mb = run_with_rss(
                [clang_bin, *base_flags, opt, "-o", str(o_out), str(c_out)], cwd=pkg_dir
            )
            clang_res[opt] = {
                "exit": crc,
                "wall_ms": round(c_wall_ms, 1),
                "rss_mb": round(c_rss_mb, 1),
                "o_mb": round(o_out.stat().st_size / (1024 * 1024), 2) if o_out.exists() else 0.0,
                "stderr_head": cerr.splitlines()[:3] if crc != 0 else [],
            }

    hb_ff = None
    if args.heartbeats and rc == 0:
        hb_ff = out_dir / f"{lean_file.stem}.hb.ff.json"
        hb_cmd = [
            "lake", "env", "lean",
            "-Dtrace.profiler=true",
            "-Dtrace.profiler.useHeartbeats=true",
            "-Dtrace.profiler.threshold=100",
            f"-Dtrace.profiler.output={hb_ff}",
        ]
        if setup:
            hb_cmd.extend(["--setup", str(setup)])
        hb_cmd.append(str(lean_file))
        subprocess.run(hb_cmd, cwd=pkg_dir, capture_output=True)

    report = {
        "file": str(lean_file),
        "pkg_dir": str(pkg_dir),
        "exit": rc,
        "lean_wall_ms": round(lean_wall_ms, 1),
        "lean_rss_mb": round(lean_rss_mb, 1),
        "c_mb": round(c_bytes / (1024 * 1024), 2),
        "phases_ms": phases,
        "stats": stats,
        "clang": clang_res,
        "top_events": top_events[:15],
        "flamegraph_ff_json": str(ff_out) if ff_out.exists() else None,
        "heartbeat_ff_json": str(hb_ff) if hb_ff and hb_ff.exists() else None,
    }
    report_path = out_dir / "module_profile.json"
    report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print(f"=== Module Profile: {lean_file.name} (exit={rc}) ===")
    print(f"Lean wall: {lean_wall_ms/1000.0:.2f}s | RSS: {lean_rss_mb:.1f} MiB | emitted .c: {report['c_mb']} MiB")
    if clang_res:
        o3 = clang_res.get("-O3", {})
        o0 = clang_res.get("-O0", {})
        speedup = (o3.get("wall_ms", 0) / o0.get("wall_ms", 1)) if o0.get("wall_ms", 0) > 0 else 0.0
        print(
            f"Clang -O3: {o3.get('wall_ms',0)/1000.0:.2f}s ({o3.get('o_mb',0)} MiB .o) | "
            f"-O0: {o0.get('wall_ms',0)/1000.0:.2f}s ({o0.get('o_mb',0)} MiB .o) | speedup: {speedup:.1f}x"
        )
    if phases:
        print("\nCumulative Lean Phases:")
        for k, v in sorted(phases.items(), key=lambda kv: kv[1], reverse=True):
            print(f"  {k:<38} {v/1000.0:>8.3f} s")
    if top_events:
        print("\nTop Slowest Events:")
        for ev in top_events[:10]:
            print(f"  [{ev['dur_ms']/1000.0:>6.2f}s] [{ev['category']}] {ev['detail']}")
    if rc != 0:
        print("\nLean error tail:")
        for line in combined.splitlines()[-20:]:
            print("  " + line)
    print(f"\nReport & flamegraph: {report_path}")
    return rc


if __name__ == "__main__":
    sys.exit(main())
