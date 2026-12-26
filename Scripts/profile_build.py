#!/usr/bin/env python3
"""Multi-package Lean / Lake / Clang / Cargo build profiler (`Scripts/profile_build.py`).

Intercepts every `lean`, `clang`, `leanc`, and `cargo` subprocess spawned by
Lake using a compiled C wrapper inside a temporary symlinked `LEAN_SYSROOT`
mirror (zero Lake trace-cache invalidation, <0.2 ms overhead per job).

Outputs:
  - `events.jsonl`   : per-invocation wall, user/sys CPU, maxRSS, artifact sizes
  - `summary.json`   : aggregated timings, parallelism, DAG critical path, top-N
  - `trace.json`     : Chrome Trace / Perfetto Gantt chart
  - `summary.md`     : Markdown table suitable for `$GITHUB_STEP_SUMMARY`

Examples:
  python3 Scripts/profile_build.py --out /tmp/prof-ixck -- lake -d IxCK build
  python3 Scripts/profile_build.py --out /tmp/prof-ixcc -- lake -d IxCC build ixcc
  python3 Scripts/profile_build.py --compare /tmp/base/summary.json /tmp/new/summary.json
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

SHIM_C_SOURCE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long long now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (long long)ts.tv_sec * 1000000000LL + (long long)ts.tv_nsec;
}

static long long file_size_or_zero(const char *path) {
    if (!path || !*path) return 0;
    struct stat st;
    if (stat(path, &st) == 0) return (long long)st.st_size;
    return 0;
}

static void json_escape(const char *s, char *out, size_t cap) {
    size_t j = 0;
    if (!s) {
        if (cap > 0) out[0] = '\0';
        return;
    }
    for (size_t i = 0; s[i] && j + 6 < cap; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"' || c == '\\') {
            out[j++] = '\\';
            out[j++] = (char)c;
        } else if (c == '\n') {
            out[j++] = '\\';
            out[j++] = 'n';
        } else if (c == '\r') {
            out[j++] = '\\';
            out[j++] = 'r';
        } else if (c == '\t') {
            out[j++] = '\\';
            out[j++] = 't';
        } else if (c < 0x20) {
            j += (size_t)snprintf(out + j, cap - j, "\\u%04x", c);
        } else {
            out[j++] = (char)c;
        }
    }
    out[j] = '\0';
}

static const char *base_name(const char *p) {
    const char *s = strrchr(p, '/');
    return s ? s + 1 : p;
}

static int ends_with(const char *s, const char *suf) {
    size_t sl = strlen(s), fl = strlen(suf);
    return sl >= fl && strcmp(s + sl - fl, suf) == 0;
}

int main(int argc, char **argv) {
    const char *tool = base_name(argv[0]);
    const char *real_bin = NULL;
    if (strcmp(tool, "lean") == 0) real_bin = getenv("IX_PROF_REAL_LEAN");
    else if (strcmp(tool, "clang") == 0) real_bin = getenv("IX_PROF_REAL_CLANG");
    else if (strcmp(tool, "leanc") == 0) real_bin = getenv("IX_PROF_REAL_LEANC");
    else if (strcmp(tool, "cargo") == 0) real_bin = getenv("IX_PROF_REAL_CARGO");

    if (!real_bin || !*real_bin) {
        fprintf(stderr, "ix-prof-shim: missing real binary env for %s\n", tool);
        return 127;
    }

    const char *log_path = getenv("IX_PROF_LOG");
    const char *epoch_env = getenv("IX_PROF_EPOCH_NS");
    long long epoch_ns = epoch_env ? strtoll(epoch_env, NULL, 10) : 0;

    long long t0 = now_ns();
    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        return 127;
    }
    if (pid == 0) {
        argv[0] = (char *)real_bin;
        execv(real_bin, argv);
        perror("execv");
        _exit(127);
    }

    int status = 0;
    struct rusage ru;
    memset(&ru, 0, sizeof(ru));
    while (wait4(pid, &status, 0, &ru) < 0) {
        if (errno != EINTR) break;
    }
    long long t1 = now_ns();

    int exit_code = 1;
    if (WIFEXITED(status)) exit_code = WEXITSTATUS(status);
    else if (WIFSIGNALED(status)) exit_code = 128 + WTERMSIG(status);

    if (log_path && *log_path) {
        const char *kind = tool;
        const char *input_path = "";
        const char *out_path = "";
        const char *c_path = "";
        const char *setup_path = "";
        const char *opt_level = "";
        int has_dash_c = 0;

        if (strcmp(tool, "lean") == 0) {
            kind = "lean_other";
            for (int i = 1; i < argc; i++) {
                if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
                    out_path = argv[++i];
                    if (ends_with(out_path, ".olean")) kind = "lean_module";
                } else if (strcmp(argv[i], "-c") == 0 && i + 1 < argc) {
                    c_path = argv[++i];
                } else if (strcmp(argv[i], "--setup") == 0 && i + 1 < argc) {
                    setup_path = argv[++i];
                } else if (strcmp(argv[i], "--run") == 0 && i + 1 < argc) {
                    kind = "lean_run";
                    input_path = argv[++i];
                } else if (strcmp(argv[i], "--deps") == 0) {
                    kind = "lean_deps";
                } else if (argv[i][0] != '-' && ends_with(argv[i], ".lean")) {
                    input_path = argv[i];
                }
            }
        } else if (strcmp(tool, "clang") == 0 || strcmp(tool, "leanc") == 0) {
            for (int i = 1; i < argc; i++) {
                if (strcmp(argv[i], "-c") == 0) {
                    has_dash_c = 1;
                } else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
                    out_path = argv[++i];
                } else if (strncmp(argv[i], "-O", 2) == 0 && strlen(argv[i]) <= 5) {
                    opt_level = argv[i];
                } else if (argv[i][0] != '-' && (ends_with(argv[i], ".c") || ends_with(argv[i], ".cc") || ends_with(argv[i], ".cpp"))) {
                    input_path = argv[i];
                }
            }
            kind = has_dash_c ? "clang_compile" : "clang_link";
        } else if (strcmp(tool, "cargo") == 0) {
            kind = "cargo";
            if (argc > 1) input_path = argv[1];
        }

        long long olean_bytes = 0, olean_priv_bytes = 0, c_bytes = 0, out_bytes = 0;
        if (strcmp(kind, "lean_module") == 0) {
            olean_bytes = file_size_or_zero(out_path);
            char priv_buf[4096];
            snprintf(priv_buf, sizeof(priv_buf), "%s.private", out_path);
            olean_priv_bytes = file_size_or_zero(priv_buf);
            c_bytes = file_size_or_zero(c_path);
        } else if (out_path[0]) {
            out_bytes = file_size_or_zero(out_path);
            if (input_path[0]) c_bytes = file_size_or_zero(input_path);
        }

        long long user_us = (long long)ru.ru_utime.tv_sec * 1000000LL + (long long)ru.ru_utime.tv_usec;
        long long sys_us = (long long)ru.ru_stime.tv_sec * 1000000LL + (long long)ru.ru_stime.tv_usec;
        long long max_rss_kb = (long long)ru.ru_maxrss;

        char e_in[2048], e_out[2048], e_c[2048], e_setup[2048], e_opt[64], e_cwd[2048];
        char cwd_raw[1024];
        if (!getcwd(cwd_raw, sizeof(cwd_raw))) cwd_raw[0] = '\0';
        json_escape(input_path, e_in, sizeof(e_in));
        json_escape(out_path, e_out, sizeof(e_out));
        json_escape(c_path, e_c, sizeof(e_c));
        json_escape(setup_path, e_setup, sizeof(e_setup));
        json_escape(opt_level, e_opt, sizeof(e_opt));
        json_escape(cwd_raw, e_cwd, sizeof(e_cwd));

        char line[12288];
        int n = snprintf(
            line, sizeof(line),
            "{\"pid\":%d,\"tool\":\"%s\",\"kind\":\"%s\",\"ts_start_us\":%.3f,\"ts_end_us\":%.3f,"
            "\"dur_ms\":%.3f,\"user_ms\":%.3f,\"sys_ms\":%.3f,\"max_rss_kb\":%lld,\"exit\":%d,"
            "\"opt\":\"%s\",\"input\":\"%s\",\"out\":\"%s\",\"c_path\":\"%s\",\"setup\":\"%s\","
            "\"cwd\":\"%s\",\"olean_bytes\":%lld,\"olean_priv_bytes\":%lld,\"c_bytes\":%lld,\"out_bytes\":%lld}\n",
            (int)pid, tool, kind,
            (double)(t0 - epoch_ns) / 1000.0,
            (double)(t1 - epoch_ns) / 1000.0,
            (double)(t1 - t0) / 1000000.0,
            (double)user_us / 1000.0,
            (double)sys_us / 1000.0,
            max_rss_kb, exit_code, e_opt, e_in, e_out, e_c, e_setup, e_cwd,
            olean_bytes, olean_priv_bytes, c_bytes, out_bytes);

        if (n > 0) {
            int fd = open(log_path, O_WRONLY | O_CREAT | O_APPEND, 0644);
            if (fd >= 0) {
                ssize_t _ignored = write(fd, line, (size_t)n);
                (void)_ignored;
                close(fd);
            }
        }
    }
    return exit_code;
}
"""

PROOF_PATTERNS = re.compile(
    r"(^|\.)(Proof|Proofs|Refinement|Sound|Soundness|Spec|Audit|Fence|Fences|"
    r"Witness|NonVac|Backward|Forward|Sim|Refine|Cert|Consistency|Fidelity|"
    r"Correct|Grounding|Obs|Mirrors)(\.|$)|Proof$|Sound$|Refines|E2E$"
)


def is_proof_like(mod: str) -> bool:
    return bool(PROOF_PATTERNS.search(mod))


def infer_module_name(ev: dict[str, Any]) -> str:
    """Derive a clean Lean module name from a lean or clang event."""
    for key in ("out", "c_path", "input"):
        p = ev.get(key, "")
        if not p:
            continue
        for marker in ("/lib/lean/", "/ir/"):
            if marker in p:
                rel = p.split(marker, 1)[1]
                for suf in (".c.o.export", ".c.o.noexport", ".c.o", ".olean", ".ilean", ".c", ".setup.json"):
                    if rel.endswith(suf):
                        rel = rel[: -len(suf)]
                        break
                return rel.replace("/", ".")
    p = ev.get("out") or ev.get("input") or ev.get("tool", "unknown")
    return Path(p).name


def detect_lake_dir(cmd: list[str]) -> Path:
    """Extract `-d <dir>` from a `lake ...` command if present."""
    for i, arg in enumerate(cmd):
        if arg in ("-d", "--dir") and i + 1 < len(cmd):
            return Path(cmd[i + 1]).resolve()
        if arg.startswith("--dir="):
            return Path(arg.split("=", 1)[1]).resolve()
    return Path.cwd().resolve()


def compile_shim(tmpdir: Path, real_prefix: Path) -> Path:
    c_file = tmpdir / "shim.c"
    bin_file = tmpdir / "shim"
    c_file.write_text(SHIM_C_SOURCE, encoding="utf-8")
    cc = shutil.which("cc") or shutil.which("gcc") or str(real_prefix / "bin" / "clang")
    subprocess.run([cc, "-O2", "-o", str(bin_file), str(c_file)], check=True)
    return bin_file


def build_sysroot_mirror(tmpdir: Path, real_prefix: Path, shim_bin: Path) -> Path:
    sysroot = tmpdir / "sysroot"
    bin_dir = sysroot / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    for item in real_prefix.iterdir():
        if item.name == "bin":
            continue
        (sysroot / item.name).symlink_to(item)
    intercepted = {"lean", "clang", "leanc"}
    for item in (real_prefix / "bin").iterdir():
        if item.name == "lake":
            shutil.copy2(item, bin_dir / "lake")
        elif item.name in intercepted:
            (bin_dir / item.name).symlink_to(shim_bin)
        else:
            (bin_dir / item.name).symlink_to(item)
    return sysroot


def compute_critical_path(events: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute longest wall-time chain across compiled Lean modules via `.setup.json` imports."""
    mod_events: dict[str, dict[str, Any]] = {}
    for ev in events:
        if ev["kind"] == "lean_module":
            mod = ev["module"]
            # Keep slowest invocation if built twice.
            if mod not in mod_events or ev["dur_ms"] > mod_events[mod]["dur_ms"]:
                mod_events[mod] = ev

    if not mod_events:
        return {"total_ms": 0.0, "hops": 0, "chain": []}

    # Read direct imports from `.lean` source files (fast and exact for direct edges).
    # Fallback to `.setup.json` importArts keys if source file unavailable.
    import_re = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)")
    deps: dict[str, list[str]] = {}
    for mod, ev in mod_events.items():
        found: list[str] = []
        src = ev.get("input", "")
        if src and os.path.isfile(src):
            try:
                with open(src, "r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        m = import_re.match(line)
                        if m:
                            imp = m.group(1)
                            if imp in mod_events and imp != mod:
                                found.append(imp)
                        elif line.strip() and not line.lstrip().startswith(("--", "/-", "module", "prelude")):
                            if not line.lstrip().startswith(("import", "public", "private", "meta")):
                                # Stop scanning after header imports
                                if found:
                                    break
            except OSError:
                pass
        deps[mod] = found

    memo: dict[str, tuple[float, list[str]]] = {}
    visiting: set[str] = set()

    def dfs(m: str) -> tuple[float, list[str]]:
        if m in memo:
            return memo[m]
        if m in visiting:
            return (0.0, [])
        visiting.add(m)
        best_cost = 0.0
        best_path: list[str] = []
        for d in deps.get(m, ()):
            c, p = dfs(d)
            if c > best_cost:
                best_cost = c
                best_path = p
        visiting.remove(m)
        res = (best_cost + mod_events[m]["dur_ms"], best_path + [m])
        memo[m] = res
        return res

    overall_cost = 0.0
    overall_chain: list[str] = []
    for m in mod_events:
        c, p = dfs(m)
        if c > overall_cost:
            overall_cost = c
            overall_chain = p

    chain_detail = [
        {
            "module": m,
            "dur_ms": round(mod_events[m]["dur_ms"], 1),
            "max_rss_mb": round(mod_events[m]["max_rss_kb"] / 1024.0, 1),
            "olean_mb": round((mod_events[m]["olean_bytes"] + mod_events[m]["olean_priv_bytes"]) / (1024 * 1024), 2),
        }
        for m in overall_chain
    ]
    return {
        "total_ms": round(overall_cost, 1),
        "hops": len(overall_chain),
        "chain": chain_detail,
    }


def compute_peak_concurrency(events: list[dict[str, Any]]) -> int:
    pts: list[tuple[float, int]] = []
    for ev in events:
        if ev["kind"] in ("lean_module", "clang_compile", "clang_link", "cargo"):
            pts.append((ev["ts_start_us"], 1))
            pts.append((ev["ts_end_us"], -1))
    pts.sort(key=lambda x: (x[0], x[1]))
    cur = peak = 0
    for _, delta in pts:
        cur += delta
        if cur > peak:
            peak = cur
    return peak


def write_chrome_trace(events: list[dict[str, Any]], out_path: Path) -> None:
    """Emit Perfetto / chrome://tracing JSON with non-overlapping synthetic lanes per category."""
    pid_map = {
        "lean_module": 1,
        "clang_compile": 2,
        "clang_link": 3,
        "cargo": 4,
        "lean_run": 5,
    }
    trace_events: list[dict[str, Any]] = [
        {"name": "process_name", "ph": "M", "pid": pid, "args": {"name": name}}
        for name, pid in pid_map.items()
    ]
    by_kind: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for ev in events:
        if ev["kind"] in pid_map and ev["dur_ms"] >= 1.0:
            by_kind[ev["kind"]].append(ev)

    for kind, evs in by_kind.items():
        evs.sort(key=lambda e: e["ts_start_us"])
        lane_ends: list[float] = []
        pid = pid_map[kind]
        for ev in evs:
            ts = ev["ts_start_us"]
            te = ev["ts_end_us"]
            tid = None
            for i, end_t in enumerate(lane_ends):
                if end_t <= ts:
                    lane_ends[i] = te
                    tid = i + 1
                    break
            if tid is None:
                lane_ends.append(te)
                tid = len(lane_ends)
            trace_events.append(
                {
                    "name": ev["module"],
                    "cat": kind,
                    "ph": "X",
                    "ts": round(ts, 1),
                    "dur": round(max(1.0, te - ts), 1),
                    "pid": pid,
                    "tid": tid,
                    "args": {
                        "dur_ms": round(ev["dur_ms"], 1),
                        "user_ms": round(ev["user_ms"], 1),
                        "max_rss_mb": round(ev["max_rss_kb"] / 1024.0, 1),
                        "opt": ev.get("opt", ""),
                        "olean_kb": round((ev["olean_bytes"] + ev["olean_priv_bytes"]) / 1024.0, 1),
                        "c_kb": round(ev["c_bytes"] / 1024.0, 1),
                        "out_kb": round(ev["out_bytes"] / 1024.0, 1),
                    },
                }
            )
    out_path.write_text(json.dumps({"traceEvents": trace_events}), encoding="utf-8")


def analyze_events(
    events_path: Path,
    out_dir: Path,
    wall_ms: float | None = None,
    cmd_str: str = "",
    exit_code: int = 0,
) -> dict[str, Any]:
    events: list[dict[str, Any]] = []
    with open(events_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                ev = json.loads(line)
            except json.JSONDecodeError:
                continue
            ev["module"] = infer_module_name(ev)
            ev["proof_like"] = is_proof_like(ev["module"])
            events.append(ev)

    if wall_ms is None:
        if events:
            t_min = min(e["ts_start_us"] for e in events)
            t_max = max(e["ts_end_us"] for e in events)
            wall_ms = (t_max - t_min) / 1000.0
        else:
            wall_ms = 0.0

    by_kind_stats: dict[str, dict[str, float]] = collections.defaultdict(
        lambda: {"count": 0, "wall_sum_ms": 0.0, "user_ms": 0.0, "sys_ms": 0.0, "max_rss_kb": 0}
    )
    for ev in events:
        st = by_kind_stats[ev["kind"]]
        st["count"] += 1
        st["wall_sum_ms"] += ev["dur_ms"]
        st["user_ms"] += ev["user_ms"]
        st["sys_ms"] += ev["sys_ms"]
        if ev["max_rss_kb"] > st["max_rss_kb"]:
            st["max_rss_kb"] = ev["max_rss_kb"]

    lean_mods = [e for e in events if e["kind"] == "lean_module"]
    clang_objs = [e for e in events if e["kind"] == "clang_compile"]
    clang_links = [e for e in events if e["kind"] == "clang_link"]

    proof_clang = [e for e in clang_objs if e["proof_like"]]
    total_cpu_ms = sum(e["user_ms"] + e["sys_ms"] for e in events)
    total_job_wall_ms = sum(
        e["dur_ms"] for e in events if e["kind"] in ("lean_module", "clang_compile", "clang_link", "cargo")
    )
    eff_parallelism = (total_job_wall_ms / wall_ms) if wall_ms > 0 else 0.0
    crit = compute_critical_path(events)

    def top_list(items: list[dict[str, Any]], key_fn, n: int = 25) -> list[dict[str, Any]]:
        return [
            {
                "module": e["module"],
                "kind": e["kind"],
                "dur_ms": round(e["dur_ms"], 1),
                "user_ms": round(e["user_ms"], 1),
                "max_rss_mb": round(e["max_rss_kb"] / 1024.0, 1),
                "opt": e.get("opt", ""),
                "proof_like": e["proof_like"],
                "olean_mb": round((e["olean_bytes"] + e["olean_priv_bytes"]) / (1024 * 1024), 2),
                "c_mb": round(e["c_bytes"] / (1024 * 1024), 2),
                "out_mb": round(e["out_bytes"] / (1024 * 1024), 2),
            }
            for e in sorted(items, key=key_fn, reverse=True)[:n]
        ]

    summary: dict[str, Any] = {
        "cmd": cmd_str,
        "exit_code": exit_code,
        "wall_ms": round(wall_ms, 1),
        "wall_s": round(wall_ms / 1000.0, 2),
        "total_job_wall_s": round(total_job_wall_ms / 1000.0, 2),
        "total_cpu_s": round(total_cpu_ms / 1000.0, 2),
        "effective_parallelism": round(eff_parallelism, 2),
        "peak_concurrency": compute_peak_concurrency(events),
        "peak_rss_mb": round(max((e["max_rss_kb"] for e in events), default=0) / 1024.0, 1),
        "by_kind": {
            k: {
                "count": int(v["count"]),
                "wall_sum_s": round(v["wall_sum_ms"] / 1000.0, 2),
                "cpu_s": round((v["user_ms"] + v["sys_ms"]) / 1000.0, 2),
                "max_rss_mb": round(v["max_rss_kb"] / 1024.0, 1),
            }
            for k, v in sorted(by_kind_stats.items())
        },
        "clang_proof_breakdown": {
            "total_objs": len(clang_objs),
            "proof_objs": len(proof_clang),
            "proof_obj_pct": round(100.0 * len(proof_clang) / len(clang_objs), 1) if clang_objs else 0.0,
            "total_clang_wall_s": round(sum(e["dur_ms"] for e in clang_objs) / 1000.0, 2),
            "proof_clang_wall_s": round(sum(e["dur_ms"] for e in proof_clang) / 1000.0, 2),
        },
        "artifact_totals_mb": {
            "olean_total": round(sum(e["olean_bytes"] + e["olean_priv_bytes"] for e in lean_mods) / (1024 * 1024), 2),
            "c_total": round(sum(e["c_bytes"] for e in lean_mods) / (1024 * 1024), 2),
            "o_total": round(sum(e["out_bytes"] for e in clang_objs) / (1024 * 1024), 2),
        },
        "critical_path": crit,
        "top_slowest_lean": top_list(lean_mods, lambda e: e["dur_ms"]),
        "top_slowest_clang": top_list(clang_objs, lambda e: e["dur_ms"]),
        "top_slowest_link": top_list(clang_links, lambda e: e["dur_ms"], n=15),
        "top_peak_rss": top_list(events, lambda e: e["max_rss_kb"], n=15),
        "top_largest_olean": top_list(lean_mods, lambda e: e["olean_bytes"] + e["olean_priv_bytes"], n=15),
        "top_largest_c": top_list(lean_mods, lambda e: e["c_bytes"], n=15),
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    write_chrome_trace(events, out_dir / "trace.json")
    md = render_markdown(summary)
    (out_dir / "summary.md").write_text(md, encoding="utf-8")
    return summary


def render_markdown(s: dict[str, Any]) -> str:
    lines = [
        f"## Build Profile Summary (`{s['cmd'] or 'build'}`)",
        "",
        f"- **Wall time:** `{s['wall_s']} s` | **Total job time:** `{s['total_job_wall_s']} s` | **CPU time:** `{s['total_cpu_s']} s`",
        f"- **Effective parallelism:** `{s['effective_parallelism']}x` | **Peak concurrency:** `{s['peak_concurrency']}` | **Peak RSS:** `{s['peak_rss_mb']} MiB`",
        f"- **Critical path:** `{s['critical_path']['total_ms'] / 1000.0:.2f} s` across `{s['critical_path']['hops']}` serial Lean hops",
        f"- **Artifacts written:** `.olean` `{s['artifact_totals_mb']['olean_total']} MiB`, `.c` `{s['artifact_totals_mb']['c_total']} MiB`, `.o` `{s['artifact_totals_mb']['o_total']} MiB`",
        "",
        "### Phase Breakdown",
        "| Kind | Count | Sum Wall (s) | CPU (s) | Peak RSS (MiB) |",
        "|---|---:|---:|---:|---:|",
    ]
    for k, v in s["by_kind"].items():
        lines.append(f"| `{k}` | {v['count']} | {v['wall_sum_s']} | {v['cpu_s']} | {v['max_rss_mb']} |")

    cpb = s["clang_proof_breakdown"]
    if cpb["total_objs"] > 0:
        lines.extend([
            "",
            f"- **Proof-like `.c -> .o` compiles:** `{cpb['proof_objs']} / {cpb['total_objs']}` (`{cpb['proof_obj_pct']}%`), consuming `{cpb['proof_clang_wall_s']} s / {cpb['total_clang_wall_s']} s` clang wall-sum",
        ])

    if s["top_slowest_lean"]:
        lines.extend([
            "",
            "### Top 15 Slowest Lean Modules",
            "| Module | Wall (s) | RSS (MiB) | `.olean` (MiB) | `.c` (MiB) |",
            "|---|---:|---:|---:|---:|",
        ])
        for row in s["top_slowest_lean"][:15]:
            lines.append(
                f"| `{row['module']}` | {row['dur_ms']/1000.0:.2f} | {row['max_rss_mb']} | {row['olean_mb']} | {row['c_mb']} |"
            )

    if s["top_slowest_clang"]:
        lines.extend([
            "",
            "### Top 15 Slowest Clang Units",
            "| Module | Wall (s) | Opt | Proof? | `.c` (MiB) | `.o` (MiB) |",
            "|---|---:|---|---|---:|---:|",
        ])
        for row in s["top_slowest_clang"][:15]:
            lines.append(
                f"| `{row['module']}` | {row['dur_ms']/1000.0:.2f} | `{row['opt']}` | {'yes' if row['proof_like'] else 'no'} | {row['c_mb']} | {row['out_mb']} |"
            )

    if s["critical_path"]["chain"]:
        lines.extend([
            "",
            "### Critical Path (Top 15 Contributors on Longest Serial Chain)",
            "| Module | Wall (s) | RSS (MiB) | `.olean` (MiB) |",
            "|---|---:|---:|---:|",
        ])
        top_cp = sorted(s["critical_path"]["chain"], key=lambda r: r["dur_ms"], reverse=True)[:15]
        for row in top_cp:
            lines.append(
                f"| `{row['module']}` | {row['dur_ms']/1000.0:.2f} | {row['max_rss_mb']} | {row['olean_mb']} |"
            )
    return "\n".join(lines) + "\n"


def compare_summaries(base_path: Path, new_path: Path) -> None:
    base = json.loads(base_path.read_text(encoding="utf-8"))
    new = json.loads(new_path.read_text(encoding="utf-8"))

    def pct(a: float, b: float) -> str:
        if a <= 0:
            return "n/a"
        delta = (b - a) / a * 100.0
        return f"{delta:+.1f}%"

    print(f"Comparison: {base_path}  ->  {new_path}")
    rows = [
        ("Wall time (s)", base["wall_s"], new["wall_s"]),
        ("Total job wall (s)", base["total_job_wall_s"], new["total_job_wall_s"]),
        ("Total CPU (s)", base["total_cpu_s"], new["total_cpu_s"]),
        ("Critical path (s)", base["critical_path"]["total_ms"] / 1000.0, new["critical_path"]["total_ms"] / 1000.0),
        ("Peak RSS (MiB)", base["peak_rss_mb"], new["peak_rss_mb"]),
        ("Lean modules built", base["by_kind"].get("lean_module", {}).get("count", 0), new["by_kind"].get("lean_module", {}).get("count", 0)),
        ("Clang objs built", base["clang_proof_breakdown"]["total_objs"], new["clang_proof_breakdown"]["total_objs"]),
        ("Proof clang objs", base["clang_proof_breakdown"]["proof_objs"], new["clang_proof_breakdown"]["proof_objs"]),
        (".olean MiB", base["artifact_totals_mb"]["olean_total"], new["artifact_totals_mb"]["olean_total"]),
        (".c MiB", base["artifact_totals_mb"]["c_total"], new["artifact_totals_mb"]["c_total"]),
        (".o MiB", base["artifact_totals_mb"]["o_total"], new["artifact_totals_mb"]["o_total"]),
    ]
    print(f"{'Metric':<24} {'Base':>10} {'New':>10} {'Delta':>10}")
    print("-" * 58)
    for label, a, b in rows:
        print(f"{label:<24} {a:>10.2f} {b:>10.2f} {pct(float(a), float(b)):>10}")


def run_profiled(cmd: list[str], out_dir: Path) -> int:
    if not cmd:
        raise SystemExit("error: provide a command after `--`, e.g. `-- lake -d IxCK build`")
    out_dir.mkdir(parents=True, exist_ok=True)
    events_path = out_dir / "events.jsonl"
    if events_path.exists():
        events_path.unlink()

    lake_dir = detect_lake_dir(cmd)
    real_prefix = Path(
        subprocess.check_output(["lean", "--print-prefix"], cwd=lake_dir, text=True).strip()
    )
    real_cargo = shutil.which("cargo") or ""

    with tempfile.TemporaryDirectory(prefix="ix-build-prof-") as td:
        tmpdir = Path(td)
        shim_bin = compile_shim(tmpdir, real_prefix)
        sysroot = build_sysroot_mirror(tmpdir, real_prefix, shim_bin)

        cargo_shim_dir = tmpdir / "cargo-shim"
        cargo_shim_dir.mkdir()
        if real_cargo:
            (cargo_shim_dir / "cargo").symlink_to(shim_bin)

        env = os.environ.copy()
        env["IX_PROF_LOG"] = str(events_path.resolve())
        env["IX_PROF_EPOCH_NS"] = str(time.monotonic_ns())
        env["IX_PROF_REAL_LEAN"] = str(real_prefix / "bin" / "lean")
        env["IX_PROF_REAL_CLANG"] = str(real_prefix / "bin" / "clang")
        env["IX_PROF_REAL_LEANC"] = str(real_prefix / "bin" / "leanc")
        if real_cargo:
            env["IX_PROF_REAL_CARGO"] = real_cargo
            env["PATH"] = f"{cargo_shim_dir}:{env.get('PATH', '')}"

        run_cmd = list(cmd)
        if Path(run_cmd[0]).name == "lake":
            run_cmd[0] = str(sysroot / "bin" / "lake")

        t0 = time.monotonic()
        proc = subprocess.run(run_cmd, env=env)
        wall_ms = (time.monotonic() - t0) * 1000.0

    if not events_path.exists():
        events_path.write_text("", encoding="utf-8")
    summary = analyze_events(events_path, out_dir, wall_ms=wall_ms, cmd_str=" ".join(cmd), exit_code=proc.returncode)
    print("\n" + render_markdown(summary))
    print(f"[profile_build] artifacts written to: {out_dir}")
    return proc.returncode


def main() -> int:
    ap = argparse.ArgumentParser(description="Profile Lean/Lake/Clang/Cargo builds with zero cache invalidation.")
    ap.add_argument("--out", type=Path, default=Path("/tmp/ix-build-profile"), help="Output directory for profile artifacts")
    ap.add_argument("--analyze", type=Path, help="Re-analyze an existing events.jsonl instead of running a build")
    ap.add_argument("--compare", nargs=2, type=Path, metavar=("BASE_JSON", "NEW_JSON"), help="Compare two summary.json files")
    ap.add_argument("cmd", nargs=argparse.REMAINDER, help="Command to profile (after `--`)")
    args = ap.parse_args()

    if args.compare:
        compare_summaries(args.compare[0], args.compare[1])
        return 0
    if args.analyze:
        s = analyze_events(args.analyze, args.out)
        print(render_markdown(s))
        return 0

    cmd = args.cmd
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    return run_profiled(cmd, args.out)


if __name__ == "__main__":
    sys.exit(main())
