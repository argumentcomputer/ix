#!/usr/bin/env bash
# Reproducible Lean Kernel Arena compliance & benchmark driver for `con-ix`.
#
# Runs any `con-ix` executable (either Lean-compiled `ArenaRunner` or zero-C native
# `ConIxNativeElf`) across:
#   - built-in `--selftest` suite (when supported)
#   - `con-leche/pins/leanprover-lean4-v4.37.0.prelude.ndjson` (expect exit 0)
#   - `tenet-jvm/tests/exports/*.ndjson` (exact exit 0/1 from `negative.py`)
#   - `con-leche/tests/arena/lean-arena-tests.tar.gz` (exact exit 0/1/2 from `arena-expected.txt`)
#   - `con-leche/tests/e2e/*.ndjson` (exact exit 0/1/2 from `e2e-expected.txt`)
#   - `lean-meat/tests/{good,bad}/*.ndjson` (`good` -> 0, `bad` -> 1 or 2)
#   - `.olean` suites (`con-leche/tests/olean/lib*/*.olean`)
#   - `.ixe` v6 containers (`--init-ixe`, `--initstd-ixe`, `--extra-ixe`)
#
# Supports optional `--compare <bin2>` for bit-for-bit exit code parity checks
# (e.g. Lean `ArenaRunner` vs native `ConIxNativeElf`).
#
# Usage:
#   scripts/bench-con-ix-arena.sh --bin <con-ix-binary> [options]
#
# Options:
#   --bin <path>           Primary `con-ix` binary (or first positional arg)
#   --compare <path>       Optional secondary binary for exit-code parity diff
#   --kernels-dir <dir>    Directory containing con-leche/tenet-jvm/lean-meat repos
#                          (default: $KERNELS_DIR, else auto-probe ../kernels)
#   --olean-dir <dir>      Override .olean directory (default: <kernels>/con-leche/tests/olean/lib)
#   --init-ixe <path>      Optional Init .ixe v6 artifact (or $INIT_IXE)
#   --initstd-ixe <path>   Optional Init+Std .ixe v6 artifact (or $INITSTD_IXE)
#   --extra-ixe <path>     Additional .ixe v6 artifact (repeatable)
#   --suite <name>         all|selftest|prelude|tenet|arena|e2e|lean-meat|olean|ixe (default: all)
#   --jobs <P>             Parallelism across test files (default: 4)
#   --threads <N>          `-j N` passed to binary for .ixe runs (default: 1)
#   --batch <B>            `--batch B` passed to binary (default: 32)
#   --fuel <F>             `--fuel F` passed to binary (default: 100000)
#   --timeout <sec>        Per-file timeout in seconds (default: 30)
#   --max-per-suite <N>    Cap files per suite for quick smoke runs (0 = all)
#   --show-failures <N>    Max sample mismatches printed per suite (default: 15)
#   --stdin-smoke          Also verify `cat prelude | bin -` matches file mode
#   --csv <path>           Write summary rows as CSV
#   --stats-flag           Pass `--stats` when invoking binary on single-file benchmarks
#   -h, --help             Show this help
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

BIN=""
COMPARE_BIN=""
KERNELS_DIR="${KERNELS_DIR:-}"
OLEAN_DIR=""
INIT_IXE="${INIT_IXE:-}"
INITSTD_IXE="${INITSTD_IXE:-}"
EXTRA_IXES=()
SUITE="all"
JOBS=4
THREADS=1
BATCH=32
FUEL=100000
TIMEOUT_SEC=30
MAX_PER_SUITE=0
SHOW_FAILURES=15
STDIN_SMOKE=0
CSV_PATH=""
STATS_FLAG=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --bin)           BIN="$2"; shift 2 ;;
    --compare)       COMPARE_BIN="$2"; shift 2 ;;
    --kernels-dir)   KERNELS_DIR="$2"; shift 2 ;;
    --olean-dir)     OLEAN_DIR="$2"; shift 2 ;;
    --init-ixe)      INIT_IXE="$2"; shift 2 ;;
    --initstd-ixe)   INITSTD_IXE="$2"; shift 2 ;;
    --extra-ixe)     EXTRA_IXES+=("$2"); shift 2 ;;
    --suite)         SUITE="$2"; shift 2 ;;
    --jobs)          JOBS="$2"; shift 2 ;;
    --threads|-j)    THREADS="$2"; shift 2 ;;
    --batch)         BATCH="$2"; shift 2 ;;
    --fuel)          FUEL="$2"; shift 2 ;;
    --timeout)       TIMEOUT_SEC="$2"; shift 2 ;;
    --max-per-suite) MAX_PER_SUITE="$2"; shift 2 ;;
    --show-failures) SHOW_FAILURES="$2"; shift 2 ;;
    --stdin-smoke)   STDIN_SMOKE=1; shift ;;
    --csv)           CSV_PATH="$2"; shift 2 ;;
    --stats-flag)    STATS_FLAG=1; shift ;;
    -h|--help)
      sed -n '2,42p' "$0"
      exit 0 ;;
    -*)
      echo "bench-con-ix-arena: unknown flag '$1'" >&2
      exit 2 ;;
    *)
      if [[ -z "$BIN" ]]; then
        BIN="$1"
        shift
      else
        echo "bench-con-ix-arena: unexpected argument '$1'" >&2
        exit 2
      fi ;;
  esac
done

if [[ -z "$BIN" ]]; then
  echo "bench-con-ix-arena: specify --bin <con-ix-binary>" >&2
  exit 2
fi
if [[ ! -x "$BIN" ]]; then
  echo "bench-con-ix-arena: binary not executable: $BIN" >&2
  exit 2
fi
BIN="$(readlink -f "$BIN")"

if [[ -n "$COMPARE_BIN" ]]; then
  if [[ ! -x "$COMPARE_BIN" ]]; then
    echo "bench-con-ix-arena: --compare binary not executable: $COMPARE_BIN" >&2
    exit 2
  fi
  COMPARE_BIN="$(readlink -f "$COMPARE_BIN")"
fi

if [[ -z "$KERNELS_DIR" ]]; then
  for cand in \
    "${REPO_ROOT}/../kernels" \
    "${REPO_ROOT}/../../kernels" \
    "${PWD}/../kernels"; do
    if [[ -d "$cand" ]]; then
      KERNELS_DIR="$(cd "$cand" && pwd)"
      break
    fi
  done
fi

if [[ -n "$KERNELS_DIR" && -z "$OLEAN_DIR" && -d "${KERNELS_DIR}/con-leche/tests/olean/lib" ]]; then
  OLEAN_DIR="${KERNELS_DIR}/con-leche/tests/olean/lib"
fi

TIME_BIN=""
if [[ -x /usr/bin/time ]]; then
  TIME_BIN="/usr/bin/time"
fi

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/con-ix-arena.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

if [[ -n "$CSV_PATH" ]]; then
  mkdir -p "$(dirname "$CSV_PATH")"
  printf 'suite,mode,total,pass,fail,exit0,exit1,exit2,other,parity_diff,wall_s,peak_rss_mib\n' > "$CSV_PATH"
fi

printf '%-18s %-8s %6s %6s %6s %5s %5s %5s %5s %6s %8s %11s\n' \
  "Suite" "Mode" "Total" "Pass" "Fail" "E0" "E1" "E2" "Other" "Diff" "Wall(s)" "PeakRSS(MiB)"
printf '%s\n' "------------------------------------------------------------------------------------------------------------"

TOTAL_SUITES=0
ANY_FAIL=0

record_row() {
  local suite="$1" mode="$2" total="$3" pass="$4" fail="$5"
  local e0="$6" e1="$7" e2="$8" other="$9" diff_cnt="${10}" wall="${11}" rss="${12}"
  printf '%-18s %-8s %6d %6d %6d %5d %5d %5d %5d %6d %8s %11s\n' \
    "$suite" "$mode" "$total" "$pass" "$fail" "$e0" "$e1" "$e2" "$other" "$diff_cnt" "$wall" "$rss"
  if [[ -n "$CSV_PATH" ]]; then
    printf '%s,%s,%d,%d,%d,%d,%d,%d,%d,%d,%s,%s\n' \
      "$suite" "$mode" "$total" "$pass" "$fail" "$e0" "$e1" "$e2" "$other" "$diff_cnt" "$wall" "$rss" >> "$CSV_PATH"
  fi
  TOTAL_SUITES=$((TOTAL_SUITES + 1))
  if [[ "$fail" -gt 0 || "$diff_cnt" -gt 0 ]]; then
    ANY_FAIL=1
  fi
}

run_one_case() {
  # Args: bin compare_bin mode_flag timeout batch fuel expect_spec path label
  local b="$1" cb="$2" mflag="$3" tmo="$4" batch="$5" fuel="$6"
  local expect_spec="$7" fpath="$8" label="$9"
  local rc=0
  local args=()
  [[ -n "$mflag" ]] && args+=("$mflag")
  args+=("$fpath" "--batch" "$batch" "--fuel" "$fuel")
  set +e
  timeout "$tmo" "$b" "${args[@]}" >/dev/null 2>&1
  rc=$?
  set -e

  local ok=0
  case "$expect_spec" in
    0) [[ "$rc" -eq 0 ]] && ok=1 ;;
    1) [[ "$rc" -eq 1 ]] && ok=1 ;;
    2) [[ "$rc" -eq 2 ]] && ok=1 ;;
    12) [[ "$rc" -eq 1 || "$rc" -eq 2 ]] && ok=1 ;;
    012) [[ "$rc" -eq 0 || "$rc" -eq 1 || "$rc" -eq 2 ]] && ok=1 ;;
  esac

  local diff_flag=0
  local rc2="-"
  if [[ -n "$cb" ]]; then
    set +e
    timeout "$tmo" "$cb" "${args[@]}" >/dev/null 2>&1
    rc2=$?
    set -e
    [[ "$rc" -ne "$rc2" ]] && diff_flag=1
  fi

  printf '%d\t%d\t%d\t%s\t%s\t%s\n' "$ok" "$rc" "$diff_flag" "$expect_spec" "$rc2" "$label"
}
export -f run_one_case

run_manifest_suite() {
  # Manifest format (TSV): expect_spec<TAB>filepath<TAB>label
  local suite="$1" mode="$2" mflag="$3" manifest="$4"
  if [[ ! -s "$manifest" ]]; then
    echo "SKIP ${suite}: no fixtures found" >&2
    return 0
  fi
  if [[ "$MAX_PER_SUITE" -gt 0 ]]; then
    head -n "$MAX_PER_SUITE" "$manifest" > "${manifest}.cap"
    manifest="${manifest}.cap"
  fi
  local res_file="${WORK_DIR}/${suite}.results"
  local time_file="${WORK_DIR}/${suite}.time"
  local t0 t1 wall rss
  t0="$(date +%s%N)"
  if [[ -n "$TIME_BIN" ]]; then
    set +e
    "$TIME_BIN" -v -o "$time_file" \
      xargs -P "$JOBS" -d '\n' -I{} bash -c '
        IFS=$'\''\t'\'' read -r exp fp lbl <<< "$6"
        run_one_case "$1" "$2" "$3" "$4" "$5" "$7" "$exp" "$fp" "$lbl"
      ' _ "$BIN" "$COMPARE_BIN" "$mflag" "$TIMEOUT_SEC" "$BATCH" {} "$FUEL" \
      < "$manifest" > "$res_file"
    set -e
    rss="$(awk -F': ' '/Maximum resident set size/ { printf "%.1f", $2/1024.0; exit }' "$time_file" 2>/dev/null || true)"
    [[ -z "$rss" ]] && rss="n/a"
  else
    set +e
    xargs -P "$JOBS" -d '\n' -I{} bash -c '
      IFS=$'\''\t'\'' read -r exp fp lbl <<< "$6"
      run_one_case "$1" "$2" "$3" "$4" "$5" "$7" "$exp" "$fp" "$lbl"
    ' _ "$BIN" "$COMPARE_BIN" "$mflag" "$TIMEOUT_SEC" "$BATCH" {} "$FUEL" \
    < "$manifest" > "$res_file"
    set -e
    rss="n/a"
  fi
  t1="$(date +%s%N)"
  wall="$(awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.3f", (b - a) / 1e9 }')"

  local stats
  stats="$(awk -F'\t' '
    {
      tot++;
      if ($1 == 1) pass++; else fail++;
      if ($2 == 0) e0++;
      else if ($2 == 1) e1++;
      else if ($2 == 2) e2++;
      else other++;
      if ($3 == 1) diff++;
    }
    END { printf "%d %d %d %d %d %d %d %d", tot+0, pass+0, fail+0, e0+0, e1+0, e2+0, other+0, diff+0 }
  ' "$res_file")"
  local tot pass fail e0 e1 e2 other diff_cnt
  read -r tot pass fail e0 e1 e2 other diff_cnt <<< "$stats"
  record_row "$suite" "$mode" "$tot" "$pass" "$fail" "$e0" "$e1" "$e2" "$other" "$diff_cnt" "$wall" "$rss"

  if [[ "$SHOW_FAILURES" -gt 0 && ( "$fail" -gt 0 || "$diff_cnt" -gt 0 ) ]]; then
    echo "  [samples] ${suite} (showing up to ${SHOW_FAILURES}):" >&2
    awk -F'\t' -v lim="$SHOW_FAILURES" '
      ($1 == 0 || $3 == 1) && n < lim {
        n++;
        printf "    rc=%s expect=%s rc2=%s  %s\n", $2, $4, $5, $6
      }
    ' "$res_file" >&2
  fi
}

run_single_timed() {
  local suite="$1" mode="$2" expect_spec="$3" fpath="$4" extra_threads="$5"
  local args=()
  case "$mode" in
    ixe)    args+=("--ixe") ;;
    export) args+=("--export") ;;
    olean)  args+=("--olean") ;;
  esac
  args+=("$fpath" "-j" "$extra_threads" "--batch" "$BATCH" "--fuel" "$FUEL")
  [[ "$STATS_FLAG" -eq 1 ]] && args+=("--stats")

  local time_file="${WORK_DIR}/${suite}.single.time"
  local t0 t1 rc=0 wall rss rc2="-" diff_cnt=0
  t0="$(date +%s%N)"
  if [[ -n "$TIME_BIN" ]]; then
    set +e
    "$TIME_BIN" -v -o "$time_file" timeout "$TIMEOUT_SEC" "$BIN" "${args[@]}" >/dev/null
    rc=$?
    set -e
    rss="$(awk -F': ' '/Maximum resident set size/ { printf "%.1f", $2/1024.0; exit }' "$time_file" 2>/dev/null || true)"
    [[ -z "$rss" ]] && rss="n/a"
  else
    set +e
    timeout "$TIMEOUT_SEC" "$BIN" "${args[@]}" >/dev/null
    rc=$?
    set -e
    rss="n/a"
  fi
  t1="$(date +%s%N)"
  wall="$(awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.3f", (b - a) / 1e9 }')"

  if [[ -n "$COMPARE_BIN" ]]; then
    set +e
    timeout "$TIMEOUT_SEC" "$COMPARE_BIN" "${args[@]}" >/dev/null 2>&1
    rc2=$?
    set -e
    [[ "$rc" -ne "$rc2" ]] && diff_cnt=1
  fi

  local ok=0 e0=0 e1=0 e2=0 other=0
  case "$expect_spec" in
    0) [[ "$rc" -eq 0 ]] && ok=1 ;;
    1) [[ "$rc" -eq 1 ]] && ok=1 ;;
    2) [[ "$rc" -eq 2 ]] && ok=1 ;;
    012) [[ "$rc" -eq 0 || "$rc" -eq 1 || "$rc" -eq 2 ]] && ok=1 ;;
  esac
  if [[ "$rc" -eq 0 ]]; then e0=1
  elif [[ "$rc" -eq 1 ]]; then e1=1
  elif [[ "$rc" -eq 2 ]]; then e2=1
  else other=1; fi

  record_row "$suite" "$mode" 1 "$ok" "$((1 - ok))" "$e0" "$e1" "$e2" "$other" "$diff_cnt" "$wall" "$rss"
  if [[ "$ok" -eq 0 || "$diff_cnt" -ne 0 ]]; then
    echo "  [sample] ${suite}: rc=${rc} expect=${expect_spec} rc2=${rc2} file=${fpath}" >&2
  fi
}

want_suite() {
  [[ "$SUITE" == "all" || "$SUITE" == "$1" ]]
}

# 1. Built-in --selftest
if want_suite "selftest"; then
  t0="$(date +%s%N)"
  set +e
  timeout "$TIMEOUT_SEC" "$BIN" --selftest > "${WORK_DIR}/selftest.out" 2>&1
  st_rc=$?
  set -e
  t1="$(date +%s%N)"
  wall="$(awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.3f", (b - a) / 1e9 }')"
  if [[ "$st_rc" -eq 64 || "$st_rc" -eq 2 ]]; then
    echo "SKIP selftest: binary does not support --selftest (rc=${st_rc})" >&2
  else
    ok=0; e0=0; e1=0; e2=0; other=0
    [[ "$st_rc" -eq 0 ]] && ok=1 && e0=1
    [[ "$st_rc" -eq 1 ]] && e1=1
    [[ "$st_rc" -eq 2 ]] && e2=1
    [[ "$st_rc" -gt 2 ]] && other=1
    record_row "selftest" "abi" 1 "$ok" "$((1 - ok))" "$e0" "$e1" "$e2" "$other" 0 "$wall" "n/a"
    if [[ "$ok" -eq 0 ]]; then
      sed 's/^/    /' "${WORK_DIR}/selftest.out" >&2
    fi
  fi
fi

# 2. con-leche/pins/leanprover-lean4-v4.37.0.prelude.ndjson
if want_suite "prelude"; then
  PRELUDE="${KERNELS_DIR}/con-leche/pins/leanprover-lean4-v4.37.0.prelude.ndjson"
  if [[ -n "$KERNELS_DIR" && -f "$PRELUDE" ]]; then
    run_single_timed "prelude-4.37" "export" "0" "$PRELUDE" 1
    if [[ "$STDIN_SMOKE" -eq 1 ]]; then
      t0="$(date +%s%N)"
      set +e
      timeout "$TIMEOUT_SEC" "$BIN" --export - --batch "$BATCH" --fuel "$FUEL" < "$PRELUDE" >/dev/null 2>&1
      pipe_rc=$?
      set -e
      t1="$(date +%s%N)"
      wall="$(awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.3f", (b - a) / 1e9 }')"
      ok=0; e0=0; e1=0; e2=0; other=0
      [[ "$pipe_rc" -eq 0 ]] && ok=1 && e0=1
      [[ "$pipe_rc" -eq 1 ]] && e1=1
      [[ "$pipe_rc" -eq 2 ]] && e2=1
      [[ "$pipe_rc" -gt 2 ]] && other=1
      record_row "prelude-stdin" "pipe" 1 "$ok" "$((1 - ok))" "$e0" "$e1" "$e2" "$other" 0 "$wall" "n/a"
    fi
  else
    echo "SKIP prelude: ${PRELUDE} not found" >&2
  fi
fi

# 3. tenet-jvm/tests/exports/*.ndjson (expected verdicts from tenet-jvm/tests/negative.py)
if want_suite "tenet"; then
  TENET_DIR="${KERNELS_DIR}/tenet-jvm/tests/exports"
  if [[ -n "$KERNELS_DIR" && -d "$TENET_DIR" ]]; then
    M="${WORK_DIR}/tenet.tsv"
    : > "$M"
    for spec in \
      "0:nat_add_comm.ndjson" \
      "0:copy_potential.ndjson" \
      "0:nat_shift_huge.ndjson" \
      "0:nat_log2_not_native.ndjson" \
      "0:eta_struct_major_no_whnf.ndjson" \
      "0:eta_struct_major_and_no_whnf.ndjson" \
      "0:nested_arg_names_ctor.ndjson" \
      "0:eta437.ndjson" \
      "0:acc436.ndjson" \
      "1:nat_log2_not_native_bad.ndjson" \
      "1:nested_phantom_ill_typed.ndjson" \
      "1:nested_arg_names_ctor_ill_typed.ndjson" \
      "1:unsafe_nat_false.ndjson" \
      "1:unsafe_string_false.ndjson" \
      "1:nat_pow_huge.ndjson" \
      "1:loose_bvar_inductive.ndjson" \
      "1:partial_constructor_eta.ndjson"; do
      exp="${spec%%:*}"
      name="${spec#*:}"
      [[ -f "${TENET_DIR}/${name}" ]] && printf '%s\t%s\t%s\n' "$exp" "${TENET_DIR}/${name}" "$name" >> "$M"
    done
    run_manifest_suite "tenet-exports" "export" "--export" "$M"
  else
    echo "SKIP tenet-exports: ${TENET_DIR} not found" >&2
  fi
fi

# 4. con-leche/tests/arena/lean-arena-tests.tar.gz + arena-expected.txt
if want_suite "arena"; then
  ARENA_TAR="${KERNELS_DIR}/con-leche/tests/arena/lean-arena-tests.tar.gz"
  ARENA_EXP="${KERNELS_DIR}/con-leche/tests/arena-expected.txt"
  if [[ -n "$KERNELS_DIR" && -f "$ARENA_TAR" && -f "$ARENA_EXP" ]]; then
    ARENA_DIR="${WORK_DIR}/arena-tests"
    mkdir -p "$ARENA_DIR"
    tar xzf "$ARENA_TAR" -C "$ARENA_DIR"
    M="${WORK_DIR}/arena.tsv"
    awk -v dir="$ARENA_DIR" '
      /^[012] [^ ]+\.ndjson$/ {
        expt = $1; rel = $2;
        fp = dir "/" rel;
        printf "%s\t%s\t%s\n", expt, fp, rel
      }
    ' "$ARENA_EXP" > "${M}.raw"
    : > "$M"
    while IFS=$'\t' read -r exp fp lbl; do
      [[ -f "$fp" ]] && printf '%s\t%s\t%s\n' "$exp" "$fp" "$lbl" >> "$M"
    done < "${M}.raw"
    run_manifest_suite "con-leche-arena" "export" "--export" "$M"
  else
    echo "SKIP con-leche-arena: tarball or arena-expected.txt not found" >&2
  fi
fi

# 5. con-leche/tests/e2e/*.ndjson + e2e-expected.txt (single-file NDJSON rows)
if want_suite "e2e"; then
  E2E_DIR="${KERNELS_DIR}/con-leche/tests/e2e"
  E2E_EXP="${KERNELS_DIR}/con-leche/tests/e2e-expected.txt"
  if [[ -n "$KERNELS_DIR" && -d "$E2E_DIR" && -f "$E2E_EXP" ]]; then
    M="${WORK_DIR}/e2e.tsv"
    : > "$M"
    while read -r exp rel extra; do
      [[ -z "${exp:-}" || "$exp" == \#* ]] && continue
      [[ -n "${extra:-}" ]] && continue
      [[ "$exp" != "0" && "$exp" != "1" && "$exp" != "2" ]] && continue
      [[ "$rel" != *.ndjson ]] && continue
      fp="${E2E_DIR}/${rel}"
      [[ -f "$fp" ]] && printf '%s\t%s\t%s\n' "$exp" "$fp" "$rel" >> "$M"
    done < "$E2E_EXP"
    run_manifest_suite "con-leche-e2e" "export" "--export" "$M"
  else
    echo "SKIP con-leche-e2e: directory or e2e-expected.txt not found" >&2
  fi
fi

# 6. lean-meat/tests/{good,bad}/*.ndjson (good -> 0, bad -> 1|2)
if want_suite "lean-meat"; then
  LM_DIR="${KERNELS_DIR}/lean-meat/tests"
  if [[ -n "$KERNELS_DIR" && -d "${LM_DIR}/good" && -d "${LM_DIR}/bad" ]]; then
    M_GOOD="${WORK_DIR}/lm-good.tsv"
    M_BAD="${WORK_DIR}/lm-bad.tsv"
    find "${LM_DIR}/good" -maxdepth 1 -type f -name '*.ndjson' | sort | \
      awk '{ n = $0; sub(".*/", "good/", n); printf "0\t%s\t%s\n", $0, n }' > "$M_GOOD"
    find "${LM_DIR}/bad" -maxdepth 1 -type f -name '*.ndjson' | sort | \
      awk '{ n = $0; sub(".*/", "bad/", n); printf "12\t%s\t%s\n", $0, n }' > "$M_BAD"
    run_manifest_suite "lean-meat-good" "export" "--export" "$M_GOOD"
    run_manifest_suite "lean-meat-bad" "export" "--export" "$M_BAD"
  else
    echo "SKIP lean-meat: ${LM_DIR}/{good,bad} not found" >&2
  fi
fi

# 7. .olean suite (single-module smoke across discovered .olean files)
if want_suite "olean"; then
  if [[ -n "$OLEAN_DIR" && -d "$OLEAN_DIR" ]]; then
    M_OL="${WORK_DIR}/olean.tsv"
    find "$OLEAN_DIR" -maxdepth 3 -type f -name '*.olean' | sort | \
      awk -v d="$OLEAN_DIR" '{ lbl = $0; sub("^" d "/", "", lbl); printf "012\t%s\t%s\n", $0, lbl }' > "$M_OL"
    run_manifest_suite "olean-single" "olean" "--olean" "$M_OL"
  else
    echo "SKIP olean-single: no --olean-dir found" >&2
  fi
fi

# 8. .ixe v6 Init / Init+Std / extra containers
if want_suite "ixe"; then
  if [[ -n "$INIT_IXE" ]]; then
    if [[ -f "$INIT_IXE" ]]; then
      run_single_timed "ixe-init" "ixe" "0" "$INIT_IXE" "$THREADS"
    else
      echo "SKIP ixe-init: $INIT_IXE not found" >&2
    fi
  fi
  if [[ -n "$INITSTD_IXE" ]]; then
    if [[ -f "$INITSTD_IXE" ]]; then
      run_single_timed "ixe-initstd" "ixe" "0" "$INITSTD_IXE" "$THREADS"
    else
      echo "SKIP ixe-initstd: $INITSTD_IXE not found" >&2
    fi
  fi
  idx=0
  for xi in "${EXTRA_IXES[@]}"; do
    idx=$((idx + 1))
    if [[ -f "$xi" ]]; then
      bname="$(basename "$xi" .ixe)"
      run_single_timed "ixe-${bname}" "ixe" "0" "$xi" "$THREADS"
    else
      echo "SKIP ixe-extra-${idx}: $xi not found" >&2
    fi
  done
  if [[ -z "$INIT_IXE" && -z "$INITSTD_IXE" && "${#EXTRA_IXES[@]}" -eq 0 ]]; then
    echo "SKIP ixe: pass --init-ixe / --initstd-ixe / --extra-ixe to benchmark .ixe v6 containers" >&2
  fi
fi

printf '%s\n' "------------------------------------------------------------------------------------------------------------"
echo "Suites executed: ${TOTAL_SUITES}"
exit "$ANY_FAIL"
