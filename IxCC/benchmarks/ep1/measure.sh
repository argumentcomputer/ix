#!/usr/bin/env bash
# EP1 B0 measurement glue (untrusted measurement code). Compiles a frozen
# closure (`freeze.sh`) on IxCC's certified route and runs the result, each
# step under GNU time (wall time and peak RSS) and a wall-clock limit.
#
#   measure.sh compile IXCC FROZEN_DIR OUT_DIR RC LIMIT_S [exe|obj]
#   measure.sh run     EXE OUT_DIR N LIMIT_S
#   measure.sh verify  IXCC EXE OUT_DIR LIMIT_S
#
# `compile` runs `ixcc compile FROZEN/closure.ixe --equations FROZEN/equations.json
# --root entry -o OUT/obj.o [--exe OUT/exe --stack 4 GiB --region 32 GiB] --rc RC --stats`
# (bench-peers' `ixcc` row, with an explicit --rc) and writes
# OUT/compile.{stdout,stderr,time,status}. `run` runs EXE N and writes
# OUT/run.N.{stdout,stderr,time,status}. A step past its limit is killed
# (`timeout`, SIGTERM then SIGKILL 30 s later) and its status is 124.
# `compile` adds the flags in B0_COMPILE_FLAGS (for example `--embed-cert`);
# `verify` runs `ixcc verify-exe EXE` into OUT/verify.*.
# Run under `flock -s ~/runs/heavy.lock` and a memory cap.
set -uo pipefail
stack=4294967296; region=34359738368
timed() { # OUT_PREFIX LIMIT CMD...
  local p=$1 lim=$2; shift 2
  local t0 t1 st
  t0=$(date +%s%N)
  /usr/bin/time -v -o "$p.time" timeout -k 30 "$lim" "$@" > "$p.stdout" 2> "$p.stderr"
  st=$?
  t1=$(date +%s%N)
  echo "status $st wall_ms $(( (t1 - t0) / 1000000 )) limit_s $lim" > "$p.status"
  echo "$(basename "$p"): $(cat "$p.status"), $(grep -h 'Maximum resident' "$p.time" | sed 's/.*: //') KiB max RSS"
}
case "$1" in
  compile)
    ixcc=$2; frz=$3; out=$4; rc=$5; lim=$6; kind=${7:-exe}
    mkdir -p "$out"
    args=(compile "$frz/closure.ixe" --equations "$frz/equations.json" --root entry -o "$out/obj.o")
    [ "$kind" = exe ] && args+=(--exe "$out/exe" --stack $stack --region $region)
    args+=(--rc "$rc" --stats)
    # shellcheck disable=SC2206
    [ -n "${B0_COMPILE_FLAGS:-}" ] && args+=($B0_COMPILE_FLAGS)
    echo "$ixcc ${args[*]}" > "$out/compile.cmd"
    timed "$out/compile" "$lim" "$ixcc" "${args[@]}" ;;
  run)
    exe=$2; out=$3; n=$4; lim=$5
    mkdir -p "$out"
    timed "$out/run.$n" "$lim" "$exe" "$n" ;;
  verify)
    ixcc=$2; exe=$3; out=$4; lim=$5
    mkdir -p "$out"
    timed "$out/verify" "$lim" "$ixcc" verify-exe "$exe" ;;
  *) echo "usage: measure.sh compile|run|verify ..." >&2; exit 2 ;;
esac
