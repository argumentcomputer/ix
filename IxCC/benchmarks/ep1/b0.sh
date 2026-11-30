#!/usr/bin/env bash
# EP1 B0 measurement matrix (untrusted measurement code). One stream of
# compile-then-run jobs; the caller runs streams in parallel, each under
# `flock -s ~/runs/heavy.lock`. Every step runs in its own systemd scope with
# a memory cap.
#
#   b0.sh ROOT STREAM
#
# ROOT holds bin/ixcc, frz/<fixture>/ (freeze.sh) and receives out/. STREAM is
#   blake3          ep1-blake3-struct under --rc off, on, auto
#   k4              K4 blake3 under --rc auto at test size (object linked with
#                   bench-peers' C harness, ROOT/scratch/ixcc_harness.c)
#   gl, gl-small, gl-pfree, gl-pfree-small
#                   ep1-goldilocks[-pfree][-small] under --rc off, on, auto
#   gate-gl         the L1b gate: ep1-goldilocks (verbatim CertiFRI, full range) with
#                   --rc on --embed-cert, then verify-exe, then n = 0..31, 10^3..10^8
#                   checked against ROOT/oracle/ep1-goldilocks.twin when present
# Limits: compile 30 min, run 10 min; a size ladder stops after the first run
# that fails or takes over 60 s.
set -uo pipefail
root=$(realpath "$1"); stream=$2
here=$(dirname "$(realpath "$0")")
m="$here/measure.sh"
mem=${B0_MEMORY_MAX:-30G}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-16}
capped() { systemd-run --user --scope --quiet -p MemoryMax="$mem" -p MemorySwapMax=0 "$@"; }
ladder() { # EXE OUT N...
  local exe=$1 out=$2; shift 2
  for n in "$@"; do
    capped "$m" run "$exe" "$out" "$n" 600
    read -r _ st _ ms _ < "$out/run.$n.status"
    if [ "$st" != 0 ] || [ "$ms" -gt 60000 ]; then break; fi
  done
}
sweep() { # EXE OUT N... (every size, whatever the outcome)
  local exe=$1 out=$2; shift 2
  for n in "$@"; do capped "$m" run "$exe" "$out" "$n" 600; done
}
fixture() { # NAME MODE RUNNER ARGS...
  local f=$1 rc=$2 runner=$3; shift 3
  local out="$root/out/$f/rc-$rc"
  echo "== $f --rc $rc $(date -Is)"
  capped "$m" compile "$root/bin/ixcc" "$root/frz/$f" "$out" "$rc" 1800 exe
  if [ -x "$out/exe" ]; then "$runner" "$out/exe" "$out" "$@"; fi
}
case "$stream" in
  blake3)
    for rc in off on auto; do
      fixture ep1-blake3-struct "$rc" ladder 1 100 1000 10000 100000 1000000
    done
    ;;
  k4)
    # K4 blake3 (ByteArray result): object only, linked with bench-peers' C harness
    out="$root/out/blake3/rc-auto"
    echo "== blake3 (K4) --rc auto $(date -Is)"
    capped "$m" compile "$root/bin/ixcc" "$root/frz/blake3" "$out" auto 1800 obj
    if [ -f "$out/obj.o" ]; then
      cc -O2 -fno-omit-frame-pointer -DRET_BLAKE3 "$root/scratch/ixcc_harness.c" "$out/obj.o" -o "$out/exe" &&
        ( ulimit -s "$(ulimit -H -s)"; capped "$m" run "$out/exe" "$out" 8193 1800 )
    fi ;;
  gl-small)
    for rc in off on auto; do
      fixture ep1-goldilocks-small "$rc" ladder 1000 100000 1000000 10000000 100000000
    done ;;
  gl)
    for rc in off on auto; do
      fixture ep1-goldilocks "$rc" sweep 0 1 2 10 20 22 23 24 25 26 27 28 29 30 31 1000 100000
    done ;;
  gl-pfree)
    for rc in off on auto; do
      fixture ep1-goldilocks-pfree "$rc" sweep 0 1 2 10 20 22 23 24 25 26 27 28 29 30 31 1000 100000
    done ;;
  gl-pfree-small)
    for rc in off on auto; do
      fixture ep1-goldilocks-pfree-small "$rc" ladder 1000 100000 1000000 10000000 100000000
    done ;;
  gate-gl)
    f=ep1-goldilocks; out="$root/out/gate/$f"
    echo "== gate $f --rc on --embed-cert $(date -Is)"
    B0_COMPILE_FLAGS=--embed-cert capped "$m" compile "$root/bin/ixcc" "$root/frz/$f" "$out" on 1800 exe
    if [ -x "$out/exe" ]; then
      capped "$m" verify "$root/bin/ixcc" "$out/exe" "$out" 600
      ns=($(seq 0 31) 1000 100000 1000000 10000000 100000000)
      sweep "$out/exe" "$out" "${ns[@]}"
      twin="$root/oracle/$f.twin"
      if [ -x "$twin" ]; then
        for n in "${ns[@]}"; do
          got=$(cat "$out/run.$n.stdout"); want=$("$twin" "$n")
          if [ "$got" = "$want" ]; then echo "oracle n=$n OK"; else echo "oracle n=$n MISMATCH got=$got want=$want"; fi
        done
      fi
    fi ;;
  *) echo "unknown stream $stream" >&2; exit 2 ;;
esac
echo "== done $stream $(date -Is)"
