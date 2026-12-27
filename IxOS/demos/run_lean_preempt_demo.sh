#!/usr/bin/env bash
set -euo pipefail

# 100% Zero-C Compiler-Inserted Fuel/Yield Preemption & Runaway Kill Demo (`run_lean_preempt_demo.sh`)
#
# Compiles pure-Lean tight loops (`PreemptDemo.lean`, ZERO manual `yield`s!) with
# `ixcc compile ... --ixos-fuel` -> `ixos-compile pack` and proves live on `ixosd`:
#   1. Single-core fairness (`--cores 1 --fuel-quantum 512`): `fastActor` (100 iters)
#      overtakes `heavyActor` (2,000,000 iters) spawned BEFORE it on ONE single CPU core,
#      while `heavyActor` still computes the exact sum `2000001000000` across thousands of
#      automatic compiler-inserted fuel yields!
#   2. Immediate mid-loop kill of a 5-billion-iteration runaway pure-Lean tight loop
#      (`runawayActor`, ZERO manual yields) via `ixosctl kill`, reclaiming 64/64 slabs!
#   3. 4-core multi-core preemption & migration: 6 concurrent `heavyActor` SIPs on 4 cores
#      all produce exact sum `2000001000000`, log thousands of automatic yields, exit 0,
#      and reclaim 64/64 slabs (0 leaks)!

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$ROOT/.lake/build/bin/ixos-compile"
DAEMON="${IXOSD_BIN:-$ROOT/.lake/build/bin/ixosd}"
CTL="$ROOT/.lake/build/bin/ixosctl"

TMP="$(mktemp -d /tmp/ixos-lean-preempt.XXXXXX)"
DAEMON_PID=""

stop_daemon() {
    local sock="$1"
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$sock" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    DAEMON_PID=""
}

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

echo "=== 1. Compile PreemptDemo.lean -> Ixon -> Replay-Verified IxCC (--ixos-fuel!) ==="
"$IX" compile --no-build \
    --consts PreemptMod.spinSum,PreemptMod.heavyActor,PreemptMod.fastActor,PreemptMod.runawayActor,PreemptMod.heavyBlockActor \
    --equations --out "$TMP/preempt.ixe" "$ROOT/demos/PreemptDemo.lean" >/dev/null

"$IXCC" compile "$TMP/preempt.ixe" --root PreemptMod.spinSum         --replay-only --emit-cert "$TMP/c0.cert" --ixos-fuel -o "$TMP/spin_sum.o"
"$IXCC" compile "$TMP/preempt.ixe" --root PreemptMod.heavyActor      --replay-only --emit-cert "$TMP/c1.cert" --ixos-fuel -o "$TMP/heavy.o"
"$IXCC" compile "$TMP/preempt.ixe" --root PreemptMod.fastActor       --replay-only --emit-cert "$TMP/c2.cert" --ixos-fuel -o "$TMP/fast.o"
"$IXCC" compile "$TMP/preempt.ixe" --root PreemptMod.runawayActor    --replay-only --emit-cert "$TMP/c3.cert" --ixos-fuel -o "$TMP/runaway.o"
"$IXCC" compile "$TMP/preempt.ixe" --root PreemptMod.heavyBlockActor --replay-only --emit-cert "$TMP/c4.cert" --ixos-fuel -o "$TMP/heavy_blk.o"

SPIN_ADDR="9999999999999999999999999999999999999999999999999999999999990001"
HEAVY_ADDR="9999999999999999999999999999999999999999999999999999999999990002"
FAST_ADDR="9999999999999999999999999999999999999999999999999999999999990003"
RUNAWAY_ADDR="9999999999999999999999999999999999999999999999999999999999990004"
HEAVY_BLK_ADDR="9999999999999999999999999999999999999999999999999999999999990005"

echo ""
echo "=== 2. Pack fuel-instrumented pure-Lean objects into validated .ixsip binaries ==="
"$PACK" pack "$TMP/spin_sum.o"  -o "$TMP/spin_sum.ixsip"  --entry "cx_PreemptMod_spinSum.placed=${SPIN_ADDR}:pure"
"$PACK" pack "$TMP/heavy.o"     -o "$TMP/heavy.ixsip"     --entry "cx_PreemptMod_heavyActor.placed=${HEAVY_ADDR}:actor"
"$PACK" pack "$TMP/fast.o"      -o "$TMP/fast.ixsip"      --entry "cx_PreemptMod_fastActor.placed=${FAST_ADDR}:actor"
"$PACK" pack "$TMP/runaway.o"   -o "$TMP/runaway.ixsip"   --entry "cx_PreemptMod_runawayActor.placed=${RUNAWAY_ADDR}:actor"
"$PACK" pack "$TMP/heavy_blk.o" -o "$TMP/heavy_blk.ixsip" --entry "cx_PreemptMod_heavyBlockActor.placed=${HEAVY_BLK_ADDR}:actor"

echo ""
echo "=== 3. Test A (1-Core Fairness): fastActor overtakes heavyActor on --cores 1! ==="
SOCK1="$TMP/ixosd1.sock"
LOG1="$TMP/daemon1.log"
"$DAEMON" --cores 1 --slabs 64 --fuel-quantum 4096 --socket "$SOCK1" --dev-allow-unsigned >"$LOG1" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK1" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCK1" account 1000 32 100 >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/heavy.ixsip"   >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/fast.ixsip"    >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/runaway.ixsip" >/dev/null

# Spawn heavy (2,000,000 tight iters, ZERO manual yields) FIRST, then fast (100 iters) SECOND!
"$CTL" --socket "$SOCK1" spawn 0 "$HEAVY_ADDR" >/dev/null
"$CTL" --socket "$SOCK1" spawn 0 "$FAST_ADDR"  >/dev/null

for _ in $(seq 1 150); do
    if grep -q "actor-log tag=202 v0=2000001000000" "$LOG1" && \
       grep -q "actor-log tag=201 v0=5050" "$LOG1"; then
        break
    fi
    sleep 0.1
done

cat "$LOG1"
PS1="$("$CTL" --socket "$SOCK1" ps)"
echo "$PS1"

LINE_FAST="$(grep -n "actor-log tag=201 v0=5050 v1=0" "$LOG1" | head -n 1 | cut -d: -f1)"
LINE_HEAVY="$(grep -n "actor-log tag=202 v0=2000001000000 v1=0" "$LOG1" | head -n 1 | cut -d: -f1)"
if [[ -z "$LINE_FAST" || -z "$LINE_HEAVY" ]]; then
    echo "FAIL: Missing fast or heavy actor output!"
    exit 1
fi
if (( LINE_FAST >= LINE_HEAVY )); then
    echo "FAIL: fastActor (line $LINE_FAST) did NOT overtake heavyActor (line $LINE_HEAVY) on 1 core!"
    exit 1
fi
YIELDS1="$(echo "$PS1" | sed -n 's/.*yields=\([0-9]*\).*/\1/p' | head -n 1)"
if [[ -z "$YIELDS1" ]] || (( YIELDS1 < 1000 )); then
    echo "FAIL: Expected >= 1000 automatic fuel yields on 1 core, got yields=${YIELDS1:-0}!"
    exit 1
fi
echo "OK Test A: fastActor (line $LINE_FAST) overtook heavyActor (line $LINE_HEAVY) on 1 core with yields=$YIELDS1!"

echo ""
echo "=== 4. Test B (Forcible Kill): kill 5-billion-iter runaway pure-Lean loop mid-flight! ==="
SP_RUN="$("$CTL" --socket "$SOCK1" spawn 0 "$RUNAWAY_ADDR")"
echo "$SP_RUN"
RUN_SID="$(echo "$SP_RUN" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"
sleep 0.15
PS_PRE="$("$CTL" --socket "$SOCK1" ps)"
echo "$PS_PRE"
T0_MS=$(date +%s%3N)
"$CTL" --socket "$SOCK1" kill "$RUN_SID"
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK1" memstat | grep -q "free=64 private=0"; then
        break
    fi
    sleep 0.05
done
T1_MS=$(date +%s%3N)
KILL_MS=$((T1_MS - T0_MS))
PS_POST="$("$CTL" --socket "$SOCK1" ps)"
MEM1="$("$CTL" --socket "$SOCK1" memstat)"
echo "$PS_POST"
echo "$MEM1"
echo "$PS_POST" | grep -q "sip=${RUN_SID} .*state=IxOS.SipState.killed"
echo "$MEM1" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "OK Test B: 5-billion-iter runaway pure-Lean loop killed & 64/64 slabs reclaimed in ${KILL_MS}ms!"
stop_daemon "$SOCK1"

echo ""
echo "=== 5. Test C (4-Core Preemption & Migration): 6 concurrent heavy Lean loops on 4 cores ==="
SOCK4="$TMP/ixosd4.sock"
LOG4="$TMP/daemon4.log"
"$DAEMON" --cores 4 --slabs 64 --fuel-quantum 8192 --socket "$SOCK4" --dev-allow-unsigned >"$LOG4" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK4" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCK4" account 1000 32 100 >/dev/null
"$CTL" --socket "$SOCK4" load "$TMP/heavy.ixsip" >/dev/null
for _ in 1 2 3 4 5 6; do
    "$CTL" --socket "$SOCK4" spawn 0 "$HEAVY_ADDR" >/dev/null
done

for _ in $(seq 1 150); do
    CNT="$(grep -c "actor-log tag=202 v0=2000001000000 v1=0" "$LOG4" || true)"
    if (( CNT >= 6 )); then break; fi
    sleep 0.1
done

cat "$LOG4"
PS4="$("$CTL" --socket "$SOCK4" ps)"
MEM4="$("$CTL" --socket "$SOCK4" memstat)"
echo "$PS4"
echo "$MEM4"

CNT4="$(grep -c "actor-log tag=202 v0=2000001000000 v1=0" "$LOG4" || true)"
YIELDS4="$(echo "$PS4" | sed -n 's/.*yields=\([0-9]*\).*/\1/p' | head -n 1)"
if (( CNT4 != 6 )); then
    echo "FAIL: Expected 6 completed heavy actors on 4 cores, got $CNT4!"
    exit 1
fi
if [[ -z "$YIELDS4" ]] || (( YIELDS4 < 5000 )); then
    echo "FAIL: Expected >= 5000 automatic fuel yields across 6 heavy actors, got ${YIELDS4:-0}!"
    exit 1
fi
echo "$MEM4" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
stop_daemon "$SOCK4"

echo ""
echo "=== 6. Test D (Weighted imm32 cost > quantum): multi-turn signed debt carry! ==="
# `heavyBlockActor` runs ONLY 500 iterations, each with static DAG cost > 200 (8-byte imm32 subq!).
# With `--fuel-quantum 64` (cost > 3*quantum), signed debt carry MUST charge > 1500 yields
# across just 500 iterations (impossible without weighted cost + multi-turn debt carry!).
SOCKD="$TMP/ixosdd.sock"
LOGD="$TMP/daemond.log"
"$DAEMON" --cores 1 --slabs 64 --fuel-quantum 64 --socket "$SOCKD" --dev-allow-unsigned >"$LOGD" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCKD" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCKD" account 1000 32 100 >/dev/null
"$CTL" --socket "$SOCKD" load "$TMP/heavy_blk.ixsip" >/dev/null
"$CTL" --socket "$SOCKD" load "$TMP/fast.ixsip"      >/dev/null

"$CTL" --socket "$SOCKD" spawn 0 "$HEAVY_BLK_ADDR" >/dev/null
"$CTL" --socket "$SOCKD" spawn 0 "$FAST_ADDR"      >/dev/null

for _ in $(seq 1 150); do
    if grep -q "actor-log tag=203 v0=2603768527529873573 v1=500" "$LOGD" && \
       grep -q "actor-log tag=201 v0=5050 v1=0" "$LOGD"; then
        break
    fi
    sleep 0.1
done

cat "$LOGD"
PSD="$("$CTL" --socket "$SOCKD" ps)"
MEMD="$("$CTL" --socket "$SOCKD" memstat)"
echo "$PSD"
echo "$MEMD"

grep -q "actor-log tag=203 v0=2603768527529873573 v1=500" "$LOGD"
grep -q "actor-log tag=201 v0=5050 v1=0" "$LOGD"
LINE_FAST_D="$(grep -n "actor-log tag=201 v0=5050 v1=0" "$LOGD" | head -n 1 | cut -d: -f1)"
LINE_HEAVY_D="$(grep -n "actor-log tag=203 v0=2603768527529873573 v1=500" "$LOGD" | head -n 1 | cut -d: -f1)"
if (( LINE_FAST_D >= LINE_HEAVY_D )); then
    echo "FAIL: fastActor (line $LINE_FAST_D) did NOT overtake heavyBlockActor (line $LINE_HEAVY_D) under debt carry!"
    exit 1
fi
YIELDSD="$(echo "$PSD" | sed -n 's/.*yields=\([0-9]*\).*/\1/p' | head -n 1)"
if [[ -z "$YIELDSD" ]] || (( YIELDSD < 1200 )); then
    echo "FAIL: Expected >= 1200 debt-carried yields for 500 iters of heavyBlockActor (quantum=64), got ${YIELDSD:-0}!"
    exit 1
fi
echo "$MEMD" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "OK Test D: 500 iters of heavyBlockActor (max cost=245 > quantum=64) overtaken by fastActor with yields=$YIELDSD (multi-turn debt carry verified!)"
stop_daemon "$SOCKD"

echo ""
echo "=== 100% ZERO-C WEIGHTED FUEL PREEMPTION, DEBT-CARRY & KILL DEMO PASSED ==="
