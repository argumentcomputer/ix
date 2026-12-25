#!/usr/bin/env bash
set -euo pipefail

# 100% Zero-C Multi-Slab Dynamic Heap Growth & Cross-SIP Defragmentation Demo
# (`run_lean_multislab_demo.sh`)
#
# Compiles pure-Lean heap-heavy roots (`MultiSlabDemo.lean`) via
# `ix` -> replay-verified `ixcc --ixos` -> `ixos-compile pack` (ZERO C compiler!)
# and proves live on `ixosd`:
#   Test A (Cross-SIP Physical Slab Reuse in 8-Slab Pool!):
#     Two concurrent `burstActor` SIPs on `--cores 1 --slabs 8`:
#     Each allocates 12,000 live cons cells (~288 KiB = 5 slabs!), keeps a live heap-allocated
#     `UList` `[10, 20, 30]` created on slab 5, compacts 5 slabs -> 1 slab at the step boundary
#     returning 4 physical slabs to the global pool while still alive, yields so the sibling SIP
#     reuses those exact physical slabs (5+5=10 > 8 would OOM without compaction!), verifies the
#     relocated `[10, 20, 30]` list (`sum=60`), runs a 2nd 10,000-cell burst, and reclaims 8/8 slabs!
#   Test B (Multi-Core Preemption + Multi-Slab `:pure` Scalar & Heap-Evacuated Returns):
#     4 concurrent `burstActor`s + `pureCallerActor` calling multi-slab `:pure` `bigListSum`
#     and `bigListSummary` (evacuating `ListSummary` from slab 5 -> `PF_R` frozen arena) on
#     `--cores 4 --slabs 64 --fuel-quantum 1024`, asserting exact sums and 64/64 reclaimed slabs!
#   Test C (Adversarial Quota OOM Control):
#     `oomActor` (20,000 live cells = 8 slabs) inside a 3-slab quota account fails closed with
#     `.heap` OOM (`exited 65`) and reclaims 64/64 slabs (0 leaks)!
#   Test D (Single-Slab Control Contrast):
#     Exact same `burstActor` compiled WITHOUT `--ixos-slab` (`--ixos-fuel` only) hits the old
#     64 KiB cap (`exited 65`), proving `--ixos-slab` unlocks multi-slab pure-Lean heaps!

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$ROOT/.lake/build/bin/ixos-compile"
DAEMON="${IXOSD_BIN:-$ROOT/.lake/build/bin/ixosd}"
CTL="$ROOT/.lake/build/bin/ixosctl"

TMP="$(mktemp -d /tmp/ixos-lean-multislab.XXXXXX)"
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

echo "=== 1. Compile MultiSlabDemo.lean -> Ixon -> Replay-Verified IxCC (--ixos!) ==="
"$IX" compile --no-build \
    --consts MultiSlabMod.bigListSum,MultiSlabMod.bigListSummary,MultiSlabMod.burstActor,MultiSlabMod.pureCallerActor,MultiSlabMod.oomActor \
    --equations --out "$TMP/multislab.ixe" "$ROOT/demos/MultiSlabDemo.lean" >/dev/null

"$IXCC" compile "$TMP/multislab.ixe" --root MultiSlabMod.bigListSum      --replay-only --emit-cert "$TMP/c0.cert" --ixos -o "$TMP/big_sum.o"
"$IXCC" compile "$TMP/multislab.ixe" --root MultiSlabMod.bigListSummary  --replay-only --emit-cert "$TMP/c1.cert" --ixos -o "$TMP/big_summary.o"
"$IXCC" compile "$TMP/multislab.ixe" --root MultiSlabMod.burstActor      --replay-only --emit-cert "$TMP/c2.cert" --ixos -o "$TMP/burst.o"
"$IXCC" compile "$TMP/multislab.ixe" --root MultiSlabMod.pureCallerActor --replay-only --emit-cert "$TMP/c3.cert" --ixos -o "$TMP/caller.o"
"$IXCC" compile "$TMP/multislab.ixe" --root MultiSlabMod.oomActor        --replay-only --emit-cert "$TMP/c4.cert" --ixos -o "$TMP/oom.o"
# Single-slab control (fuel only, NO --ixos-slab!)
"$IXCC" compile "$TMP/multislab.ixe" --root MultiSlabMod.burstActor      --replay-only --emit-cert "$TMP/c5.cert" --ixos-fuel -o "$TMP/burst_noslab.o"

NAT_T="aa00000000000000000000000000000000000000000000000000000000000001"
SUMM_T="aa00000000000000000000000000000000000000000000000000000000000002"

BIGSUM_ADDR="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0001"
BIGSUMM_ADDR="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0002"
BURST_ADDR="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0003"
CALLER_ADDR="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0004"
OOM_ADDR="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0005"
NOSLAB_ADDR="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb0006"

echo ""
echo "=== 2. Pack multi-slab pure-Lean objects into validated .ixsip binaries ==="
"$PACK" pack "$TMP/big_sum.o"     -o "$TMP/big_sum.ixsip" --init cx_init \
    --entry "cx_MultiSlabMod_bigListSum.placed=${BIGSUM_ADDR}:pure" \
    --param "word:${NAT_T}" --param "chan-send:${NAT_T}" --ret "${NAT_T}"
"$PACK" pack "$TMP/big_summary.o" -o "$TMP/big_summary.ixsip" --init cx_init \
    --entry "cx_MultiSlabMod_bigListSummary.placed=${BIGSUMM_ADDR}:pure" \
    --param "word:${NAT_T}" --param "chan-send:${SUMM_T}" --ret "${SUMM_T}"
"$PACK" pack "$TMP/burst.o"       -o "$TMP/burst.ixsip" --init cx_init \
    --entry "cx_MultiSlabMod_burstActor.placed=${BURST_ADDR}:actor"
"$PACK" pack "$TMP/caller.o"      -o "$TMP/caller.ixsip" --init cx_init \
    --entry "cx_MultiSlabMod_pureCallerActor.placed=${CALLER_ADDR}:actor"
"$PACK" pack "$TMP/oom.o"         -o "$TMP/oom.ixsip" --init cx_init \
    --entry "cx_MultiSlabMod_oomActor.placed=${OOM_ADDR}:actor"
"$PACK" pack "$TMP/burst_noslab.o" -o "$TMP/burst_noslab.ixsip" --init cx_init \
    --entry "cx_MultiSlabMod_burstActor.placed=${NOSLAB_ADDR}:actor"

echo ""
echo "=== 3. Test A (Cross-SIP Physical Slab Reuse in 8-Slab Pool!): 2 concurrent burstActors ==="
# 2 concurrent actors, each peaking at 5 slabs (12,000 live cons cells = 288 KiB!) inside an
# 8-slab global pool (5 + 5 = 10 > 8 -> impossible without live boundary compaction!).
SOCKA="$TMP/ixosda.sock"
LOGA="$TMP/daemona.log"
"$DAEMON" --cores 1 --slabs 8 --fuel-quantum 4000000 --socket "$SOCKA" --dev-allow-unsigned >"$LOGA" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCKA" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCKA" account 1000 8 100 >/dev/null
"$CTL" --socket "$SOCKA" load "$TMP/burst.ixsip" >/dev/null

# Spawn BOTH actors atomically via `spawn-bidir` BEFORE waking core 0 so both are guaranteed
# simultaneously live inside the 8-slab pool (5 + 5 = 10 > 8 without live boundary compaction!).
"$CTL" --socket "$SOCKA" spawn-bidir 0 "$BURST_ADDR" "$BURST_ADDR" "$NAT_T" "$NAT_T" 1 >/dev/null

for _ in $(seq 1 100); do
    CNT="$(grep -c "actor-log tag=302 v0=50005000 v1=122011060" "$LOGA" || true)"
    if (( CNT >= 2 )); then break; fi
    sleep 0.1
done

cat "$LOGA"
PSA="$("$CTL" --socket "$SOCKA" ps)"
MEMA="$("$CTL" --socket "$SOCKA" memstat)"
echo "$PSA"
echo "$MEMA"

CNT301="$(grep -c "actor-log tag=301 v0=72006000 v1=12000" "$LOGA" || true)"
CNT302="$(grep -c "actor-log tag=302 v0=50005000 v1=122011060" "$LOGA" || true)"
if (( CNT301 != 2 || CNT302 != 2 )); then
    echo "FAIL Test A: Expected 2x tag=301 and 2x tag=302 in 8-slab pool, got 301=$CNT301 302=$CNT302!"
    exit 1
fi
L_S0_B1="$(grep -n "\[sip 0 @ core 0\] actor-log tag=301" "$LOGA" | head -n 1 | cut -d: -f1)"
L_S1_B1="$(grep -n "\[sip 1 @ core 0\] actor-log tag=301" "$LOGA" | head -n 1 | cut -d: -f1)"
L_S0_B2="$(grep -n "\[sip 0 @ core 0\] actor-log tag=302" "$LOGA" | head -n 1 | cut -d: -f1)"
if [[ -z "$L_S0_B1" || -z "$L_S1_B1" || -z "$L_S0_B2" ]] || (( L_S1_B1 >= L_S0_B2 )); then
    echo "FAIL Test A: Expected simultaneous interleaving (sip 1 burst1 line ${L_S1_B1:-?} BEFORE sip 0 burst2 line ${L_S0_B2:-?})!"
    exit 1
fi
echo "$PSA" | grep -q "sip=0 .*state=IxOS.SipState.exited 0"
echo "$PSA" | grep -q "sip=1 .*state=IxOS.SipState.exited 0"
echo "$MEMA" | grep -q "totalSlabs=8 free=8 private=0 frozen=0 inTransit=0 arenas=0"
echo "OK Test A: 2 simultaneously live 5-slab burstActors interleaved (sip0:L$L_S0_B1 -> sip1:L$L_S1_B1 -> sip0:L$L_S0_B2), compacted & reused slabs inside an 8-slab pool (relocated UList sum=60 verified)!"
stop_daemon "$SOCKA"

echo ""
echo "=== 4. Test B (4-Core Preemption + Multi-Slab :pure Scalar & Evacuated Heap Return) ==="
SOCKB="$TMP/ixosdb.sock"
LOGB="$TMP/daemonb.log"
"$DAEMON" --cores 4 --slabs 64 --fuel-quantum 1024 --socket "$SOCKB" --dev-allow-unsigned >"$LOGB" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCKB" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCKB" account 1000 64 100 >/dev/null
"$CTL" --socket "$SOCKB" account 2000 3 100  >/dev/null
"$CTL" --socket "$SOCKB" load "$TMP/big_sum.ixsip"     >/dev/null
"$CTL" --socket "$SOCKB" load "$TMP/big_summary.ixsip" >/dev/null
"$CTL" --socket "$SOCKB" load "$TMP/burst.ixsip"       >/dev/null
"$CTL" --socket "$SOCKB" load "$TMP/caller.ixsip"      >/dev/null
"$CTL" --socket "$SOCKB" load "$TMP/oom.ixsip"         >/dev/null
"$CTL" --socket "$SOCKB" load "$TMP/burst_noslab.ixsip" >/dev/null

# Spawn 4 concurrent burstActors + 1 pureCallerActor under aggressive preemption (quantum=1024)!
for _ in 1 2 3 4; do
    "$CTL" --socket "$SOCKB" spawn 0 "$BURST_ADDR" >/dev/null
done
"$CTL" --socket "$SOCKB" spawn 0 "$CALLER_ADDR" \
    "$SUMM_T" "$SUMM_T" \
    "slot=${BIGSUM_ADDR}:${NAT_T}:${NAT_T}" \
    "slot=${BIGSUMM_ADDR}:${NAT_T}:${SUMM_T}" >/dev/null

for _ in $(seq 1 150); do
    CB="$(grep -c "actor-log tag=302 v0=50005000 v1=122011060" "$LOGB" || true)"
    CC="$(grep -c "actor-log tag=303 v0=72006000 v1=12000" "$LOGB" || true)"
    if (( CB >= 4 && CC >= 1 )); then break; fi
    sleep 0.1
done
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCKB" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done

cat "$LOGB"
PSB="$("$CTL" --socket "$SOCKB" ps)"
MEMB="$("$CTL" --socket "$SOCKB" memstat)"
echo "$PSB"
echo "$MEMB"

CB="$(grep -c "actor-log tag=302 v0=50005000 v1=122011060" "$LOGB" || true)"
CC="$(grep -c "actor-log tag=303 v0=72006000 v1=12000" "$LOGB" || true)"
if (( CB != 4 || CC != 1 )); then
    echo "FAIL Test B: Expected 4x burstActor and 1x pureCallerActor, got burst=$CB caller=$CC!"
    exit 1
fi
echo "$MEMB" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "OK Test B: 4 concurrent multi-slab actors + multi-slab :pure scalar & evacuated-heap calls passed under preemption!"

echo ""
echo "=== 5. Test C (Adversarial Quota OOM): 8-slab actor under 3-slab quota -> exit 65 ==="
SP_OOM="$("$CTL" --socket "$SOCKB" spawn 1 "$OOM_ADDR")"
echo "$SP_OOM"
OOM_SID="$(echo "$SP_OOM" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCKB" ps | grep -q "sip=${OOM_SID} .*state=IxOS.SipState.exited 65"; then
        break
    fi
    sleep 0.05
done
PSC="$("$CTL" --socket "$SOCKB" ps)"
MEMC="$("$CTL" --socket "$SOCKB" memstat)"
echo "$PSC" | grep "sip=${OOM_SID} "
echo "$MEMC"
echo "$PSC" | grep -q "sip=${OOM_SID} .*state=IxOS.SipState.exited 65"
echo "$MEMC" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "OK Test C: Quota-exceeding 8-slab actor failed closed (exited 65) and reclaimed 64/64 slabs!"

echo ""
echo "=== 6. Test D (Single-Slab Control Contrast): same burstActor WITHOUT --ixos-slab -> exit 65 ==="
SP_NO="$("$CTL" --socket "$SOCKB" spawn 0 "$NOSLAB_ADDR")"
echo "$SP_NO"
NO_SID="$(echo "$SP_NO" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCKB" ps | grep -q "sip=${NO_SID} .*state=IxOS.SipState.exited 65"; then
        break
    fi
    sleep 0.05
done
PSD="$("$CTL" --socket "$SOCKB" ps)"
MEMD="$("$CTL" --socket "$SOCKB" memstat)"
echo "$PSD" | grep "sip=${NO_SID} "
echo "$MEMD"
echo "$PSD" | grep -q "sip=${NO_SID} .*state=IxOS.SipState.exited 65"
echo "$MEMD" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "OK Test D: Exact same burstActor without --ixos-slab hit 64 KiB cap (exited 65)!"
stop_daemon "$SOCKB"

echo ""
echo "=== 100% ZERO-C MULTI-SLAB GROWTH, COMPACTION & CROSS-SIP REUSE DEMO PASSED ==="
