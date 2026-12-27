#!/usr/bin/env bash
set -euo pipefail

# Zero-Ambient-Authority Capabilities + 100% Pure-Ix Steward SIP Live E2E Demo
#
# Usage:
#   bash IxOS/demos/run_cap_steward_demo.sh                   # defaults to static zero-libc ixosd-native
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd bash IxOS/demos/run_cap_steward_demo.sh
#
# Compiles THREE 100% pure-Ix SIPs (`IxStewardApps.lean` importing `IxOS.Steward` ->
# `ix compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`, ZERO C!)
# and proves on the live 4-core Monitor:
#   1. Client permanently drops ALL of its own capabilities (`dropCaps 31` -> `caps = 0`) and
#      is immediately blocked (`-EPERM`) from calling `queryMonitorStats` directly.
#   2. Client delegates read-only Monitor telemetry to the pure-Ix Steward SIP via pinned
#      α-invariant Ixon v5 typed IPC (`StewardReq` / `StewardResp`).
#   3. Steward rejects capability-amplifying spawn requests (`requestedMask = 31` -> `13`).
#   4. Steward spawns adversarial `ixRogueCap` completely confined (`capMask = 0`); `ixRogueCap`
#      tries all 5 unauthorized control-plane operations (stats, lookup, spawn, `killSip 0`,
#      amplified spawn) — ALL 5 are blocked by the verified Monitor (`actor-log tag=901 v0=5 v1=0`).
#   5. Steward permanently sheds `MonitorViewCap | SpawnCap` (`remainingMask = 11`), after
#      which `memstat` and `runScoped` fail closed (`status = 1`) while `checkApp` (`LookupCap`)
#      continues to succeed (`status = 0`), proving selective irreversible revocation.
#   6. Clean shutdown (`actor-log tag=900 v0=1 v1=5`) and zero leaked slabs (`free=64`).

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$BIN/ixos-compile"
DAEMON="${IXOSD_BIN:-$BIN/ixosd-native}"
CTL="$BIN/ixosctl"

if [[ ! -x "$IX" || ! -x "$IXCC" ]]; then
    echo "error: build ix and ixcc first (lake build ix && lake -d IxCC build ixcc)" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" ]]; then
    echo "error: build ixos-compile and ixosctl first (lake -d IxOS build ixos-compile ixosctl)" >&2
    exit 1
fi
if [[ ! -x "$DAEMON" ]]; then
    echo "error: missing daemon binary $DAEMON (build via IxOS/scripts/build_native_ixosd.sh or set IXOSD_BIN)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-cap-steward.XXXXXX)"
SOCK="$TMP/ixosd.sock"
DAEMON_LOG="$TMP/daemon.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Abi`)
STEWARD_REQ_T="104719ff0e45ae8f97318de4570316d6871068c1489c98b14e0239471778008e"
STEWARD_RESP_T="142d9957dbcedc7078b2ef84ed962c3267f23ad97e6f03fff271f7c25ff1fb6d"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

# Well-known entrypoint addresses (matching `IxOS.Abi`)
STEWARD_ADDR="4444444444444444444444444444444444444444444444444444444444440010"
CLIENT_ADDR="4444444444444444444444444444444444444444444444444444444444440011"
ROGUE_ADDR="4444444444444444444444444444444444444444444444444444444444440012"

extract_root_hex() {
    tr -d '\n\r ' < "$1" | sed -n 's/.*"root":"\([0-9a-f]\{64\}\)[0-9a-f]*".*/\1/p' | head -n 1
}

echo "=== 1. Verify α-invariant 256-bit Ixon v5 hashes for StewardReq & StewardResp ==="
lake -d "$ROOT" env "$IX" compile --no-build --consts IxOS.Abi.StewardReq --no-equations \
    --out "$TMP/ty_sreq.ixe" --report "$TMP/ty_sreq.json" "$ROOT/demos/IxStewardApps.lean" >/dev/null
lake -d "$ROOT" env "$IX" compile --no-build --consts IxOS.Abi.StewardResp --no-equations \
    --out "$TMP/ty_sresp.ixe" --report "$TMP/ty_sresp.json" "$ROOT/demos/IxStewardApps.lean" >/dev/null

GOT_REQ_T="$(extract_root_hex "$TMP/ty_sreq.json")"
GOT_RESP_T="$(extract_root_hex "$TMP/ty_sresp.json")"
echo "  StewardReq  = $GOT_REQ_T"
echo "  StewardResp = $GOT_RESP_T"
if [[ "$GOT_REQ_T" != "$STEWARD_REQ_T" ]]; then
    echo "FAIL: StewardReq hash mismatch! expected=$STEWARD_REQ_T got=$GOT_REQ_T" >&2
    exit 1
fi
if [[ "$GOT_RESP_T" != "$STEWARD_RESP_T" ]]; then
    echo "FAIL: StewardResp hash mismatch! expected=$STEWARD_RESP_T got=$GOT_RESP_T" >&2
    exit 1
fi

echo ""
echo "=== 2. Compile 100% Pure-Ix Steward, Confined Client & Rogue-Cap -> ixcc --ixos --replay-only ==="
lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxStewardMod.ixStewardStep,IxStewardMod.ixStewardClientStep,IxStewardMod.ixRogueCapStep \
    --equations --out "$TMP/ix_steward.ixe" "$ROOT/demos/IxStewardApps.lean" >/dev/null

"$IXCC" compile --ixos --replay-only "$TMP/ix_steward.ixe" \
    --root IxStewardMod.ixStewardStep \
    --root IxStewardMod.ixStewardClientStep \
    --root IxStewardMod.ixRogueCapStep \
    -o "$TMP/ix_steward.o" --stats

echo ""
echo "=== 3. Pack multi-entry ix_steward.ixsip (ZERO C!) ==="
"$PACK" pack "$TMP/ix_steward.o" -o "$TMP/ix_steward.ixsip" --init cx_init \
    --entry "cx_IxStewardMod_ixStewardStep.placed=$STEWARD_ADDR:actor" \
    --entry "cx_IxStewardMod_ixStewardClientStep.placed=$CLIENT_ADDR:actor" \
    --entry "cx_IxStewardMod_ixRogueCapStep.placed=$ROGUE_ADDR:actor" \
      --param "word:$NAT_T" --param "chan-send:$NAT_T"
echo "Packed ix_steward.ixsip ($(stat -c%s "$TMP/ix_steward.ixsip") bytes)"

echo ""
echo "=== 4. Run Zero-Ambient-Authority Steward & Confinement E2E on 4-core $(basename "$DAEMON") ==="
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!

for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK" ]]; then
    echo "FAIL: daemon did not open control socket $SOCK" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_steward.ixsip" >/dev/null
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$CLIENT_ADDR" "$STEWARD_ADDR" "$STEWARD_REQ_T" "$STEWARD_RESP_T" 4

# Wait for both Client and Steward (and confined RogueCap) to run to completion
for _ in $(seq 1 100); do
    if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
        break
    fi
    sleep 0.1
done

echo ""
echo "=== 5. Final PS, MEMSTAT & Confinement Assertions ==="
"$CTL" --socket "$SOCK" ps
MEM="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM"
if [[ "$MEM" != *"OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected 0 leaked slabs! Got: $MEM" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

if grep -Fq "actor-log tag=909" "$DAEMON_LOG"; then
    echo "FAIL: Steward Client reported an assertion failure (tag=909)!" >&2
    grep -F "actor-log tag=909" "$DAEMON_LOG" >&2
    exit 1
fi

for expected in \
    "actor-log tag=901 v0=5 v1=0" \
    "actor-log tag=900 v0=1 v1=5"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected pure-Ix capability output: $expected" >&2
        exit 1
    fi
done

echo "=== ZERO-AMBIENT-AUTHORITY PURE-IX STEWARD & CONFINEMENT DEMO PASSED ==="
