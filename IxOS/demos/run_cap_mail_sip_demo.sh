#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix Capability Mail SIP & Demo Client Live E2E Demo
#
# Usage:
#   bash IxOS/demos/run_cap_mail_sip_demo.sh                   # defaults to static zero-libc ixosd-native
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd bash IxOS/demos/run_cap_mail_sip_demo.sh
#
# Compiles TWO 100% pure-Ix SIPs (`IxMailApps.lean` importing `IxOS.Mail` & `IxOS.MailClient` ->
# `ix compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`, ZERO C!)
# and proves live end-to-end on the 4-core Monitor:
#   0. Client permanently sheds ALL of its own ambient capabilities (`dropCaps 31` -> `caps = 0`).
#   1. Owner (0) sets `LendingPolicy.autoWhenIdle 60` -> `MailResp.accepted`.
#   2. Borrower (10) requests `ResSpec.resGpu 0` for `ttl = 30` -> `MailResp.accepted` (`leaseId = 1`).
#   3. Adversarial borrower (20) requests `ResSpec.resGpu 0` while lease 1 is active ->
#      `MailResp.rejected errMailBusy _` (double-lease refused).
#   4. Adversarial non-borrower (20) attempts `returnLease 20 0 1 (ResSpec.resGpu 0)` ->
#      `MailResp.rejected errMailPerm _` (wrong borrower refused).
#   5. Rightful borrower (10) returns `leaseId = 1` -> `MailResp.accepted`.
#   6. Owner (0) sets `setBusy 0 1` and borrower (10) requests `ResSpec.resBench 0` (`ttl = 20`) ->
#      `MailResp.escalatedToOwner` (busy holder escalates to human owner in IxDE).
#   7. Owner (0) sets `LendingPolicy.closed 0` and borrower (10) requests `ResSpec.resGpu 0` ->
#      `MailResp.rejected errMailAcces _` (closed policy fails closed).
#   8. Clean shutdown (`MailReq.quit 0` -> `MailResp.bye 0`), `actor-log tag=950 v0=1 v1=7`,
#      zero `tag=959` failures, and zero leaked slabs (`free=64`).

export PATH="${HOME}/.local/share/lean-4.37.1-linux/bin:${HOME}/.local/bin:$PATH"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="${IXCC_BIN:-$REPO_ROOT/IxCC/.lake/build/bin/ixcc}"
PACK="${IXOS_COMPILE_BIN:-$BIN/ixos-compile}"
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

TMP="$(mktemp -d /tmp/ixos-cap-mail.XXXXXX)"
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

# Well-known entrypoint addresses for the pure-Ix Capability Mail SIPs
SERVER_ADDR="4444444444444444444444444444444444444444444444444444444444440020"
CLIENT_ADDR="4444444444444444444444444444444444444444444444444444444444440021"

extract_root_hex() {
    tr -d '\n\r ' < "$1" | sed -n 's/.*"root":"\([0-9a-f]\{64\}\)[0-9a-f]*".*/\1/p' | head -n 1
}

BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
IXOS_LP="$(cd "$ROOT" && lake env printenv LEAN_PATH)"
MERGED_LP="${IXOS_LP}:${BASE_LP}"

echo "=== 1. Compute α-invariant 256-bit Ixon v5 hashes for MailReq & MailResp ==="
LEAN_PATH="$MERGED_LP" "$IX" compile --no-build --consts IxOS.Mail.MailReq --no-equations \
    --out "$TMP/ty_mreq.ixe" --report "$TMP/ty_mreq.json" "$ROOT/demos/IxMailApps.lean" >/dev/null
LEAN_PATH="$MERGED_LP" "$IX" compile --no-build --consts IxOS.Mail.MailResp --no-equations \
    --out "$TMP/ty_mresp.ixe" --report "$TMP/ty_mresp.json" "$ROOT/demos/IxMailApps.lean" >/dev/null

MAIL_REQ_T="$(extract_root_hex "$TMP/ty_mreq.json")"
MAIL_RESP_T="$(extract_root_hex "$TMP/ty_mresp.json")"
echo "  MailReq  = $MAIL_REQ_T"
echo "  MailResp = $MAIL_RESP_T"
if [[ "${#MAIL_REQ_T}" -ne 64 || "${#MAIL_RESP_T}" -ne 64 ]]; then
    echo "FAIL: expected 64-hex-char Ixon type hashes (got req=${#MAIL_REQ_T}, resp=${#MAIL_RESP_T})" >&2
    exit 1
fi
if [[ "$MAIL_REQ_T" == "$MAIL_RESP_T" ]]; then
    echo "FAIL: MailReq and MailResp hashes must be distinct!" >&2
    exit 1
fi

echo ""
echo "=== 2. Compile 100% Pure-Ix Mail Server & Demo Client -> ixcc --ixos --replay-only ==="
LEAN_PATH="$MERGED_LP" "$IX" compile --no-build \
    --consts IxMailMod.ixMailServerStep,IxMailMod.ixMailClientStep \
    --equations --out "$TMP/ix_cap_mail.ixe" "$ROOT/demos/IxMailApps.lean" >/dev/null

"$IXCC" compile --ixos --replay-only "$TMP/ix_cap_mail.ixe" \
    --root IxMailMod.ixMailServerStep \
    --root IxMailMod.ixMailClientStep \
    -o "$TMP/ix_cap_mail.o" --stats

echo ""
echo "=== 3. Pack multi-entry ix_cap_mail.ixsip (ZERO C!) ==="
"$PACK" pack "$TMP/ix_cap_mail.o" -o "$TMP/ix_cap_mail.ixsip" --init cx_init \
    --entry "cx_IxMailMod_ixMailServerStep.placed=$SERVER_ADDR:actor" \
    --entry "cx_IxMailMod_ixMailClientStep.placed=$CLIENT_ADDR:actor"
echo "Packed ix_cap_mail.ixsip ($(stat -c%s "$TMP/ix_cap_mail.ixsip") bytes)"

echo ""
echo "=== 4. Run 100% Pure-Ix Capability Mail E2E on 4-core $(basename "$DAEMON") ==="
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!

for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK" ]]; then
    echo "FAIL: daemon did not open control socket $SOCK" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_cap_mail.ixsip" >/dev/null
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$CLIENT_ADDR" "$SERVER_ADDR" "$MAIL_REQ_T" "$MAIL_RESP_T" 4

# Wait for both Client and Mail Server actors to run to completion
for _ in $(seq 1 100); do
    if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
        break
    fi
    sleep 0.1
done

echo ""
echo "=== 5. Final PS, MEMSTAT & Capability Mail Assertions ==="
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

if grep -Fq "actor-log tag=959" "$DAEMON_LOG"; then
    echo "FAIL: Capability Mail Client reported an assertion failure (tag=959)!" >&2
    grep -F "actor-log tag=959" "$DAEMON_LOG" >&2
    exit 1
fi

if ! grep -Fq "actor-log tag=950 v0=1 v1=7" "$DAEMON_LOG"; then
    echo "FAIL: missing expected pure-Ix Capability Mail output: actor-log tag=950 v0=1 v1=7" >&2
    exit 1
fi

echo "=== 100% PURE-IX CAPABILITY MAIL SIP LIVE E2E DEMO PASSED ==="
