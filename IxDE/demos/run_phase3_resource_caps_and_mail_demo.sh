#!/usr/bin/env bash
set -euo pipefail

# IxDE 0.7 Phase 3 — Unique Hardware Resource Capabilities (CoreSetCap, BenchCap,
# GpuExclusiveCap), Revocable (LeaseCap, RevokeCap), Zero-Race Capability Mail,
# Quiet-Mode Bench Attestation, Crash/TTL Reclamation & Strict-CSP /resources Console
# (ZERO JSON / ZERO JS!)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXDE_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXDE_DIR/.." && pwd)"

SERVER_BIN="$IXDE_DIR/.lake/build/bin/ixde-server"
CONSOLE_BIN="$IXDE_DIR/.lake/build/bin/ixde-console"
IXCC_DEV="$REPO_ROOT/IxOS/.lake/build/bin/ixcc-dev"
FE_BIN="$REPO_ROOT/IxOS/.lake/build/bin/lean-frontend-native"

for b in "$SERVER_BIN" "$CONSOLE_BIN" "$IXCC_DEV" "$FE_BIN"; do
    if [[ ! -x "$b" ]]; then
        echo "FAIL: missing required executable: $b" >&2
        exit 1
    fi
done

WORK="$(mktemp -d /tmp/ixde-phase3-demo.XXXXXX)"
REPO_TMP="$WORK/repo"
HOME_TMP="$WORK/home"
SOCK="$HOME_TMP/server.sock"
TOK_FILE="$HOME_TMP/admin-token"
PORT_FILE="$HOME_TMP/web.port"
SERVER_PID=""
WEB_PID=""

cleanup() {
    if [[ -n "$WEB_PID" ]] && kill -0 "$WEB_PID" 2>/dev/null; then
        kill "$WEB_PID" 2>/dev/null || true
        wait "$WEB_PID" 2>/dev/null || true
    fi
    if [[ -n "$SERVER_PID" ]] && kill -0 "$SERVER_PID" 2>/dev/null; then
        kill "$SERVER_PID" 2>/dev/null || true
        wait "$SERVER_PID" 2>/dev/null || true
    fi
    rm -rf "$WORK"
}
trap cleanup EXIT

mkdir -p "$REPO_TMP"
printf 'def stub : Nat := 0\n' > "$REPO_TMP/Stub.lean"

run_owner() {
    "$CONSOLE_BIN" run --format text --socket "$SOCK" --token-file "$TOK_FILE" "$@"
}

run_tok() {
    local tok="$1"
    shift
    "$CONSOLE_BIN" run --format text --socket "$SOCK" --token "$tok" "$@"
}

extract_field() {
    local text="$1"
    local key="$2"
    printf '%s\n' "$text" | sed -n "s/^[[:space:]]*${key}:[[:space:]]*//p" | head -n 1
}

assert_contains() {
    local label="$1"
    local hay="$2"
    local needle="$3"
    if ! printf '%s\n' "$hay" | grep -Fq "$needle"; then
        echo "FAIL [$label]: expected '$needle' in:" >&2
        printf '%s\n' "$hay" >&2
        exit 1
    fi
    echo "  PASS [$label]"
}

assert_not_contains() {
    local label="$1"
    local hay="$2"
    local needle="$3"
    if printf '%s\n' "$hay" | grep -Fq "$needle"; then
        echo "FAIL [$label]: forbidden '$needle' found in output!" >&2
        exit 1
    fi
    echo "  PASS [$label]"
}

echo "=================================================================="
echo "  1. Boot Live ixde-server + Strict-CSP 127.0.0.1 Web Console"
echo "=================================================================="
"$SERVER_BIN" serve \
    --repo "$REPO_TMP" \
    --home "$HOME_TMP" \
    --socket "$SOCK" \
    --token-file "$TOK_FILE" \
    --ixcc-dev "$IXCC_DEV" \
    --frontend "$FE_BIN" \
    >"$WORK/server.log" 2>&1 &
SERVER_PID=$!

for _ in $(seq 1 60); do
    [[ -S "$SOCK" && -s "$TOK_FILE" ]] && break
    sleep 0.05
done
if [[ ! -S "$SOCK" || ! -s "$TOK_FILE" ]]; then
    echo "FAIL: ixde-server did not become ready" >&2
    cat "$WORK/server.log" >&2
    exit 1
fi

"$CONSOLE_BIN" serve-web \
    --socket "$SOCK" \
    --token-file "$TOK_FILE" \
    --port 0 \
    --port-file "$PORT_FILE" \
    >"$WORK/web.log" 2>&1 &
WEB_PID=$!

for _ in $(seq 1 60); do
    [[ -s "$PORT_FILE" ]] && break
    sleep 0.05
done
WEB_PORT="$(tr -d '[:space:]' < "$PORT_FILE")"
if [[ -z "$WEB_PORT" ]]; then
    echo "FAIL: web console did not bind loopback port" >&2
    cat "$WORK/web.log" >&2
    exit 1
fi
echo "  PASS [ixde-server & loopback web console listening on http://127.0.0.1:${WEB_PORT}/]"

# Register two disjoint agents across two Fronts:
run_owner front.create bench alice "Quiet benchmark front" >/dev/null
run_owner front.create prover bob "GPU STARK prover front" >/dev/null
a1_out="$(run_owner front.agent.register bench agent1 alice "run quiet ixcc-dev benchmarks")"
a2_out="$(run_owner front.agent.register prover agent2 bob "run exclusive gpu0 proofs")"
TOK_A1="$(extract_field "$a1_out" token)"
TOK_A2="$(extract_field "$a2_out" token)"

echo ""
echo "=================================================================="
echo "  2. CoreSetCap Separation Algebra & Housekeeping Reservation"
echo "=================================================================="
init_out="$(run_owner cap.init 8 2 1)"
assert_contains "cap.init reserves 2 housekeeping cores (0x3) & compute 0xfc" "$init_out" "housekeeping_mask: 0x3"
assert_contains "cap.init exposes compute_mask 0xfc" "$init_out" "compute_mask: 0xfc"

# Negative control: non-owner refused cap.init
if run_tok "$TOK_A1" cap.init 8 1 1 >/dev/null 2>&1; then
    echo "FAIL: delegated agent1 must be refused cap.init!" >&2; exit 1
fi
echo "  PASS [negative control: delegated agent1 refused cap.init]"

# Negative control: splitting off housekeeping core 0 (0x01) or core 1 (0x02) must fail closed!
if run_owner cap.core.split 1 0x01 >/dev/null 2>&1; then
    echo "FAIL: splitting housekeeping core 0 must fail closed!" >&2; exit 1
fi
echo "  PASS [negative control: housekeeping core 0 refused in cap.core.split]"

# Positive split: 0xfc -> 0x0c (cores 2-3, tok 2) + 0xf0 (cores 4-7, tok 3)
split_out="$(run_owner cap.core.split 1 0x0c)"
assert_contains "split 0xfc -> tok_a=2 (0xc)" "$split_out" "mask_a: 0xc"
assert_contains "split 0xfc -> tok_b=3 (0xf0)" "$split_out" "mask_b: 0xf0"

# Positive merge & re-split to verify separation algebra roundtrip
merge_out="$(run_owner cap.core.merge 2 3)"
assert_contains "merge 0xc + 0xf0 restores 0xfc (tok 4)" "$merge_out" "mask: 0xfc"
split2_out="$(run_owner cap.core.split 4 0x0c)"
TOK_SLICE_A="$(extract_field "$split2_out" tok_a)"
assert_contains "re-split 0xfc creates slice 0xc" "$split2_out" "mask_a: 0xc"

echo ""
echo "=================================================================="
echo "  3. Zero-Race Capability Mail GPU Lending & Mandatory VRAM Scrub"
echo "=================================================================="
# Agent 2 requests exclusive gpu:0 via Capability Mail (including XSS payload to test HTML escaping later!)
req_mail="$(run_tok "$TOK_A2" mail.request owner gpu:0 40 "ep1 <script>alert(3)</script> prove")"
assert_contains "agent2 sends requestLease mail for gpu:0" "$req_mail" "mail_id:"

# Owner atomically offers gpu:0 via Capability Mail (inMail lock + VRAM scrub 0 -> 1!)
offer_out="$(run_owner mail.offer bob/agent2 gpu:0 40)"
MAIL_OFFER_ID="$(extract_field "$offer_out" mail_id)"
LEASE_GPU_ID="$(extract_field "$offer_out" lease_id)"
assert_contains "mail.offer locks gpu:0 in-transit & scrubs VRAM epoch 0->1" "$offer_out" "vram_epoch: 1"
assert_contains "mail.offer records scrub_count: 1" "$offer_out" "scrub_count: 1"

# Negative controls while lease is .inMail:
if run_owner mail.offer alice/agent1 gpu:0 20 >/dev/null 2>&1; then
    echo "FAIL: double-lending gpu:0 while inMail must fail closed!" >&2; exit 1
fi
echo "  PASS [negative control: double-lend refused while gpu:0 lease is in-transit]"

if run_tok "$TOK_A1" mail.claim "$MAIL_OFFER_ID" >/dev/null 2>&1; then
    echo "FAIL: alice/agent1 must NOT steal bob/agent2's mail offer!" >&2; exit 1
fi
echo "  PASS [negative control: wrong recipient alice/agent1 refused mail.claim]"

if run_tok "$TOK_A1" mail.read --addr bob/agent2 >/dev/null 2>&1; then
    echo "FAIL: alice/agent1 must NOT read bob/agent2's mailbox!" >&2; exit 1
fi
echo "  PASS [negative control: non-owner mailbox confinement blocks cross-read]"

# Rightful recipient bob/agent2 claims the GPU lease & verifies exclusive access:
claim_out="$(run_tok "$TOK_A2" mail.claim "$MAIL_OFFER_ID")"
assert_contains "bob/agent2 claims gpu:0 lease via mail.claim" "$claim_out" "status: active"

gpu_ok="$(run_tok "$TOK_A2" cap.gpu.check 0)"
assert_contains "bob/agent2 passes cap.gpu.check 0 at vram_epoch: 1" "$gpu_ok" "vram_epoch: 1"

if run_tok "$TOK_A1" cap.gpu.check 0 >/dev/null 2>&1; then
    echo "FAIL: non-holder alice/agent1 must fail cap.gpu.check 0!" >&2; exit 1
fi
echo "  PASS [negative control: non-holder alice/agent1 refused cap.gpu.check 0]"

if run_tok "$TOK_A1" cap.lease.return "$LEASE_GPU_ID" >/dev/null 2>&1; then
    echo "FAIL: non-borrower alice/agent1 must fail cap.lease.return!" >&2; exit 1
fi
echo "  PASS [negative control: non-borrower refused cap.lease.return]"

# bob/agent2 returns gpu:0 -> mandatory VRAM scrub 1 -> 2 + return receipt mail!
ret_out="$(run_tok "$TOK_A2" cap.lease.return "$LEASE_GPU_ID")"
assert_contains "bob/agent2 returns gpu:0 lease" "$ret_out" "status: returned"
assert_contains "gpu:0 VRAM scrubbed on return (vram_epoch: 2)" "$ret_out" "vram_epoch: 2"

echo ""
echo "=================================================================="
echo "  4. Crash Reclamation, Unread-Mail TTL Expiry & RevokeCap"
echo "=================================================================="
# Offer gpu:0 again to bob/agent2, claim it, then simulate crash via cap.crash!
offer2="$(run_owner mail.offer bob/agent2 gpu:0 100)"
MAIL_OFFER2="$(extract_field "$offer2" mail_id)"
assert_contains "second gpu:0 offer scrubs VRAM epoch 2->3" "$offer2" "vram_epoch: 3"
run_tok "$TOK_A2" mail.claim "$MAIL_OFFER2" >/dev/null

crash_out="$(run_owner cap.crash bob/agent2)"
assert_contains "cap.crash auto-reclaims 1 active lease from bob/agent2" "$crash_out" "reclaimed_count: 1"
assert_contains "cap.crash scrubs VRAM epoch 3->4" "$crash_out" "vram_epoch=4"

# Unread mailbox lease TTL auto-reclamation:
offer_ttl="$(run_owner mail.offer bob/agent2 gpu:0 10)"
MAIL_TTL="$(extract_field "$offer_ttl" mail_id)"
assert_contains "unread offer scrubs VRAM epoch 4->5" "$offer_ttl" "vram_epoch: 5"

tick_out="$(run_owner cap.tick 10)"
assert_contains "cap.tick 10 auto-expires unread inMail lease" "$tick_out" "expired_count: 1"
if run_tok "$TOK_A2" mail.claim "$MAIL_TTL" >/dev/null 2>&1; then
    echo "FAIL: late mail.claim after TTL expiration must fail closed!" >&2; exit 1
fi
echo "  PASS [negative control: late mail.claim after TTL expiry fails closed]"

# RevokeCap test: lend compute core slice to bob/agent2, refuse unauthorized revoke, owner revokes!
core_mint="$(run_owner cap.lease.mint bob/agent2 "core:${TOK_SLICE_A}" 50)"
LEASE_CORE_ID="$(extract_field "$core_mint" lease_id)"
assert_contains "direct cap.lease.mint lends compute core slice" "$core_mint" "status: active"

if run_tok "$TOK_A1" cap.lease.revoke "$LEASE_CORE_ID" hijack >/dev/null 2>&1; then
    echo "FAIL: unauthorized agent1 must be refused cap.lease.revoke!" >&2; exit 1
fi
echo "  PASS [negative control: unauthorized agent1 refused cap.lease.revoke]"

rev_out="$(run_owner cap.lease.revoke "$LEASE_CORE_ID" "rebalancing cores")"
assert_contains "owner RevokeCap preempts core lease" "$rev_out" "status: revoked"

echo ""
echo "=================================================================="
echo "  5. BenchCap Quiet Mode + Verified dev.test Attestation"
echo "=================================================================="
# Populate a tiny function in bench--agent1 workspace
cat > "$WORK/benchFn.sexpr" <<'EOF'
(def benchFn ((x : Nat)) : Nat (form Core.binOp (tag +) x 100))
EOF
run_tok "$TOK_A1" store.put bench--agent1 "@$WORK/benchFn.sexpr" --desc "add benchFn" >/dev/null

# Before holding BenchCap: dev.test reports bench_quiet_attestation: none
test_noisy="$(run_tok "$TOK_A1" dev.test workspace bench--agent1 benchFn --mode exe --frontend native --expect 123 -- 23)"
assert_contains "dev.test without BenchCap passes (123)" "$test_noisy" "matched: true"
assert_contains "dev.test without BenchCap marks bench_quiet_attestation: none" "$test_noisy" "bench_quiet_attestation: none"

# Mint BenchCap to alice/agent1, activate quiet mode on compute cores 0x0c (never housekeeping 0x3!)
bench_lease="$(run_owner cap.lease.mint alice/agent1 bench 50)"
assert_contains "owner lends BenchCap to alice/agent1" "$bench_lease" "status: active"

if run_tok "$TOK_A1" cap.bench.activate 0x01 >/dev/null 2>&1; then
    echo "FAIL: activating BenchCap on housekeeping core 0x01 must fail closed!" >&2; exit 1
fi
echo "  PASS [negative control: BenchCap refuses housekeeping core 0x01]"

bench_on="$(run_tok "$TOK_A1" cap.bench.activate 0x0c)"
assert_contains "alice/agent1 activates BenchCap quiet mode" "$bench_on" "bench_epoch: 1"
assert_contains "BenchCap preserves housekeeping_mask: 0x3" "$bench_on" "housekeeping_mask: 0x3"

# Now dev.test emits verified bench_quiet_attestation!
test_quiet="$(run_tok "$TOK_A1" dev.test workspace bench--agent1 benchFn --mode exe --frontend native --expect 123 -- 23)"
assert_contains "dev.test under BenchCap passes (123)" "$test_quiet" "matched: true"
assert_contains "dev.test emits bench_quiet_attestation: verified" "$test_quiet" "bench_quiet_attestation: verified"
assert_contains "dev.test attests competing_compute_throttled: true" "$test_quiet" "competing_compute_throttled: true"
assert_contains "dev.test attests bench_housekeeping_mask: 0x3" "$test_quiet" "bench_housekeeping_mask: 0x3"

echo ""
echo "=================================================================="
echo "  6. Live 127.0.0.1 Strict-CSP /resources Web Console Verification"
echo "=================================================================="
dash_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/")"
assert_contains "GET / links /resources in top nav" "$dash_raw" 'href="/resources"'

res_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/resources")"
assert_contains "GET /resources returns HTTP 200 OK" "$res_raw" "HTTP/1.1 200 OK"
assert_contains "GET /resources emits strict CSP header" "$res_raw" "Content-Security-Policy: default-src 'none'; style-src 'self'"
assert_contains "GET /resources emits X-Frame-Options: DENY" "$res_raw" "X-Frame-Options: DENY"
assert_contains "GET /resources shows active BenchCap holder alice/agent1" "$res_raw" "alice/agent1"
assert_contains "GET /resources shows housekeeping mask 0x3" "$res_raw" "0x3"
assert_contains "GET /resources escapes untrusted <script> in Capability Mail" "$res_raw" "&lt;script&gt;alert(3)&lt;/script&gt;"
assert_not_contains "GET /resources contains ZERO raw <script> tags" "$res_raw" "<script>"

post_res="$(curl -sS -i -X POST "http://127.0.0.1:${WEB_PORT}/resources")"
assert_contains "Negative control: POST /resources refused 405 Method Not Allowed" "$post_res" "HTTP/1.1 405 Method Not Allowed"
assert_contains "405 /resources preserves strict CSP header" "$post_res" "Content-Security-Policy: default-src 'none'; style-src 'self'"

echo ""
echo "=================================================================="
echo "  ALL IXDE 0.7 PHASE 3 RESOURCE CAPS + CAPABILITY MAIL PASSED!"
echo "=================================================================="
