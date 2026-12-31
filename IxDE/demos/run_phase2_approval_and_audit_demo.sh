#!/usr/bin/env bash
set -euo pipefail

# IxDE 0.7 Phase 2 — Live Owner-Approved Teammate<->Agent Interaction & Strict-CSP
# WYSIWYS Ixsy Spec Audit Web/CLI End-to-End Demo (ZERO JSON / ZERO JS!)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXDE_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"

SERVER_BIN="$IXDE_DIR/.lake/build/bin/ixde-server"
CONSOLE_BIN="$IXDE_DIR/.lake/build/bin/ixde-console"

for b in "$SERVER_BIN" "$CONSOLE_BIN"; do
    if [[ ! -x "$b" ]]; then
        echo "FAIL: missing required executable: $b" >&2
        exit 1
    fi
done

WORK="$(mktemp -d /tmp/ixde-phase2-demo.XXXXXX)"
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

echo ""
echo "=================================================================="
echo "  2. Owner-Approved Teammate<->Agent Interaction Queue"
echo "=================================================================="
run_owner front.create arith alice "Formal spec <script>alert(1)</script> audit" >/dev/null
run_owner front.create utils bob "Shared utilities" >/dev/null
a1_out="$(run_owner front.agent.register arith agent1 alice "prove base_eq_42")"
a3_out="$(run_owner front.agent.register utils agent3 bob "assist team")"
TOK_ALICE1="$(extract_field "$a1_out" token)"
TOK_BOB="$(extract_field "$a3_out" token)"

# Teammate Bob sends suggestion -> queues PENDING, agent1 inbox stays empty!
ask1="$(run_tok "$TOK_BOB" front.ask arith agent1 suggestion "use rfl after unfolding baseVal")"
assert_contains "teammate suggestion enters pending" "$ask1" "status: pending"
ib0="$(run_tok "$TOK_ALICE1" inbox.read)"
assert_contains "agent1 inbox has 0 messages prior to approval" "$ib0" "0 message(s)"

# Negative controls: teammate Bob & child agent1 cannot self-approve or change policy!
if run_tok "$TOK_BOB" front.approve 1 >/dev/null 2>&1; then
    echo "FAIL: teammate Bob must be refused self-approval!" >&2; exit 1
fi
echo "  PASS [negative control: teammate Bob refused front.approve]"

if run_tok "$TOK_ALICE1" front.approve 1 >/dev/null 2>&1; then
    echo "FAIL: child agent1 must be refused self-approval!" >&2; exit 1
fi
echo "  PASS [negative control: child agent1 refused front.approve]"

if run_tok "$TOK_BOB" front.policy arith auto-questions >/dev/null 2>&1; then
    echo "FAIL: teammate Bob must be refused front.policy!" >&2; exit 1
fi
echo "  PASS [negative control: teammate Bob refused front.policy]"

# Owner approves #1 -> delivered to agent1 inbox!
app1="$(run_owner front.approve 1 --note "approved for arith")"
assert_contains "owner approves #1" "$app1" "status: approved"
ib1="$(run_tok "$TOK_ALICE1" inbox.read)"
assert_contains "agent1 receives approved suggestion in inbox" "$ib1" "use rfl after unfolding baseVal"

# Teammate Bob sends request #2 -> owner rejects #2 -> never reaches agent1!
run_tok "$TOK_BOB" front.ask arith agent1 request "drop all proofs" >/dev/null
rej2="$(run_owner front.reject 2 --note "no")"
assert_contains "owner rejects #2" "$rej2" "status: rejected"
ib2="$(run_tok "$TOK_ALICE1" inbox.read)"
assert_not_contains "rejected request #2 never enters agent1 inbox" "$ib2" "drop all proofs"

# Policy: auto-questions auto-delivers read-only question, keeps steering request pending!
run_owner front.policy arith auto-questions >/dev/null
q_auto="$(run_tok "$TOK_BOB" front.ask arith agent1 question "which theorem is next?")"
assert_contains "auto-questions auto-approves read-only question" "$q_auto" "status: approved"
req_pend="$(run_tok "$TOK_BOB" front.ask arith agent1 request "refactor module layout")"
assert_contains "auto-questions gates steering request as pending" "$req_pend" "status: pending"

echo ""
echo "=================================================================="
echo "  3. WYSIWYS Ixsy + Elaborated IxON v6 Spec Audit (CLI)"
echo "=================================================================="
cat > "$WORK/baseVal.sexpr" <<'EOF'
(def baseVal () : Nat 42)
EOF
cat > "$WORK/base_eq_42.sexpr" <<'EOF'
(theorem base_eq_42 () : (Eq baseVal 42) (form Core.by (seq (form Tactic.rfl))))
EOF
cat > "$WORK/bogus_thm.sexpr" <<'EOF'
(theorem bogus_thm () : (Eq baseVal 99) (form Core.by (seq (form Tactic.sorry))))
EOF

run_tok "$TOK_ALICE1" store.put arith--agent1 "@$WORK/baseVal.sexpr" --desc "define baseVal" >/dev/null
run_tok "$TOK_ALICE1" store.put arith--agent1 "@$WORK/base_eq_42.sexpr" --desc "prove base_eq_42" >/dev/null
run_tok "$TOK_ALICE1" store.put arith--agent1 "@$WORK/bogus_thm.sexpr" --desc "wip sorry" >/dev/null
run_owner front.merge arith agent1 >/dev/null

aud_clean="$(run_tok "$TOK_BOB" spec.audit arith base_eq_42)"
assert_contains "CLI spec.audit(base_eq_42) STANDARD_AXIOMS_ONLY" "$aud_clean" "STANDARD_AXIOMS_ONLY"
assert_contains "CLI spec.audit(base_eq_42) elaborated type baseVal = 42" "$aud_clean" "elaborated_type: baseVal = 42"
assert_contains "CLI spec.audit(base_eq_42) dep baseVal" "$aud_clean" "dep:baseVal"

aud_sorry="$(run_tok "$TOK_BOB" spec.audit arith bogus_thm)"
assert_contains "CLI spec.audit(bogus_thm) catches direct sorry" "$aud_sorry" "sorry_status: direct"
assert_contains "CLI spec.audit(bogus_thm) flags standard_axioms_only: false" "$aud_sorry" "standard_axioms_only: false"

echo ""
echo "=================================================================="
echo "  4. Live 127.0.0.1 Strict-CSP Read-Only Web Console Verification"
echo "=================================================================="
dash_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/")"
assert_contains "GET / returns HTTP 200 OK" "$dash_raw" "HTTP/1.1 200 OK"
assert_contains "GET / emits strict CSP header" "$dash_raw" "Content-Security-Policy: default-src 'none'; style-src 'self'"
assert_contains "GET / emits X-Frame-Options: DENY" "$dash_raw" "X-Frame-Options: DENY"
assert_contains "GET / renders Front arith & pending approval #4" "$dash_raw" "/front/arith"
assert_contains "GET / escapes untrusted <script> payload" "$dash_raw" "&lt;script&gt;alert(1)&lt;/script&gt;"
assert_not_contains "GET / contains ZERO raw <script> tags" "$dash_raw" "<script>"

css_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/static/ixde.css")"
assert_contains "GET /static/ixde.css returns 200 text/css" "$css_raw" "Content-Type: text/css; charset=utf-8"

front_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/front/arith")"
assert_contains "GET /front/arith returns 200 OK" "$front_raw" "HTTP/1.1 200 OK"
assert_contains "GET /front/arith links /spec/arith/base_eq_42" "$front_raw" "/spec/arith/base_eq_42"
assert_contains "GET /front/arith shows approval log entry" "$front_raw" "refactor module layout"

spec_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/spec/arith/base_eq_42")"
assert_contains "GET /spec/arith/base_eq_42 returns 200 OK" "$spec_raw" "HTTP/1.1 200 OK"
assert_contains "GET /spec/arith/base_eq_42 shows STANDARD AXIOMS ONLY" "$spec_raw" "STANDARD AXIOMS ONLY (VERIFIED)"
assert_contains "GET /spec/arith/base_eq_42 links dependency /spec/arith/baseVal" "$spec_raw" "/spec/arith/baseVal"
assert_contains "GET /spec/arith/base_eq_42 includes Rule R1 Ixsy renderContext" "$spec_raw" "ixsy renderContext"

sorry_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/spec/arith/bogus_thm")"
assert_contains "GET /spec/arith/bogus_thm flags NON-STANDARD / SORRY (direct)" "$sorry_raw" "NON-STANDARD / SORRY (direct)"

post_raw="$(curl -sS -i -X POST "http://127.0.0.1:${WEB_PORT}/front/arith")"
assert_contains "Negative control: POST /front/arith refused 405 Method Not Allowed" "$post_raw" "HTTP/1.1 405 Method Not Allowed"
assert_contains "405 response preserves strict CSP header" "$post_raw" "Content-Security-Policy: default-src 'none'; style-src 'self'"

echo ""
echo "=================================================================="
echo "  ALL IXDE 0.7 PHASE 2 APPROVAL + SPEC AUDIT + WEB CHECKS PASSED!"
echo "=================================================================="
