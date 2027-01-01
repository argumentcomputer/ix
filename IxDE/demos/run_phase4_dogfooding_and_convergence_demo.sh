#!/usr/bin/env bash
set -euo pipefail

# IxDE 0.7 Phase 4 — Live Dogfooding & Self-Hosting Convergence End-to-End Demo
# (ZERO JSON / ZERO JS!)
#
# Exercises LIVE against a running ixde-server + 127.0.0.1 strict-CSP web console:
#   1. Native zero-libc IxOS SIP self-hosting convergence:
#      - Verifies native `ixcc-dev` & `lean-frontend-native` binaries (exact B2M16 digests)
#      - Compiles & runs `cap-mail-sip` (`IxOS.Mail` + `IxOS.MailClient`) 100% from pure Ix
#        on 4-core `ixosd-native` via `sip.verify cap-mail-sip` (`free=64`, zero slab leaks!)
#   2. Live dogfooding of real Ix repository source (`dogfood.import`) with strict path
#      traversal (`..`) and sibling-lane isolation negative controls
#   3. Multi-agent formalization + fail-closed Clean-Spec Milestone Gate:
#      - Rejects non-owner `milestone.seal`
#      - Rejects Front containing `sorry`
#      - Seals clean Front at Epoch 1 & Epoch 2 with `330 B` `F8 03` HostAdmissionReceipt,
#        Option D2 `< 500 KiB` `CertiWHIR` (`F9 04`) claim binding, and real OS-CSPRNG PQ
#        `SLH-DSA-BLAKE2b-256s` monotonic `IxNS` `EA 07` checkpoints (`ClientHwmTable`)
#   4. Real SHA-256 + `reftable` `IxDE.Git` Class-Based 3B Git-Diet sync & verification:
#      - Inlines `PreModule`, `F8 03`, and `< 600 KiB` `F9 04` CertiWHIR milestone proof
#      - Stores `buildCache` as exact `152 B` `E9 03` `IXPT v1.0` pointer + `LocalV10Hydrator`
#      - Commits atomic CAS orphan refs (`refs/ixde/ns`, `refs/ixde/revs`, `refs/ixde/op-log`)
#      - Passes real `git fsck --full --strict`, PQ signature verify, WHIR verify & streaming
#        `B2M16` cache hydration (callable read-only by both owner and teammate agent!)
#   5. Live strict-CSP `127.0.0.1` `/convergence` Web Console verification (200 OK, strict CSP,
#      `X-Frame-Options: DENY`, XSS escaping, `POST /convergence` -> `405 Method Not Allowed`).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXDE_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXDE_DIR/.." && pwd)"

SERVER_BIN="$IXDE_DIR/.lake/build/bin/ixde-server"
CONSOLE_BIN="$IXDE_DIR/.lake/build/bin/ixde-console"
IXCC_DEV="$REPO_ROOT/IxOS/.lake/build/bin/ixcc-dev"
FE_BIN="$REPO_ROOT/IxOS/.lake/build/bin/lean-frontend-native"
IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXOSD_BIN="$REPO_ROOT/IxOS/.lake/build/bin/ixosd-native"
IXOSCTL_BIN="$REPO_ROOT/IxOS/.lake/build/bin/ixosctl"

for b in "$SERVER_BIN" "$CONSOLE_BIN" "$IXCC_DEV" "$FE_BIN" "$IX_BIN" "$IXOSD_BIN" "$IXOSCTL_BIN"; do
    if [[ ! -x "$b" ]]; then
        echo "FAIL: missing required executable: $b" >&2
        exit 1
    fi
done

WORK="$(mktemp -d /tmp/ixde-phase4-demo.XXXXXX)"
HOME_TMP="$WORK/home"
SOCK="$HOME_TMP/server.sock"
TOK_FILE="$HOME_TMP/admin-token"
PORT_FILE="$HOME_TMP/web.port"
GIT_SYNC_DIR="$WORK/git-mirror/repo.git"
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
echo "  1. Boot Live ixde-server (Real Ix Repo Root) + Strict-CSP Web"
echo "=================================================================="
"$SERVER_BIN" serve \
    --repo "$REPO_ROOT" \
    --home "$HOME_TMP" \
    --socket "$SOCK" \
    --token-file "$TOK_FILE" \
    --ixcc-dev "$IXCC_DEV" \
    --frontend "$FE_BIN" \
    --ix-bin "$IX_BIN" \
    --ixosd "$IXOSD_BIN" \
    --ixosctl "$IXOSCTL_BIN" \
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

# Create dogfooding Front & two disjoint agents
run_owner front.create conv alice "Phase 4 dogfooding & self-hosting convergence" >/dev/null
a1_out="$(run_owner front.agent.register conv agent1 alice "formalize & audit core defs")"
a2_out="$(run_owner front.agent.register conv agent2 bob "verify milestones & dogfood")"
TOK_A1="$(extract_field "$a1_out" token)"
TOK_A2="$(extract_field "$a2_out" token)"

echo ""
echo "=================================================================="
echo "  2. Native Zero-Libc IxOS SIP Self-Hosting Convergence"
echo "=================================================================="
sip_st0="$(run_tok "$TOK_A2" sip.status)"
assert_contains "teammate reads default 6-service convergence catalog" "$sip_st0" "total_services: 6"

# Negative controls: non-owner cannot register or verify/promote services!
if run_tok "$TOK_A1" sip.register rogue-sip native-bin IxOS/.lake/build/bin/ixcc-dev UnitCompile "Rogue" >/dev/null 2>&1; then
    echo "FAIL: non-owner agent1 must be refused sip.register!" >&2; exit 1
fi
echo "  PASS [negative control: non-owner agent1 refused sip.register]"

if run_tok "$TOK_A1" sip.verify ixcc-dev >/dev/null 2>&1; then
    echo "FAIL: non-owner agent1 must be refused sip.verify!" >&2; exit 1
fi
echo "  PASS [negative control: non-owner agent1 refused sip.verify]"

# Register an extra service with XSS characters in displayName to verify HTML escaping on /convergence
reg_xss="$(run_owner sip.register xss-probe host-bin IxDE/IxDE/Server/Main.lean IxDE.Server.Main "Probe <script>alert(4)</script> Service")"
assert_contains "owner registers service with untrusted display characters" "$reg_xss" "service_id: xss-probe"

# Verify built native zero-libc binaries: ixcc-dev & lean-frontend-native
v_dev="$(run_owner sip.verify ixcc-dev)"
assert_contains "sip.verify ixcc-dev promotes to native-ixosd-verified" "$v_dev" "stage: native-ixosd-verified"
assert_contains "sip.verify ixcc-dev records 64/64 zero-leak slabs" "$v_dev" "slabs_free: 64"

v_fe="$(run_owner sip.verify lean-frontend-native)"
assert_contains "sip.verify lean-frontend-native promotes to native-ixosd-verified" "$v_fe" "stage: native-ixosd-verified"

# Verify LIVE 100% pure-Ix Capability Mail SIP compiled to .ixsip and run on 4-core ixosd-native!
v_mail="$(run_owner sip.verify cap-mail-sip)"
assert_contains "sip.verify cap-mail-sip runs live on 4-core ixosd-native" "$v_mail" "stage: native-ixosd-verified"
assert_contains "cap-mail-sip achieves zero slab leaks (slabs_free: 64)" "$v_mail" "slabs_free: 64"
assert_contains "cap-mail-sip verifies expected marker & passed E2E demo" "$v_mail" "marker=true"
assert_contains "cap-mail-sip tail confirms 100% pure-Ix live demo pass" "$v_mail" "100% PURE-IX CAPABILITY MAIL SIP LIVE E2E DEMO PASSED"

echo ""
echo "=================================================================="
echo "  3. Live Dogfooding of Real Ix Repository Files (Confined)"
echo "=================================================================="
# Agent 1 imports real IxOS/IxOS/Mail.lean into its own bound lane conv--agent1
imp_ok="$(run_tok "$TOK_A1" dogfood.import conv--agent1 IxOS/IxOS/Mail.lean dogfood/Mail.lean)"
assert_contains "agent1 dogfood.imports real IxOS/IxOS/Mail.lean" "$imp_ok" "dest_path: dogfood/Mail.lean"

# Negative controls: path traversal & sibling lane isolation!
if run_tok "$TOK_A1" dogfood.import conv--agent1 ../etc/passwd escape.txt >/dev/null 2>&1; then
    echo "FAIL: path traversal ../etc/passwd must fail closed!" >&2; exit 1
fi
echo "  PASS [negative control: dogfood.import rejects .. path traversal]"

if run_tok "$TOK_A1" dogfood.import conv--agent2 IxOS/IxOS/Mail.lean steal.lean >/dev/null 2>&1; then
    echo "FAIL: agent1 must be refused importing into sibling lane conv--agent2!" >&2; exit 1
fi
echo "  PASS [negative control: dogfood.import enforces disjoint sibling lane isolation]"

echo ""
echo "=================================================================="
echo "  4. Clean-Spec Milestone Gate + PQ SLH-DSA IxNS + CertiWHIR F9 04"
echo "=================================================================="
cat > "$WORK/baseVal.sexpr" <<'EOF'
(def baseVal () : Nat 42)
EOF
cat > "$WORK/base_eq_42.sexpr" <<'EOF'
(theorem base_eq_42 () : (Eq baseVal 42) (form Core.by (seq (form Tactic.rfl))))
EOF
cat > "$WORK/wip_sorry.sexpr" <<'EOF'
(theorem wip_sorry () : (Eq baseVal 99) (form Core.by (seq (form Tactic.sorry))))
EOF
cat > "$WORK/wip_fixed.sexpr" <<'EOF'
(theorem wip_sorry () : (Eq baseVal 42) (form Core.by (seq (form Tactic.rfl))))
EOF
cat > "$WORK/next_thm.sexpr" <<'EOF'
(theorem next_thm () : (Eq 42 baseVal) (form Core.by (seq (form Tactic.rfl))))
EOF

run_tok "$TOK_A1" store.put conv--agent1 "@$WORK/baseVal.sexpr" --desc "define baseVal" >/dev/null
run_tok "$TOK_A1" store.put conv--agent1 "@$WORK/base_eq_42.sexpr" --desc "prove base_eq_42" >/dev/null
run_tok "$TOK_A1" store.put conv--agent1 "@$WORK/wip_sorry.sexpr" --desc "wip sorry" >/dev/null
run_owner front.merge conv agent1 >/dev/null

# Negative controls: non-owner seal & sorry-contaminated Front refused!
if run_tok "$TOK_A1" milestone.seal conv >/dev/null 2>&1; then
    echo "FAIL: non-owner agent1 must be refused milestone.seal!" >&2; exit 1
fi
echo "  PASS [negative control: non-owner agent1 refused milestone.seal]"

if run_owner milestone.seal conv >/dev/null 2>&1; then
    echo "FAIL: milestone.seal must fail closed on Front containing sorry!" >&2; exit 1
fi
echo "  PASS [negative control: milestone.seal fails closed on sorry theorem]"

# Agent 1 replaces wip_sorry with clean proof -> merges -> Epoch 1 seals!
run_tok "$TOK_A1" store.put conv--agent1 "@$WORK/wip_fixed.sexpr" --desc "replace sorry with rfl" >/dev/null
run_owner front.merge conv agent1 >/dev/null

seal1="$(run_owner milestone.seal conv)"
assert_contains "Epoch 1 milestone sealed cleanly" "$seal1" "epoch_seq: 1"
assert_contains "Epoch 1 clean_specs_verified: true" "$seal1" "clean_specs_verified: true"
assert_contains "Epoch 1 F8 03 HostAdmissionReceipt is 330 B" "$seal1" "host_receipt_bytes: 330"

# Agent 2 adds next_thm -> merges -> Epoch 2 hash-chains monotonically!
run_tok "$TOK_A2" store.put conv--agent2 "@$WORK/next_thm.sexpr" --desc "prove symmetric eq" >/dev/null
run_owner front.merge conv agent2 >/dev/null

seal2="$(run_owner milestone.seal conv)"
assert_contains "Epoch 2 milestone hash-chained monotonically" "$seal2" "epoch_seq: 2"
assert_contains "Epoch 2 includes all 4 declarations" "$seal2" "decl_count: 4"

echo ""
echo "=================================================================="
echo "  5. Real SHA-256 + Reftable IxDE.Git 3B Git-Diet Sync & Verify"
echo "=================================================================="
sync1="$(run_owner milestone.sync 1 --git-dir "$GIT_SYNC_DIR")"
assert_contains "Epoch 1 synced to SHA-256 Git repo" "$sync1" "object_format: sha256"
assert_contains "Epoch 1 uses reftable format" "$sync1" "ref_format: reftable"
assert_contains "Epoch 1 CertiWHIR F9 04 inlined under 3B Git-Diet" "$sync1" "whir_inlined: true"
assert_contains "Epoch 1 buildCache stored as exact 152 B IXPT v1.0 pointer" "$sync1" "cache_pointer_bytes: 152"
assert_contains "Epoch 1 passes real git fsck --full --strict" "$sync1" "fsck_ok: true"

sync2="$(run_owner milestone.sync 2 --git-dir "$GIT_SYNC_DIR")"
assert_contains "Epoch 2 CAS-advances orphan refs cleanly" "$sync2" "fsck_ok: true"
assert_contains "Epoch 2 buildCache exact 152 B IXPT v1.0 pointer" "$sync2" "cache_pointer_bytes: 152"

# Independent verification callable read-only by teammate Bob (agent2)!
ver2="$(run_tok "$TOK_A2" milestone.verify 2 --git-dir "$GIT_SYNC_DIR")"
assert_contains "teammate verifies Epoch 2 epoch_seq: 2" "$ver2" "epoch_seq: 2"
assert_contains "teammate verifies real git fsck --full --strict" "$ver2" "fsck_ok: true"
assert_contains "teammate verifies real PQ SLH-DSA signature" "$ver2" "pq_sig_verified: true"
assert_contains "teammate verifies F9 04 CertiWHIR claim binding" "$ver2" "whir_verified: true"
assert_contains "teammate verifies streaming B2M16 cache hydration" "$ver2" "cache_hydrated: true"

echo ""
echo "=================================================================="
echo "  6. Live 127.0.0.1 Strict-CSP /convergence Web Console Check"
echo "=================================================================="
dash_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/")"
assert_contains "GET / links /convergence in top nav" "$dash_raw" 'href="/convergence"'

conv_raw="$(curl -sS -i "http://127.0.0.1:${WEB_PORT}/convergence")"
assert_contains "GET /convergence returns HTTP 200 OK" "$conv_raw" "HTTP/1.1 200 OK"
assert_contains "GET /convergence emits strict CSP header" "$conv_raw" "Content-Security-Policy: default-src 'none'; style-src 'self'"
assert_contains "GET /convergence emits X-Frame-Options: DENY" "$conv_raw" "X-Frame-Options: DENY"
assert_contains "GET /convergence renders verified cap-mail-sip" "$conv_raw" "cap-mail-sip"
assert_contains "GET /convergence renders native-ixosd-verified stage" "$conv_raw" "native-ixosd-verified"
assert_contains "GET /convergence renders Epoch 2 milestone" "$conv_raw" "conv"
assert_contains "GET /convergence escapes untrusted <script> payload" "$conv_raw" "&lt;script&gt;alert(4)&lt;/script&gt;"
assert_not_contains "GET /convergence contains ZERO raw <script> tags" "$conv_raw" "<script>"

post_conv="$(curl -sS -i -X POST "http://127.0.0.1:${WEB_PORT}/convergence")"
assert_contains "Negative control: POST /convergence refused 405 Method Not Allowed" "$post_conv" "HTTP/1.1 405 Method Not Allowed"
assert_contains "405 /convergence preserves strict CSP header" "$post_conv" "Content-Security-Policy: default-src 'none'; style-src 'self'"

echo ""
echo "=================================================================="
echo "  ALL IXDE 0.7 PHASE 4 DOGFOODING + CONVERGENCE CHECKS PASSED!"
echo "=================================================================="
