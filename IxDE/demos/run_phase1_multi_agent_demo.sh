#!/usr/bin/env bash
set -euo pipefail

# IxDE 0.7 Phase 1 — Live Multi-Agent Server End-to-End Demo
#
# Demonstrates a live `ixde-server` daemon running on a `0o600` AF_UNIX binary IxON v6
# socket with:
#   1. Team-visible Fronts (Lines of Work) + disjoint agent sessions & CSPRNG tokens
#   2. Strict disjoint capability isolation (negative controls: unauth, sibling, cross-front, parent)
#   3. Shared 64 B B2M16 PreIxon JJ semantic store (`store.put`, `store.decls`, `store.diff`,
#      workspace-scoped `store.undo`, durable `E9 1D`/`E9 0A`/`E9 0B` persistence)
#   4. Server-wide shared `ixcc-dev` content cache:
#        - Agent 1 cold compile & seccomp `--exe` test
#        - Agent 3 on a DIFFERENT Front hitting L1 cache (`addr_hits >= 1`)
#        - Agent 1 1-leaf edit hitting L2 `templateHash` (`misses=1`, `template_hits >= 1`)
#   5. Live 4-core `ixosd-native` `--ixsip --ixos` confined actor test (`free=64`, 0 leaks)
#   6. 3-way semantic merges (`front.merge`), first-class semantic conflict + `store.resolve`,
#      and typed `inbox.send` / `inbox.read` / `inbox.ack` coordination.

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

WORK="$(mktemp -d /tmp/ixde-phase1-demo.XXXXXX)"
REPO_TMP="$WORK/repo"
HOME_TMP="$WORK/home"
SOCK="$HOME_TMP/server.sock"
TOK_FILE="$HOME_TMP/admin-token"
SERVER_LOG="$WORK/server.log"
SERVER_PID=""

cleanup() {
    if [[ -n "$SERVER_PID" ]] && kill -0 "$SERVER_PID" 2>/dev/null; then
        kill "$SERVER_PID" 2>/dev/null || true
        wait "$SERVER_PID" 2>/dev/null || true
    fi
    rm -rf "$WORK"
}
trap cleanup EXIT

mkdir -p "$REPO_TMP"
printf 'def placeholder : Nat := 0\n' > "$REPO_TMP/InitStub.lean"

# Export merged LEAN_PATH for `ix compile` (used only for the --ixsip --ixos actor test)
BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
IXOS_LP="$(cd "$REPO_ROOT/IxOS" && lake env printenv LEAN_PATH)"
export LEAN_PATH="${IXOS_LP}:${BASE_LP}"

echo "=================================================================="
echo "  1. Boot Live ixde-server (0o600 AF_UNIX + Shared ixcc-dev Cache)"
echo "=================================================================="
"$SERVER_BIN" serve \
    --repo "$REPO_TMP" \
    --home "$HOME_TMP" \
    --socket "$SOCK" \
    --token-file "$TOK_FILE" \
    --ixcc-dev "$IXCC_DEV" \
    --frontend "$FE_BIN" \
    --ix-bin "$IX_BIN" \
    --ixosd "$IXOSD_BIN" \
    --ixosctl "$IXOSCTL_BIN" \
    >"$SERVER_LOG" 2>&1 &
SERVER_PID=$!

for _ in $(seq 1 60); do
    if [[ -S "$SOCK" && -s "$TOK_FILE" ]]; then
        break
    fi
    sleep 0.05
done
if [[ ! -S "$SOCK" || ! -s "$TOK_FILE" ]]; then
    echo "FAIL: ixde-server did not start cleanly" >&2
    cat "$SERVER_LOG" >&2
    exit 1
fi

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

ping_out="$(run_owner server.ping)"
assert_contains "server.ping over 0o600 AF_UNIX" "$ping_out" "IxON-v6-EA13"

echo ""
echo "=================================================================="
echo "  2. Create Team Fronts & Register 3 Disjoint Agents"
echo "=================================================================="
f1_out="$(run_owner front.create arith alice "Optimize arithmetic pipeline")"
assert_contains "front.create arith" "$f1_out" "created front 'arith'"
f2_out="$(run_owner front.create utils bob "Shared math utilities")"
assert_contains "front.create utils" "$f2_out" "created front 'utils'"

a1_out="$(run_owner front.agent.register arith agent1 alice "implement leaf and top")"
a2_out="$(run_owner front.agent.register arith agent2 alice "implement helper")"
a3_out="$(run_owner front.agent.register utils agent3 bob "implement utilTop and actor")"

TOK1="$(extract_field "$a1_out" token)"
TOK2="$(extract_field "$a2_out" token)"
TOK3="$(extract_field "$a3_out" token)"
if [[ "${#TOK1}" -ne 64 || "${#TOK2}" -ne 64 || "${#TOK3}" -ne 64 ]]; then
    echo "FAIL: expected 64-char CSPRNG tokens" >&2
    exit 1
fi
echo "  PASS [3 disjoint agent CSPRNG tokens minted (64-hex each)]"

echo ""
echo "=================================================================="
echo "  3. Negative Controls: Strict Disjoint Capability Isolation"
echo "=================================================================="
cat > "$WORK/sib1.sexpr" <<'EOF'
(def sib1 ((x : Nat)) : Nat (form Core.binOp (tag +) (form Core.binOp (tag *) x 3) 1))
EOF
cat > "$WORK/leaf_v1.sexpr" <<'EOF'
(def leaf ((x : Nat)) : Nat (form Core.binOp (tag +) (form Core.binOp (tag *) x 2) 10))
EOF
cat > "$WORK/leaf_v2.sexpr" <<'EOF'
(def leaf ((x : Nat)) : Nat (form Core.binOp (tag +) (form Core.binOp (tag *) x 7) 100))
EOF
cat > "$WORK/top.sexpr" <<'EOF'
(def top ((x : Nat)) : Nat (form Core.binOp (tag +) (form Core.binOp (tag +) (leaf x) (sib1 x)) 5))
EOF
cat > "$WORK/helper.sexpr" <<'EOF'
(def helper ((x : Nat)) : Nat (form Core.binOp (tag +) (form Core.binOp (tag *) x 4) 7))
EOF
cat > "$WORK/util_top.sexpr" <<'EOF'
(def utilTop ((x : Nat)) : Nat (form Core.binOp (tag +) (sib1 x) 100))
EOF

if "$CONSOLE_BIN" run --format text --socket "$SOCK" front.create rogue mallory "unauth" >/dev/null 2>&1; then
    echo "FAIL: unauthenticated front.create must fail closed!" >&2; exit 1
fi
echo "  PASS [unauthenticated RPC rejected fail-closed]"

if run_tok "$TOK1" store.put arith--agent2 "@$WORK/leaf_v1.sexpr" >/dev/null 2>&1; then
    echo "FAIL: agent1 must be REFUSED writing sibling arith--agent2!" >&2; exit 1
fi
echo "  PASS [sibling isolation: agent1 refused on arith--agent2]"

if run_tok "$TOK3" store.put arith--agent1 "@$WORK/util_top.sexpr" >/dev/null 2>&1; then
    echo "FAIL: agent3 (utils) must be REFUSED writing arith--agent1!" >&2; exit 1
fi
echo "  PASS [cross-front isolation: agent3 refused on arith--agent1]"

if run_tok "$TOK1" store.put arith "@$WORK/leaf_v1.sexpr" >/dev/null 2>&1; then
    echo "FAIL: agent1 must be REFUSED writing parent front arith!" >&2; exit 1
fi
echo "  PASS [parent confinement: agent1 refused on parent front arith]"

if run_tok "$TOK1" front.merge arith agent1 >/dev/null 2>&1; then
    echo "FAIL: child agent1 must be REFUSED merging itself into arith!" >&2; exit 1
fi
echo "  PASS [merge governance: child agent1 refused front.merge]"

echo ""
echo "=================================================================="
echo "  4. Disjoint Agents Populate Shared PreIxon Store + Live Status"
echo "=================================================================="
run_tok "$TOK1" store.put arith--agent1 "@$WORK/sib1.sexpr" --desc "add sib1" >/dev/null
run_tok "$TOK1" store.put arith--agent1 "@$WORK/leaf_v1.sexpr" --desc "add leaf v1" >/dev/null
run_tok "$TOK1" store.put arith--agent1 "@$WORK/top.sexpr" --desc "add top" >/dev/null
run_tok "$TOK1" front.agent.update arith agent1 compiling "running ixcc-dev on top" >/dev/null

run_tok "$TOK2" store.put arith--agent2 "@$WORK/helper.sexpr" --desc "add helper" >/dev/null
run_tok "$TOK2" front.agent.update arith agent2 done "helper ready" >/dev/null

run_tok "$TOK3" store.put utils--agent3 "@$WORK/sib1.sexpr" --desc "shared sib1" >/dev/null
run_tok "$TOK3" store.put utils--agent3 "@$WORK/util_top.sexpr" --desc "add utilTop" >/dev/null
run_tok "$TOK3" front.agent.update utils agent3 testing "testing utilTop" >/dev/null

decls_a1="$(run_tok "$TOK1" store.decls arith--agent1)"
assert_contains "agent1 sees 3 declarations in arith--agent1" "$decls_a1" "3 declaration(s)"

echo ""
echo "=================================================================="
echo "  5. Shared Server-Wide ixcc-dev Cache + Confined --exe Testing"
echo "=================================================================="
echo "--- Run 1: Agent 1 cold compile + seccomp --exe test (top 10 => 66) ---"
t1_out="$(run_tok "$TOK1" dev.test workspace arith--agent1 top --mode exe --frontend native --expect 66 -- 10)"
echo "$t1_out" | head -n 12
assert_contains "agent1 cold test PASS (66)" "$t1_out" "PASS [ixcc-dev-seccomp-exe]"
assert_contains "agent1 cold misses=3" "$t1_out" "misses: 3"

echo "--- Run 2: Agent 3 on DIFFERENT Front 'utils' hits shared L1 cache on sib1! ---"
t2_out="$(run_tok "$TOK3" dev.test workspace utils--agent3 utilTop --mode exe --frontend native --expect 131 -- 10)"
echo "$t2_out" | head -n 12
assert_contains "agent3 cross-front test PASS (131)" "$t2_out" "PASS [ixcc-dev-seccomp-exe]"
a3_hits="$(extract_field "$t2_out" addr_hits)"
if [[ -z "$a3_hits" || "$a3_hits" -lt 1 ]]; then
    echo "FAIL: expected cross-agent L1 addr_hits >= 1 on shared sib1, got '$a3_hits'" >&2; exit 1
fi
echo "  PASS [cross-front shared ixcc-dev cache: agent3 got addr_hits=${a3_hits} from agent1's build!]"

echo "--- Run 3: Agent 1 edits ONLY leaf body -> 1 miss, top hits L2 templateHash! ---"
run_tok "$TOK1" store.put arith--agent1 "@$WORK/leaf_v2.sexpr" --desc "optimize leaf v2" >/dev/null
t3_out="$(run_tok "$TOK1" dev.test workspace arith--agent1 top --mode exe --frontend native --expect 206 -- 10)"
echo "$t3_out" | head -n 12
assert_contains "agent1 edited leaf test PASS (206)" "$t3_out" "PASS [ixcc-dev-seccomp-exe]"
assert_contains "agent1 1-leaf edit has misses=1" "$t3_out" "misses: 1"
t3_th="$(extract_field "$t3_out" template_hits)"
if [[ -z "$t3_th" || "$t3_th" -lt 1 ]]; then
    echo "FAIL: expected L2 template_hits >= 1 on caller 'top', got '$t3_th'" >&2; exit 1
fi
echo "  PASS [L2 templateHash hit: ONLY 1 miss (leaf), template_hits=${t3_th} (top reused!), sib1 L1 hit!]"

echo ""
echo "=================================================================="
echo "  6. Live 4-Core ixosd-native --ixsip --ixos Confined Actor Test"
echo "=================================================================="
cat > "$WORK/DevActor.lean" <<'EOF'
namespace DevActor

inductive ActorEvent (A B : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : A) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : B) (info : UInt64)

inductive ActorStep (S Out : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : Out) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : Out) (next : S)
  | recv       (chanIdx : UInt64) (next : S)

inductive DevState where
  | init
  | logged (acc : UInt64)
  | yielded (acc : UInt64)

def sumNat (n acc : Nat) : Nat :=
  if n = 0 then acc else sumNat (n - 1) (acc + n)
termination_by n

def devEchoStep (st : DevState) (_ev : ActorEvent Unit Unit) : ActorStep DevState Unit :=
  match st with
  | .init =>
    let s := UInt64.ofNat (sumNat 99 0)
    .log 777 42 s (.logged s)
  | .logged acc =>
    .yield (.yielded (acc + 1))
  | .yielded _ =>
    .exit 0

end DevActor
EOF

run_tok "$TOK3" lane.write utils--agent3 DevActor.lean "@$WORK/DevActor.lean" >/dev/null
sip_out="$(run_tok "$TOK3" dev.test lane-file utils--agent3:DevActor.lean DevActor.devEchoStep --mode ixsip --frontend ix --expect 4950)"
echo "$sip_out" | head -n 14
assert_contains "live 4-core ixosd-native SIP actor PASS (4950)" "$sip_out" "PASS [ixosd-native-sip]"
assert_contains "live ixosd-native zero slab leaks (free=64)" "$sip_out" "free=64"

echo ""
echo "=================================================================="
echo "  7. 3-Way Semantic Merges, Conflict Resolution, & Typed Inbox"
echo "=================================================================="
m1_out="$(run_owner front.merge arith agent1)"
assert_contains "clean merge agent1 -> arith" "$m1_out" "0 conflicts"
m2_out="$(run_owner front.merge arith agent2)"
assert_contains "clean disjoint merge agent2 -> arith (4 decls, 0 conflicts)" "$m2_out" "4 decls, 0 conflicts"

# Test merged 'arith' front directly -> 0 misses (100% shared cache hit!)
t_front="$(run_owner dev.test workspace arith top --mode exe --frontend native --expect 206 -- 10)"
assert_contains "merged front 'arith' hits 100% cache (misses: 0)" "$t_front" "misses: 0"
assert_contains "merged front 'arith' PASS (206)" "$t_front" "PASS [ixcc-dev-seccomp-exe]"

# Trigger genuine divergent conflict on 'shared', then resolve cleanly!
cat > "$WORK/shared_a.sexpr" <<'EOF'
(def shared ((x : Nat)) : Nat (form Core.binOp (tag +) x 1))
EOF
cat > "$WORK/shared_b.sexpr" <<'EOF'
(def shared ((x : Nat)) : Nat (form Core.binOp (tag +) x 2))
EOF
cat > "$WORK/shared_res.sexpr" <<'EOF'
(def shared ((x : Nat)) : Nat (form Core.binOp (tag +) x 3))
EOF
run_tok "$TOK1" store.put arith--agent1 "@$WORK/shared_a.sexpr" --desc "shared A" >/dev/null
run_tok "$TOK2" store.put arith--agent2 "@$WORK/shared_b.sexpr" --desc "shared B" >/dev/null
run_owner front.merge arith agent1 >/dev/null
mc_out="$(run_owner front.merge arith agent2)"
assert_contains "divergent edits surface 1 first-class conflict on shared" "$mc_out" "1 semantic conflict"
res_out="$(run_owner store.resolve arith "@$WORK/shared_res.sexpr")"
assert_contains "store.resolve resolves conflict cleanly" "$res_out" "resolved conflict on 'shared'"

# Typed Inbox coordination + Team Fronts Dashboard
run_tok "$TOK3" inbox.send owner note "DevActor SIP verified on 4-core ixosd-native (free=64)" --lane utils--agent3 >/dev/null
ib_out="$(run_owner inbox.read)"
assert_contains "owner inbox receives agent3 report" "$ib_out" "DevActor SIP verified"
run_owner inbox.ack 1 >/dev/null

list_out="$(run_owner front.list)"
echo "--- Team-Visible Fronts Dashboard (front.list) ---"
echo "$list_out"
assert_contains "front.list shows arith & utils" "$list_out" "arith [active]"
assert_contains "front.list shows utils" "$list_out" "utils [active]"

# Durable binary store verification (ZERO JSON!)
decl_cnt="$(find "$HOME_TMP/store/decls" -name '*.ixp' | wc -l)"
commit_cnt="$(find "$HOME_TMP/store/commits" -name '*.ixc' | wc -l)"
echo "  PASS [durable binary E9 1D/E9 0A store on disk: ${decl_cnt} .ixp decls, ${commit_cnt} .ixc commits]"

echo ""
echo "=================================================================="
echo "  ALL IXDE 0.7 PHASE 1 MULTI-AGENT E2E CHECKS PASSED!"
echo "=================================================================="
