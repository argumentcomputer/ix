#!/usr/bin/env bash
# End-to-end live demonstration of all six certified Ix smart contracts
# (three financial contracts + three BLAKE3-256 / WOTS post-quantum contracts)
# against a live `ix-contract-server` instance.
#
# For every contract this script exercises the complete trustless lifecycle:
#   1. `ix-contract publish`  — server compiles `.ix` -> `Ixon` -> `IxCK`
#                               (checking all embedded formal theorems) ->
#                               `IxCC` -> `IxCCAiur` -> `Aiur` -> CertiFRI VK
#   2. `ix-contract import`   — fresh client downloads source + artifacts and
#                               recompiles locally to verify every VK byte
#   3. `ix-contract-prover vk --expect-vk` — exact Lean <-> Rust VK byte parity
#   4. `ix-contract exec`     — live Multi-STARK prove + pure-Lean transition
#                               verification + atomic server state commit
#   5. Negative controls      — real STARK proofs of invalid/rejected transitions
#                               submitted to the server and rejected HTTP 400
#                               with zero state mutation

set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

IX_CONTRACT="${IX_CONTRACT:-$REPO_ROOT/IxCCAiur/.lake/build/bin/ix-contract}"
PROVER="${IX_CONTRACT_PROVER:-$REPO_ROOT/target/release/ix-contract-prover}"
SERVER="${IX_CONTRACT_SERVER_BIN:-$REPO_ROOT/target/release/ix-contract-server}"
DEMO_PORT="${IX_DEMO_PORT:-18789}"
SERVER_URL="http://127.0.0.1:${DEMO_PORT}"

for bin in "$IX_CONTRACT" "$PROVER" "$SERVER"; do
  if [[ ! -x "$bin" ]]; then
    echo "error: required executable not found: $bin" >&2
    echo "Build the Lean CLI and Rust prover/server from repo root:" >&2
    echo "  nix develop -c lake -d IxCCAiur build ix-contract" >&2
    echo "  nix develop -c cargo build --release -p aiur --features parallel --bin ix-contract-prover --bin ix-contract-server" >&2
    exit 1
  fi
done

WORK_DIR="$(mktemp -d /tmp/ix-smart-contract-demo-XXXXXX)"
SERVER_DATA="$WORK_DIR/ledger"
CLIENT_STORE="$WORK_DIR/client-store"
PROOFS_DIR="$WORK_DIR/proofs"
SERVER_LOG="$WORK_DIR/server.log"
mkdir -p "$SERVER_DATA" "$CLIENT_STORE" "$PROOFS_DIR"

SERVER_PID=""
cleanup() {
  if [[ -n "$SERVER_PID" ]] && kill -0 "$SERVER_PID" 2>/dev/null; then
    kill "$SERVER_PID" 2>/dev/null || true
    wait "$SERVER_PID" 2>/dev/null || true
  fi
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

section() {
  echo ""
  echo "========================================================================"
  echo "  $1"
  echo "========================================================================"
}

py_b3() {
  python3 -c "import sys; sys.path.insert(0, '$SCRIPT_DIR'); import blake3_ref as p; $1"
}

extract_contract_id() {
  awk '/contract_id:/ { print $2; exit }'
}

check_vk_parity() {
  local cid="$1"
  shift
  for fn in "$@"; do
    "$PROVER" vk \
      --ixa "$CLIENT_STORE/$cid/fns/$fn.ixa" \
      --expect-vk "$CLIENT_STORE/$cid/fns/$fn.vk" >/dev/null
    echo "  [VK parity] $fn: Lean FormalKey == Rust Backend::for_batch (EXACT)"
  done
}

assert_state() {
  local cid="$1"
  local expected_seq="$2"
  local expected_state="$3"
  local out
  out="$("$IX_CONTRACT" state "$cid" --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER")"
  local actual_seq actual_state
  actual_seq="$(printf '%s\n' "$out" | awk '/^seq:/ { print $2; exit }')"
  actual_state="$(printf '%s\n' "$out" | sed -n 's/^state:[[:space:]]*//p' | head -n1)"
  if [[ "$actual_seq" != "$expected_seq" || "$actual_state" != "$expected_state" ]]; then
    echo "error: state mismatch for $cid" >&2
    echo "  expected: seq=$expected_seq state=$expected_state" >&2
    echo "  actual:   seq=$actual_seq state=$actual_state" >&2
    exit 1
  fi
  echo "  [state ok]  seq=$actual_seq state=$actual_state"
}

assert_server_rejects() {
  local label="$1"
  local cid="$2"
  local fn="$3"
  local full_args="$4"
  local expected_seq="$5"
  local expected_state="$6"
  local pdir="$PROOFS_DIR/neg-$label"
  rm -rf "$pdir"
  "$IX_CONTRACT" prove "$cid" "$fn" \
    --args "$full_args" \
    --out "$pdir" \
    --store "$CLIENT_STORE" \
    --prover "$PROVER" >/dev/null
  if "$IX_CONTRACT" submit "$cid" "$pdir" \
      --fn "$fn" \
      --store "$CLIENT_STORE" \
      --server "$SERVER_URL" \
      --prover "$PROVER" >/dev/null 2>&1; then
    echo "error: negative control '$label' was unexpectedly ACCEPTED by server!" >&2
    exit 1
  fi
  echo "  [neg ok]    $label: rejected by server (state unchanged)"
  assert_state "$cid" "$expected_seq" "$expected_state"
}

# ----------------------------------------------------------------------------
# Boot live centralized state-consensus server
# ----------------------------------------------------------------------------
section "0. Starting ix-contract-server on $SERVER_URL"
"$SERVER" \
  --listen "127.0.0.1:${DEMO_PORT}" \
  --data-dir "$SERVER_DATA" \
  --ix-contract "$IX_CONTRACT" \
  >"$SERVER_LOG" 2>&1 &
SERVER_PID=$!

for _ in $(seq 1 50); do
  if "$PROVER" http --method GET --url "$SERVER_URL/health" >/dev/null 2>&1; then
    break
  fi
  sleep 0.1
done
"$PROVER" http --method GET --url "$SERVER_URL/health"
echo ""

# ----------------------------------------------------------------------------
# 1. Constant-Product AMM Pool (amm.ix)
# ----------------------------------------------------------------------------
section "1. Constant-Product AMM Pool (amm.ix — 3 fns, 16 embedded theorems)"
AMM_PUB="$("$IX_CONTRACT" publish "$SCRIPT_DIR/amm.ix" \
  --fn swapAForB:pred:3:1 \
  --fn addLiquidity:pred:3:1 \
  --fn removeLiquidity:pred:3:1 \
  --state-slots 3 \
  --init 10000,20000,10000 \
  --server "$SERVER_URL" \
  --prover "$PROVER")"
AMM_ID="$(printf '%s\n' "$AMM_PUB" | extract_contract_id)"
echo "  published:  $AMM_ID"

"$IX_CONTRACT" import "$AMM_ID" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER" >/dev/null
echo "  imported:   trustless local recompilation + VK check PASS"
check_vk_parity "$AMM_ID" swapAForB addLiquidity removeLiquidity

"$IX_CONTRACT" exec "$AMM_ID" swapAForB \
  --new-state 11000,18187,10000 \
  --args 1000,1800,1813,3 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$AMM_ID" 1 "[11000, 18187, 10000]"

"$IX_CONTRACT" exec "$AMM_ID" addLiquidity \
  --new-state 12100,20006,11000 \
  --args 1100,1819,1000 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$AMM_ID" 2 "[12100, 20006, 11000]"

"$IX_CONTRACT" exec "$AMM_ID" removeLiquidity \
  --new-state 11000,18188,10000 \
  --args 1000,1100,1818 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$AMM_ID" 3 "[11000, 18188, 10000]"

# Negative control: violate constant-product k by 1 unit on swapAForB
assert_server_rejects "amm-broken-k" "$AMM_ID" swapAForB \
  "11000,18188,10000,12000,16676,10000,1000,1500,1512,3" \
  3 "[11000, 18188, 10000]"

# ----------------------------------------------------------------------------
# 2. Multi-Party Payment Channel & Dispute Escrow (payment_channel.ix)
# ----------------------------------------------------------------------------
section "2. Payment Channel & Dispute Escrow (payment_channel.ix — 4 fns, 13 theorems)"
CHAN_PUB="$("$IX_CONTRACT" publish "$SCRIPT_DIR/payment_channel.ix" \
  --fn updateState:pred:5:1 \
  --fn openDispute:pred:5:1 \
  --fn challengeDispute:pred:5:1 \
  --fn settle:pred:5:1 \
  --state-slots 5 \
  --init 10000,6000,4000,0,0 \
  --server "$SERVER_URL" \
  --prover "$PROVER")"
CHAN_ID="$(printf '%s\n' "$CHAN_PUB" | extract_contract_id)"
echo "  published:  $CHAN_ID"

"$IX_CONTRACT" import "$CHAN_ID" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER" >/dev/null
echo "  imported:   trustless local recompilation + VK check PASS"
check_vk_parity "$CHAN_ID" updateState openDispute challengeDispute settle

"$IX_CONTRACT" exec "$CHAN_ID" updateState \
  --new-state 10000,5500,4500,1,0 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$CHAN_ID" 1 "[10000, 5500, 4500, 1, 0]"

"$IX_CONTRACT" exec "$CHAN_ID" openDispute \
  --new-state 10000,5500,4500,1,1 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$CHAN_ID" 2 "[10000, 5500, 4500, 1, 1]"

"$IX_CONTRACT" exec "$CHAN_ID" challengeDispute \
  --new-state 10000,7000,3000,5,1 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$CHAN_ID" 3 "[10000, 7000, 3000, 5, 1]"

"$IX_CONTRACT" exec "$CHAN_ID" settle \
  --new-state 10000,7000,3000,5,2 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$CHAN_ID" 4 "[10000, 7000, 3000, 5, 2]"

# Negative control: cannot update after terminal Settled status (2)
assert_server_rejects "channel-after-settle" "$CHAN_ID" updateState \
  "10000,7000,3000,5,2,10000,6500,3500,6,0" \
  4 "[10000, 7000, 3000, 5, 2]"

# ----------------------------------------------------------------------------
# 3. Rate-Limited DAO Treasury & Epoch Vesting Vault (treasury.ix)
# ----------------------------------------------------------------------------
section "3. Rate-Limited DAO Treasury (treasury.ix — 3 fns, 11 embedded theorems)"
TREAS_PUB="$("$IX_CONTRACT" publish "$SCRIPT_DIR/treasury.ix" \
  --fn executeSpend:pred:5:1 \
  --fn deposit:pred:5:1 \
  --fn advanceEpoch:pred:5:1 \
  --state-slots 5 \
  --init 100000,1,20000,0,0 \
  --server "$SERVER_URL" \
  --prover "$PROVER")"
TREAS_ID="$(printf '%s\n' "$TREAS_PUB" | extract_contract_id)"
echo "  published:  $TREAS_ID"

"$IX_CONTRACT" import "$TREAS_ID" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER" >/dev/null
echo "  imported:   trustless local recompilation + VK check PASS"
check_vk_parity "$TREAS_ID" executeSpend deposit advanceEpoch

"$IX_CONTRACT" exec "$TREAS_ID" executeSpend \
  --new-state 88000,1,20000,12000,1 \
  --args 12000 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$TREAS_ID" 1 "[88000, 1, 20000, 12000, 1]"

"$IX_CONTRACT" exec "$TREAS_ID" deposit \
  --new-state 93000,1,20000,12000,2 \
  --args 5000 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$TREAS_ID" 2 "[93000, 1, 20000, 12000, 2]"

# Negative control: over-cap spend (12000 + 9000 = 21000 > 20000)
assert_server_rejects "treasury-over-cap" "$TREAS_ID" executeSpend \
  "93000,1,20000,12000,2,84000,1,20000,21000,3,9000" \
  2 "[93000, 1, 20000, 12000, 2]"

"$IX_CONTRACT" exec "$TREAS_ID" advanceEpoch \
  --new-state 93000,2,25000,0,3 \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$TREAS_ID" 3 "[93000, 2, 25000, 0, 3]"

# ----------------------------------------------------------------------------
# 4. Sealed-Bid Vickrey Auction (vickrey_auction.ix — BLAKE3-256)
# ----------------------------------------------------------------------------
section "4. Sealed-Bid Vickrey Auction (vickrey_auction.ix — BLAKE3-256, 3 theorems)"
IFS=$'\t' read -r V_INIT V_S0_NEW V_S0_ARGS V_S1_NEW V_S1_ARGS V_S2_NEW V_S2_ARGS \
  V_SETTLE_NEW V_SETTLE_ARGS V_BAD_SALT_FULL V_EXP_S2 V_EXP_FINAL <<<"$(py_b3 '
leaves = [p.ZERO_DIGEST8] * 4
r0 = p.merkle_root(2, leaves)
init_st = [0, *r0, 100, 0, 0]

def do_commit(slot, bid, salt):
    sibs = p.merkle_proof(2, leaves, slot)
    c = p.bid_commit(slot, bid, salt)
    leaves[slot] = c
    nr = p.merkle_root(2, leaves)
    return [0, *nr, 100, 0, 0], [slot, *c, *p.flatten_proof(sibs)], nr

s0_new, s0_args, _ = do_commit(0, 120, 11111)
s1_new, s1_args, _ = do_commit(1, 350, 22222)
s2_new, s2_args, r3 = do_commit(2, 240, 33333)

win, _top, _sec, clr = p.vickrey_settle([120, 350, 240, 0], 100)
assert (win, clr) == (1, 240)
settle_new = [1, *r3, 100, win, clr]
settle_args = [120, 11111, 350, 22222, 240, 33333, 0, 0]
bad_salt_full = [*s2_new, *settle_new, 120, 11111, 350, 22223, 240, 33333, 0, 0]

csv = lambda xs: ",".join(str(x) for x in xs)
brk = lambda xs: "[" + ", ".join(str(x) for x in xs) + "]"
print("\t".join([
    csv(init_st), csv(s0_new), csv(s0_args), csv(s1_new), csv(s1_args),
    csv(s2_new), csv(s2_args), csv(settle_new), csv(settle_args),
    csv(bad_salt_full), brk(s2_new), brk(settle_new)
]))
')"

VICK_PUB="$("$IX_CONTRACT" publish "$SCRIPT_DIR/vickrey_auction.ix" \
  --prelude blake3 \
  --fn commitBid:pred:12:1 \
  --fn settleAuction:pred:12:1 \
  --state-slots 12 \
  --init "$V_INIT" \
  --server "$SERVER_URL" \
  --prover "$PROVER")"
VICK_ID="$(printf '%s\n' "$VICK_PUB" | extract_contract_id)"
echo "  published:  $VICK_ID"

"$IX_CONTRACT" import "$VICK_ID" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER" >/dev/null
echo "  imported:   trustless local recompilation + VK check PASS"
check_vk_parity "$VICK_ID" commitBid settleAuction

"$IX_CONTRACT" exec "$VICK_ID" commitBid \
  --new-state "$V_S0_NEW" --args "$V_S0_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
"$IX_CONTRACT" exec "$VICK_ID" commitBid \
  --new-state "$V_S1_NEW" --args "$V_S1_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
"$IX_CONTRACT" exec "$VICK_ID" commitBid \
  --new-state "$V_S2_NEW" --args "$V_S2_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$VICK_ID" 3 "$V_EXP_S2"

# Negative control: wrong bid salt during reveal
assert_server_rejects "vickrey-bad-salt" "$VICK_ID" settleAuction \
  "$V_BAD_SALT_FULL" 3 "$V_EXP_S2"

"$IX_CONTRACT" exec "$VICK_ID" settleAuction \
  --new-state "$V_SETTLE_NEW" --args "$V_SETTLE_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$VICK_ID" 4 "$V_EXP_FINAL"

# ----------------------------------------------------------------------------
# 5. Merkle Account Token Ledger (merkle_token.ix — BLAKE3-256 depth-3)
# ----------------------------------------------------------------------------
section "5. Merkle Account Token Ledger (merkle_token.ix — BLAKE3-256, 3 theorems)"
IFS=$'\t' read -r M_INIT M_MINT_NEW M_MINT_ARGS M_XFER_NEW M_XFER_ARGS \
  M_BAD_SIB_FULL M_EXP_XFER <<<"$(py_b3 '
bals = [0] * 8
leaves = p.account_leaves(bals)
r0 = p.merkle_root(3, leaves)
init_st = [*r0, 0, 0]

# Mint 1000 into account 2
mint_sibs = p.merkle_proof(3, leaves, 2)
bals[2] += 1000
leaves = p.account_leaves(bals)
r1 = p.merkle_root(3, leaves)
mint_new = [*r1, 1000, 1]
mint_args = [2, 0, 1000, *p.flatten_proof(mint_sibs)]

# Transfer 350 from account 2 to account 5
from_sibs = p.merkle_proof(3, leaves, 2)
bals[2] -= 350
mid_leaves = p.account_leaves(bals)
to_sibs = p.merkle_proof(3, mid_leaves, 5)
bals[5] += 350
leaves = p.account_leaves(bals)
r2 = p.merkle_root(3, leaves)
xfer_new = [*r2, 1000, 2]
xfer_args = [2, 1000, 5, 0, 350, *p.flatten_proof(from_sibs), *p.flatten_proof(to_sibs)]

# Negative control: transfer 100 from account 5 to account 1 with corrupted sibling
bad_from_sibs = p.merkle_proof(3, leaves, 5)
tmp_bals = list(bals)
tmp_bals[5] -= 100
tmp_mid = p.account_leaves(tmp_bals)
bad_to_sibs = p.merkle_proof(3, tmp_mid, 1)
tmp_bals[1] += 100
r3 = p.merkle_root(3, p.account_leaves(tmp_bals))
bad_from_flat = p.flatten_proof(bad_from_sibs)
bad_from_flat[0] += 1
bad_sib_full = [*xfer_new, *r3, 1000, 3, 5, 350, 1, 0, 100, *bad_from_flat, *p.flatten_proof(bad_to_sibs)]

csv = lambda xs: ",".join(str(x) for x in xs)
brk = lambda xs: "[" + ", ".join(str(x) for x in xs) + "]"
print("\t".join([
    csv(init_st), csv(mint_new), csv(mint_args), csv(xfer_new), csv(xfer_args),
    csv(bad_sib_full), brk(xfer_new)
]))
')"

TOK_PUB="$("$IX_CONTRACT" publish "$SCRIPT_DIR/merkle_token.ix" \
  --prelude blake3 \
  --fn transfer:pred:10:1 \
  --fn mint:pred:10:1 \
  --state-slots 10 \
  --init "$M_INIT" \
  --server "$SERVER_URL" \
  --prover "$PROVER")"
TOK_ID="$(printf '%s\n' "$TOK_PUB" | extract_contract_id)"
echo "  published:  $TOK_ID"

"$IX_CONTRACT" import "$TOK_ID" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER" >/dev/null
echo "  imported:   trustless local recompilation + VK check PASS"
check_vk_parity "$TOK_ID" transfer mint

"$IX_CONTRACT" exec "$TOK_ID" mint \
  --new-state "$M_MINT_NEW" --args "$M_MINT_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
"$IX_CONTRACT" exec "$TOK_ID" transfer \
  --new-state "$M_XFER_NEW" --args "$M_XFER_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$TOK_ID" 2 "$M_EXP_XFER"

# Negative control: corrupted Merkle sibling on transfer
assert_server_rejects "merkle-bad-sibling" "$TOK_ID" transfer \
  "$M_BAD_SIB_FULL" 2 "$M_EXP_XFER"

# ----------------------------------------------------------------------------
# 6. Post-Quantum 2-of-4 Multi-Sig Treasury Vault (pq_multisig.ix — WOTS-BLAKE3)
# ----------------------------------------------------------------------------
section "6. Post-Quantum 2-of-4 Multi-Sig Vault (pq_multisig.ix — WOTS-BLAKE3, 6 theorems)"
IFS=$'\t' read -r PQ_INIT PQ_SPEND_NEW PQ_SPEND_ARGS PQ_DUP_FULL \
  PQ_RESET_NEW PQ_RESET_ARGS PQ_EXP_SPEND PQ_EXP_RESET <<<"$(py_b3 '
seeds = [1001, 2002, 3003, 4004]
pks = [p.wots_keygen(s)[2] for s in seeds]
sroot = p.merkle_root(2, pks)
proofs = [p.merkle_proof(2, pks, i) for i in range(4)]

init_st = [*sroot, 1000, 500, 0, 0]

# Spend 250 to recipient 42 at nonce 0, signed by signers 0 and 2
msg_spend = p.spend_msg_digest(42, 250, 0)
sig0 = p.wots_sign(seeds[0], msg_spend)
sig2 = p.wots_sign(seeds[2], msg_spend)
spend_new = [*sroot, 750, 500, 250, 1]
spend_args = [
    42, 250,
    0, *p.flatten_proof(sig0), *p.flatten_proof(proofs[0]),
    2, *p.flatten_proof(sig2), *p.flatten_proof(proofs[2]),
]

# Negative control: duplicate signer (0 and 0) attempting spend at nonce 1
msg_bad = p.spend_msg_digest(99, 100, 1)
sig0_bad = p.wots_sign(seeds[0], msg_bad)
dup_new = [*sroot, 650, 500, 350, 2]
dup_full = [
    *spend_new, *dup_new, 99, 100,
    0, *p.flatten_proof(sig0_bad), *p.flatten_proof(proofs[0]),
    0, *p.flatten_proof(sig0_bad), *p.flatten_proof(proofs[0]),
]

# Reset epoch cap to 800 at nonce 1, signed by signers 1 and 3
msg_reset = p.spend_msg_digest(0, 800, 1, tag=1)
sig1 = p.wots_sign(seeds[1], msg_reset)
sig3 = p.wots_sign(seeds[3], msg_reset)
reset_new = [*sroot, 750, 800, 0, 2]
reset_args = [
    800,
    1, *p.flatten_proof(sig1), *p.flatten_proof(proofs[1]),
    3, *p.flatten_proof(sig3), *p.flatten_proof(proofs[3]),
]

csv = lambda xs: ",".join(str(x) for x in xs)
brk = lambda xs: "[" + ", ".join(str(x) for x in xs) + "]"
print("\t".join([
    csv(init_st), csv(spend_new), csv(spend_args), csv(dup_full),
    csv(reset_new), csv(reset_args), brk(spend_new), brk(reset_new)
]))
')"

PQ_PUB="$("$IX_CONTRACT" publish "$SCRIPT_DIR/pq_multisig.ix" \
  --prelude blake3 \
  --fn executeSpend:pred:12:1 \
  --fn resetEpoch:pred:12:1 \
  --state-slots 12 \
  --init "$PQ_INIT" \
  --server "$SERVER_URL" \
  --prover "$PROVER")"
PQ_ID="$(printf '%s\n' "$PQ_PUB" | extract_contract_id)"
echo "  published:  $PQ_ID"

"$IX_CONTRACT" import "$PQ_ID" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER" >/dev/null
echo "  imported:   trustless local recompilation + VK check PASS"
check_vk_parity "$PQ_ID" executeSpend resetEpoch

"$IX_CONTRACT" exec "$PQ_ID" executeSpend \
  --new-state "$PQ_SPEND_NEW" --args "$PQ_SPEND_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$PQ_ID" 1 "$PQ_EXP_SPEND"

# Negative control: duplicate signer index (0 == 0)
assert_server_rejects "pq-duplicate-signer" "$PQ_ID" executeSpend \
  "$PQ_DUP_FULL" 1 "$PQ_EXP_SPEND"

"$IX_CONTRACT" exec "$PQ_ID" resetEpoch \
  --new-state "$PQ_RESET_NEW" --args "$PQ_RESET_ARGS" \
  --store "$CLIENT_STORE" --server "$SERVER_URL" --prover "$PROVER"
assert_state "$PQ_ID" 2 "$PQ_EXP_RESET"

# ----------------------------------------------------------------------------
# Final client-store inventory
# ----------------------------------------------------------------------------
section "7. Client Store Summary (all 6 contracts verified & live-tested)"
"$IX_CONTRACT" list --store "$CLIENT_STORE"
echo ""
echo "ALL 6 CERTIFIED IX SMART CONTRACTS PASSED LIVE END-TO-END DEMO!"
