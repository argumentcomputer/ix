#!/usr/bin/env bash
set -euo pipefail

# Real Zero-Copy Lean-to-Lean Typed Heap Object Sharing Demo (`run_lean_typed_obj_demo.sh`)
#
# Proves IxOS's core thesis live on 4 CPU cores with ZERO serialization and ZERO byte streams:
#   1. `ExprProducer.lean` (`ProdMod.Expr`: lit | add | mul) and `ExprConsumer.lean`
#      (`ConsMod.Arith`: num | plus | times) are compiled COMPLETELY SEPARATELY via
#      `ix` -> replay-verified `ixcc` -> `ixos-compile pack` (ZERO C compiler in any Lean SIP!).
#   2. Their α-invariant 256-bit Ixon v5 type hashes match BIT-FOR-BIT, while adversarial
#      `BadConsumer.lean` (`BadMod.BadExpr`: lit | neg) produces a DIFFERENT 256-bit hash.
#   3. Inside 4-core `ixosd`:
#      - `ProdMod.buildExpr(5)` allocates a real Lean `Expr` tree, seals every reachable cell's
#        RC header to `INT32_MIN` (`0x80000000`), and freezes the slab hardware `PROT_READ` (`PF_R`).
#      - `BadMod.evalBad` is REJECTED fail-closed by verified `MonitorState.step (.spawnEntry ...)`.
#      - `ConsMod.evalArith` AND `ConsMod.doubleArith` run CONCURRENTLY on sibling cores reading
#        the EXACT SAME `PF_R` frozen Lean pointer with zero writes, zero faults, and zero copies.
#      - `ProdMod.buildExpr(5)` -> `OWNED` (`!` unique) -> `ConsMod.doubleArith` executes genuine
#        ZERO-ALLOCATION Perceus FBIP in-place mutation (`out_ptr == in_ptr`, `bump_delta == 0B`)!

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$ROOT/.lake/build/bin/ixos-compile"
DAEMON="${IXOSD_BIN:-$ROOT/.lake/build/bin/ixosd}"
CTL="$ROOT/.lake/build/bin/ixosctl"

if [[ ! -x "$IX" ]]; then
    echo "error: missing $IX (build with: nix develop --command lake build ix)" >&2
    exit 1
fi
if [[ ! -x "$IXCC" ]]; then
    echo "error: missing $IXCC (build with: nix develop --command lake -d IxCC build ixcc)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-lean-typed-obj.XXXXXX)"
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

extract_root_hex() {
    tr -d '\n\r ' < "$1" | sed -n 's/.*"root":"\([0-9a-f]\{64\}\)[0-9a-f]*".*/\1/p' | head -n 1
}

echo "=== 1. Compute live α-invariant 256-bit Ixon v5 type hashes (3 separate Lean files!) ==="
"$IX" compile --no-build --consts ProdMod.Expr --no-equations \
    --out "$TMP/ty_prod.ixe" --report "$TMP/ty_prod.json" "$ROOT/demos/ExprProducer.lean" >/dev/null
"$IX" compile --no-build --consts ConsMod.Arith --no-equations \
    --out "$TMP/ty_cons.ixe" --report "$TMP/ty_cons.json" "$ROOT/demos/ExprConsumer.lean" >/dev/null
"$IX" compile --no-build --consts BadMod.BadExpr --no-equations \
    --out "$TMP/ty_bad.ixe" --report "$TMP/ty_bad.json" "$ROOT/demos/BadConsumer.lean" >/dev/null

PROD_TYPE="$(extract_root_hex "$TMP/ty_prod.json")"
CONS_TYPE="$(extract_root_hex "$TMP/ty_cons.json")"
BAD_TYPE="$(extract_root_hex "$TMP/ty_bad.json")"

echo "  ProdMod.Expr   (lit|add|mul)   Ixon hash = $PROD_TYPE"
echo "  ConsMod.Arith  (num|plus|times) Ixon hash = $CONS_TYPE"
echo "  BadMod.BadExpr (lit|neg)        Ixon hash = $BAD_TYPE"

if [[ -z "$PROD_TYPE" || "$PROD_TYPE" != "$CONS_TYPE" ]]; then
    echo "FAIL: α-equivalent ProdMod.Expr and ConsMod.Arith hashes did not match!"
    exit 1
fi
if [[ -z "$BAD_TYPE" || "$BAD_TYPE" == "$PROD_TYPE" ]]; then
    echo "FAIL: BadMod.BadExpr hash collided with ProdMod.Expr!"
    exit 1
fi
echo "  OK: ProdMod.Expr == ConsMod.Arith (α-invariant!), BadMod.BadExpr != ProdMod.Expr!"

echo ""
echo "=== 2. Compile 3 separate Lean files -> Ixon (.ixe) -> Replay-Verified IxCC (.o) ==="
"$IX" compile --no-build --consts ProdMod.buildExpr --equations \
    --out "$TMP/expr_prod.ixe" "$ROOT/demos/ExprProducer.lean" >/dev/null
"$IX" compile --no-build --consts ConsMod.evalArith,ConsMod.doubleArith --equations \
    --out "$TMP/expr_cons.ixe" "$ROOT/demos/ExprConsumer.lean" >/dev/null
"$IX" compile --no-build --consts BadMod.evalBad --equations \
    --out "$TMP/expr_bad.ixe" "$ROOT/demos/BadConsumer.lean" >/dev/null

"$IXCC" compile "$TMP/expr_prod.ixe" --root ProdMod.buildExpr \
    --replay-only --emit-cert "$TMP/build.cert" -o "$TMP/build_expr.o" --stats
"$IXCC" compile "$TMP/expr_cons.ixe" --root ConsMod.evalArith \
    --replay-only --emit-cert "$TMP/eval.cert" -o "$TMP/eval_arith.o" --stats
"$IXCC" compile "$TMP/expr_cons.ixe" --root ConsMod.doubleArith \
    --replay-only --emit-cert "$TMP/double.cert" -o "$TMP/double_arith.o" --stats
"$IXCC" compile "$TMP/expr_bad.ixe" --root BadMod.evalBad \
    --replay-only --emit-cert "$TMP/bad.cert" -o "$TMP/eval_bad.o" --stats

NAT_TYPE="000000000000a001000000000000000000000000000000000000000000000001"
BUILD_EXPR_ADDR="7777777777777777777777777777777777777777777777777777777777770001"
EVAL_FROZEN_ADDR="7777777777777777777777777777777777777777777777777777777777770002"
DOUBLE_FROZEN_ADDR="7777777777777777777777777777777777777777777777777777777777770003"
DOUBLE_OWNED_ADDR="7777777777777777777777777777777777777777777777777777777777770004"
EVAL_OWNED_ADDR="7777777777777777777777777777777777777777777777777777777777770005"
BAD_EVAL_ADDR="7777777777777777777777777777777777777777777777777777777777770006"
DRIVER_ADDR="77777777777777777777777777777777777777777777777777777777777700ff"

echo ""
echo "=== 3. Pack pure-Lean .placed roots into validated .ixsip images (EntryKind.pure!) ==="
"$PACK" pack "$TMP/build_expr.o" -o "$TMP/build_expr.ixsip" --init cx_init \
    --entry "cx_ProdMod_buildExpr.placed=$BUILD_EXPR_ADDR:pure" \
    --param "word:$NAT_TYPE" --param "chan-send:$PROD_TYPE" --ret "$PROD_TYPE"

"$PACK" pack "$TMP/eval_arith.o" -o "$TMP/eval_arith.ixsip" --init cx_init \
    --entry "cx_ConsMod_evalArith.placed=$EVAL_FROZEN_ADDR:pure" \
    --param "frozen:$CONS_TYPE" --param "chan-send:$NAT_TYPE" --ret "$NAT_TYPE" \
    --entry "cx_ConsMod_evalArith.placed=$EVAL_OWNED_ADDR:pure" \
    --param "owned:$CONS_TYPE" --param "chan-send:$NAT_TYPE" --ret "$NAT_TYPE"

"$PACK" pack "$TMP/double_arith.o" -o "$TMP/double_arith.ixsip" --init cx_init \
    --entry "cx_ConsMod_doubleArith.placed=$DOUBLE_FROZEN_ADDR:pure" \
    --param "frozen:$CONS_TYPE" --param "chan-send:$CONS_TYPE" --ret "$CONS_TYPE" \
    --entry "cx_ConsMod_doubleArith.placed=$DOUBLE_OWNED_ADDR:pure" \
    --param "owned:$CONS_TYPE" --param "chan-send:$CONS_TYPE" --ret "$CONS_TYPE"

"$PACK" pack "$TMP/eval_bad.o" -o "$TMP/eval_bad.ixsip" --init cx_init \
    --entry "cx_BadMod_evalBad.placed=$BAD_EVAL_ADDR:pure" \
    --param "frozen:$BAD_TYPE" --param "chan-send:$NAT_TYPE" --ret "$NAT_TYPE"

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE -I $ROOT/tender"
cc -c $CFLAGS \
    -DEXPR_W0="0x${PROD_TYPE:0:16}ULL"  -DEXPR_W1="0x${PROD_TYPE:16:16}ULL" \
    -DEXPR_W2="0x${PROD_TYPE:32:16}ULL" -DEXPR_W3="0x${PROD_TYPE:48:16}ULL" \
    -DBAD_W0="0x${BAD_TYPE:0:16}ULL"    -DBAD_W1="0x${BAD_TYPE:16:16}ULL" \
    -DBAD_W2="0x${BAD_TYPE:32:16}ULL"   -DBAD_W3="0x${BAD_TYPE:48:16}ULL" \
    "$ROOT/demos/typed_obj_driver_sip.c" -o "$TMP/driver.o"
"$PACK" pack "$TMP/driver.o" -o "$TMP/driver.ixsip" \
    --entry "driver_main=$DRIVER_ADDR:monadic" >/dev/null

echo ""
echo "=== 4. Execute live zero-copy Lean-to-Lean FROZEN + OWNED FBIP across 4 CPU cores ==="
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done

"$CTL" --socket "$SOCK" account 1000 32 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/build_expr.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/eval_arith.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/double_arith.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/eval_bad.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/driver.ixsip" >/dev/null

"$CTL" --socket "$SOCK" spawn 0 "$DRIVER_ADDR" 0 0 >/dev/null
sleep 0.4

echo ""
echo "=== 5. Final PS, output assertions & MEMSTAT (asserting 0 leaked slabs!) ==="
"$CTL" --socket "$SOCK" ps
MEM=$("$CTL" --socket "$SOCK" memstat)
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected all 64 slabs reclaimed with 0 leaks! Got: $MEM"
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

for expected in \
    "1. ProdMod.buildExpr(5) -> FROZEN (PF_R) Lean Expr ptr=" \
    "2. Adversarial BadMod.evalBad rejected fail-closed" \
    ") = 89 (zero-copy PF_R!)" \
    "3b. ConsMod.evalArith(doubleArith FROZEN ptr=" \
    ") = 2954" \
    "bump_delta=0B (FBIP IN-PLACE!)" \
    "4b. ConsMod.evalArith(OWNED FBIP ptr="; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected typed-object output: $expected"
        exit 1
    fi
done

echo "=== ZERO-COPY LEAN-TO-LEAN TYPED OBJECT SHARING + PERCEUS FBIP DEMO PASSED ==="
