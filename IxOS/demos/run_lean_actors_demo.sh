#!/usr/bin/env bash
set -euo pipefail

# 100% Zero-C Persistent-Heap Pure-Lean Typed Actors & FBIP Demo (`run_lean_actors_demo.sh`)
#
# ZERO C compiler calls anywhere! Compiles FIVE completely separate pure-Lean files via
# `ix` -> replay-verified `ixcc` -> `ixos-compile pack` -> 4-core `ixosd`:
#   1. `ExprProducer.lean`      (`ProdMod.buildExpr`    : `.pure`)
#   2. `ExprConsumer.lean`      (`ConsMod.evalArith`, `ConsMod.doubleArith` : `.pure`)
#   3. `BadConsumer.lean`       (`BadMod.evalBad`       : `.pure`, adversarial type mismatch)
#   4. `AstCacheService.lean`   (`CacheMod.cacheStep`   : `.actor`, persistent heap holding live
#                                cached `PF_R` AST across requests & replying with `CacheReply`!)
#   5. `TypedOrchestrator.lean` (`OrchMod.orchStep`     : `.actor`, persistent heap driving all
#                                `.pure` calls, adversarial checks, Perceus FBIP `bump_delta=0B`
#                                verification, and bidirectional zero-copy typed IPC with `Cache`!)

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

TMP="$(mktemp -d /tmp/ixos-lean-actors.XXXXXX)"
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

echo "=== 1. Verify α-invariant 256-bit Ixon v5 type hashes across 5 separate Lean files! ==="
"$IX" compile --no-build --consts ProdMod.Expr --no-equations \
    --out "$TMP/ty_expr.ixe" --report "$TMP/ty_expr.json" "$ROOT/demos/ExprProducer.lean" >/dev/null
"$IX" compile --no-build --consts ConsMod.Arith --no-equations \
    --out "$TMP/ty_arith.ixe" --report "$TMP/ty_arith.json" "$ROOT/demos/ExprConsumer.lean" >/dev/null
"$IX" compile --no-build --consts CacheMod.ConsArith --no-equations \
    --out "$TMP/ty_carith.ixe" --report "$TMP/ty_carith.json" "$ROOT/demos/AstCacheService.lean" >/dev/null
"$IX" compile --no-build --consts OrchMod.OrchExpr --no-equations \
    --out "$TMP/ty_oexpr.ixe" --report "$TMP/ty_oexpr.json" "$ROOT/demos/TypedOrchestrator.lean" >/dev/null
"$IX" compile --no-build --consts CacheMod.CacheReply --no-equations \
    --out "$TMP/ty_creply.ixe" --report "$TMP/ty_creply.json" "$ROOT/demos/AstCacheService.lean" >/dev/null
"$IX" compile --no-build --consts OrchMod.OrchReply --no-equations \
    --out "$TMP/ty_oreply.ixe" --report "$TMP/ty_oreply.json" "$ROOT/demos/TypedOrchestrator.lean" >/dev/null
"$IX" compile --no-build --consts BadMod.BadExpr --no-equations \
    --out "$TMP/ty_bad.ixe" --report "$TMP/ty_bad.json" "$ROOT/demos/BadConsumer.lean" >/dev/null

EXPR_TYPE="$(extract_root_hex "$TMP/ty_expr.json")"
ARITH_TYPE="$(extract_root_hex "$TMP/ty_arith.json")"
CARITH_TYPE="$(extract_root_hex "$TMP/ty_carith.json")"
OEXPR_TYPE="$(extract_root_hex "$TMP/ty_oexpr.json")"
CREPLY_TYPE="$(extract_root_hex "$TMP/ty_creply.json")"
OREPLY_TYPE="$(extract_root_hex "$TMP/ty_oreply.json")"
BAD_TYPE="$(extract_root_hex "$TMP/ty_bad.json")"

echo "  Expr / Arith / ConsArith / OrchExpr = $EXPR_TYPE"
echo "  CacheReply / OrchReply              = $CREPLY_TYPE"
echo "  BadMod.BadExpr (adversarial)        = $BAD_TYPE"

if [[ "$EXPR_TYPE" != "$ARITH_TYPE" || "$EXPR_TYPE" != "$CARITH_TYPE" || "$EXPR_TYPE" != "$OEXPR_TYPE" ]]; then
    echo "FAIL: α-equivalent AST types did not share the same 256-bit Ixon hash!"
    exit 1
fi
if [[ "$CREPLY_TYPE" != "$OREPLY_TYPE" ]]; then
    echo "FAIL: α-equivalent CacheReply / OrchReply did not share the same 256-bit Ixon hash!"
    exit 1
fi
if [[ "$BAD_TYPE" == "$EXPR_TYPE" ]]; then
    echo "FAIL: BadMod.BadExpr collided with Expr!"
    exit 1
fi
echo "  OK: All 4 AST definitions & both Reply definitions match α-invariantly (0 collisions)!"

echo ""
echo "=== 2. Compile ALL 5 Lean files -> Ixon (.ixe) -> Replay-Verified IxCC (.o) (ZERO C!) ==="
"$IX" compile --no-build --consts ProdMod.buildExpr --equations \
    --out "$TMP/prod.ixe" "$ROOT/demos/ExprProducer.lean" >/dev/null
"$IX" compile --no-build --consts ConsMod.evalArith,ConsMod.doubleArith --equations \
    --out "$TMP/cons.ixe" "$ROOT/demos/ExprConsumer.lean" >/dev/null
"$IX" compile --no-build --consts BadMod.evalBad --equations \
    --out "$TMP/bad.ixe" "$ROOT/demos/BadConsumer.lean" >/dev/null
"$IX" compile --no-build --consts CacheMod.cacheStep --equations \
    --out "$TMP/cache.ixe" "$ROOT/demos/AstCacheService.lean" >/dev/null
"$IX" compile --no-build --consts OrchMod.orchStep --equations \
    --out "$TMP/orch.ixe" "$ROOT/demos/TypedOrchestrator.lean" >/dev/null

"$IXCC" compile "$TMP/prod.ixe"  --root ProdMod.buildExpr    --replay-only --emit-cert "$TMP/c1.cert" -o "$TMP/build_expr.o"   --stats
"$IXCC" compile "$TMP/cons.ixe"  --root ConsMod.evalArith    --replay-only --emit-cert "$TMP/c2.cert" -o "$TMP/eval_arith.o"   --stats
"$IXCC" compile "$TMP/cons.ixe"  --root ConsMod.doubleArith  --replay-only --emit-cert "$TMP/c3.cert" -o "$TMP/double_arith.o" --stats
"$IXCC" compile "$TMP/bad.ixe"   --root BadMod.evalBad       --replay-only --emit-cert "$TMP/c4.cert" -o "$TMP/eval_bad.o"     --stats
"$IXCC" compile "$TMP/cache.ixe" --root CacheMod.cacheStep   --replay-only --emit-cert "$TMP/c5.cert" -o "$TMP/cache_actor.o"  --stats
"$IXCC" compile "$TMP/orch.ixe"  --root OrchMod.orchStep     --replay-only --emit-cert "$TMP/c6.cert" -o "$TMP/orch_actor.o"   --stats

NAT_TYPE="000000000000a001000000000000000000000000000000000000000000000001"
BUILD_ADDR="8888888888888888888888888888888888888888888888888888888888880001"
EVAL_FROZEN_ADDR="8888888888888888888888888888888888888888888888888888888888880002"
DOUBLE_FROZEN_ADDR="8888888888888888888888888888888888888888888888888888888888880003"
DOUBLE_OWNED_ADDR="8888888888888888888888888888888888888888888888888888888888880004"
BAD_EVAL_ADDR="8888888888888888888888888888888888888888888888888888888888880005"
CACHE_ACTOR_ADDR="8888888888888888888888888888888888888888888888888888888888880010"
ORCH_ACTOR_ADDR="8888888888888888888888888888888888888888888888888888888888880011"

echo ""
echo "=== 3. Pack ALL 6 pure-Lean roots into validated .ixsip binaries (:pure & :actor) ==="
"$PACK" pack "$TMP/build_expr.o" -o "$TMP/build_expr.ixsip" --init cx_init \
    --entry "cx_ProdMod_buildExpr.placed=$BUILD_ADDR:pure" \
    --param "word:$NAT_TYPE" --param "chan-send:$EXPR_TYPE" --ret "$EXPR_TYPE"

"$PACK" pack "$TMP/eval_arith.o" -o "$TMP/eval_arith.ixsip" --init cx_init \
    --entry "cx_ConsMod_evalArith.placed=$EVAL_FROZEN_ADDR:pure" \
    --param "frozen:$EXPR_TYPE" --param "chan-send:$NAT_TYPE" --ret "$NAT_TYPE"

"$PACK" pack "$TMP/double_arith.o" -o "$TMP/double_arith.ixsip" --init cx_init \
    --entry "cx_ConsMod_doubleArith.placed=$DOUBLE_FROZEN_ADDR:pure" \
    --param "frozen:$EXPR_TYPE" --param "chan-send:$EXPR_TYPE" --ret "$EXPR_TYPE" \
    --entry "cx_ConsMod_doubleArith.placed=$DOUBLE_OWNED_ADDR:pure" \
    --param "owned:$EXPR_TYPE" --param "chan-send:$EXPR_TYPE" --ret "$EXPR_TYPE"

"$PACK" pack "$TMP/eval_bad.o" -o "$TMP/eval_bad.ixsip" --init cx_init \
    --entry "cx_BadMod_evalBad.placed=$BAD_EVAL_ADDR:pure" \
    --param "frozen:$BAD_TYPE" --param "chan-send:$NAT_TYPE" --ret "$NAT_TYPE"

"$PACK" pack "$TMP/cache_actor.o" -o "$TMP/cache_actor.ixsip" --init cx_init \
    --entry "cx_CacheMod_cacheStep.placed=$CACHE_ACTOR_ADDR:actor"

"$PACK" pack "$TMP/orch_actor.o" -o "$TMP/orch_actor.ixsip" --init cx_init \
    --entry "cx_OrchMod_orchStep.placed=$ORCH_ACTOR_ADDR:actor"

echo ""
echo "=== 4. Execute 100% pure-Lean Orchestrator <-> AstCacheService + .pure SIPs on 4 cores ==="
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done

"$CTL" --socket "$SOCK" account 1000 32 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/build_expr.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/eval_arith.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/double_arith.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/eval_bad.ixsip"     >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/cache_actor.ixsip"  >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/orch_actor.ixsip"   >/dev/null

# Spawn pure-Lean Orchestrator <-> pure-Lean persistent-heap AstCacheService with explicit call slots!
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$ORCH_ACTOR_ADDR" "$CACHE_ACTOR_ADDR" "$EXPR_TYPE" "$CREPLY_TYPE" 8 \
    "slot=$BUILD_ADDR:$NAT_TYPE:$EXPR_TYPE" \
    "slot=$EVAL_FROZEN_ADDR:$EXPR_TYPE:$NAT_TYPE" \
    "slot=$DOUBLE_FROZEN_ADDR:$EXPR_TYPE:$EXPR_TYPE" \
    "slot=$DOUBLE_OWNED_ADDR:$EXPR_TYPE:$EXPR_TYPE" \
    "slot=$BAD_EVAL_ADDR:$BAD_TYPE:$NAT_TYPE"
sleep 0.5

echo ""
echo "=== 5. Final PS, assertions & MEMSTAT (asserting 0 leaked slabs!) ==="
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
    "actor-log tag=101 v0=1 v1=0" \
    "actor-log tag=102 v0=89 v1=0" \
    "actor-log tag=103 v0=1 v1=89" \
    "actor-log tag=104 v0=1 v1=0" \
    "actor-log tag=105 v0=2954 v1=3043"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected pure-Lean actor output: $expected"
        exit 1
    fi
done

echo "=== 100% ZERO-C PERSISTENT-HEAP LEAN ACTORS + FBIP DEMO PASSED ==="
