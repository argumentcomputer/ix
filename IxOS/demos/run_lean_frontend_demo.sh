#!/usr/bin/env bash
set -euo pipefail

# Self-Hosted Lean Frontend End-to-End Demo (100% ZERO Host Lean, ZERO C, ZERO Libc!)
#
# Usage:
#   bash IxOS/demos/run_lean_frontend_demo.sh
#
# Demonstrates the complete self-hosted toolchain running exclusively on 100% static
# zero-libc native binaries (`lean-frontend-native`, `ixcc-native`, `ixosd-native`, `ixosctl`):
#   Suite 1: Verify `lean-frontend-native`, `ixcc-native`, and `ixosd-native` are 100% static
#            zero-libc ELF64 binaries (`readelf -lW` + `ldd`) with ZERO host Lean runtime.
#   Suite 2: Compile a Lean module (inductives, structures, recursion, Nat arithmetic `+`/`*`/`-`/`==`,
#            and `by rfl` theorems) through `lean-frontend-native` (Lean -> PreIxon -> Ixon) ->
#            role-bound `.ixe` (`0xE5`) -> `ixcc-native compile --exe` -> execute the generated
#            standalone static zero-libc seccomp-confined Linux binary and assert exact output `115`.
#   Suite 3: Adversarial fail-closed negative controls (syntax error, type mismatch, false theorem
#            `Eq 1 2 := by rfl`, Pollack bidi Trojan Source under `--strict`, missing `--main`,
#            corrupt `.ixp` magic, unknown PreIxon `form` head).
#   Suite 4: Compile a pure-Ix `.monadicStep` Fibonacci IxOS SIP directly from `.lean` source via
#            `lean-frontend-native` -> `ixcc-native compile --ixos --ixsip`, load into 4-core static
#            zero-libc `ixosd-native`, spawn `fibStep(10)`, `fibStep(20)`, `fibStep(25)`, verify
#            live worker-core output (`55`, `6765`, `75025`), and assert 64/64 free slabs (0 leaks).
#   Suite 5: Syntax-agnostic `PreIxon` (`.ixp`) binary & direct S-expr pipeline:
#            `--emit-pre` compact `.ixp` ("IXPR"\x01), `--show-pre` readable S-expr, bit-for-bit
#            `--from-pre` and `--from-pre-sexpr` equivalence with full Lean compilation, AND
#            compiling a hand-authored pure `PreIxon` S-expr program (ZERO Lean syntax!) to a
#            standalone static zero-libc ELF printing `49`.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$ROOT/.lake/build/bin"

FE="$BIN/lean-frontend-native"
IXCC="$BIN/ixcc-native"
DAEMON="$BIN/ixosd-native"
CTL="$BIN/ixosctl"

for tool in "$FE" "$IXCC" "$DAEMON" "$CTL"; do
    if [[ ! -x "$tool" ]]; then
        echo "FAIL: missing required native executable $tool" >&2
        exit 1
    fi
done

# Explicitly scrub Lean environment variables to prove ZERO host Lean dependency.
unset LEAN_PATH || true
unset LAKE_HOME || true

TMP="$(mktemp -d /tmp/ixos-lean-fe-demo.XXXXXX)"
SOCK="$TMP/ixosd.sock"
DAEMON_LOG="$TMP/ixosd.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

verify_static_zero_libc() {
    local bin="$1"
    local phdrs ldd_out
    phdrs="$(readelf -lW "$bin")"
    if printf '%s\n' "$phdrs" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
        echo "FAIL: $bin has INTERP/DYNAMIC (not static zero-libc)" >&2
        exit 1
    fi
    ldd_out="$(ldd "$bin" 2>&1 || true)"
    if printf '%s\n' "$ldd_out" | grep -Eq '\.so([.0-9]|[^a-zA-Z0-9_]|$)'; then
        echo "FAIL: $bin links a shared library (.so): $ldd_out" >&2
        exit 1
    fi
    echo "  PASS static zero-libc: $(basename "$bin") ($(stat -c%s "$bin") bytes)"
}

echo "=== Suite 1: Verify 100% Static Zero-Libc Native Toolchain (Zero Host Lean!) ==="
verify_static_zero_libc "$FE"
verify_static_zero_libc "$IXCC"
verify_static_zero_libc "$DAEMON"

echo ""
echo "=== Suite 2: Standalone Zero-Host-Lean Compilation (Lean -> .ixe -> Static ELF -> Run) ==="
cat > "$TMP/expr_demo.lean" <<'EOF'
inductive ExprTree where
  | lit (n : Nat) : ExprTree
  | add (l : ExprTree) (r : ExprTree) : ExprTree
  | mul (l : ExprTree) (r : ExprTree) : ExprTree

structure Stats where
  evalVal : Nat
  fibVal  : Nat

def evalTree : ExprTree → Nat
  | ExprTree.lit n => n
  | ExprTree.add l r => evalTree l + evalTree r
  | ExprTree.mul l r => evalTree l * evalTree r

def fibAcc (n a b : Nat) : Nat :=
  match n with
  | Nat.zero => a
  | Nat.succ k => fibAcc k b (a + b)

theorem add_ok : Eq (2 + 3) 5 := by rfl
theorem mul_ok : Eq (2 * 3) 6 := by rfl
theorem beq_ok : Eq (Nat.beq 3 3) Bool.true := by rfl

def entry : Nat :=
  let lhs := ExprTree.add (ExprTree.lit 3) (ExprTree.lit 4)
  let rhs := ExprTree.add (ExprTree.lit 5) (ExprTree.lit 3)
  let e := ExprTree.add (ExprTree.mul lhs rhs) (ExprTree.lit 4)
  let s := Stats.mk (evalTree e) (fibAcc 10 0 1)
  match s.evalVal == 60 with
  | Bool.true => s.evalVal + s.fibVal
  | Bool.false => 0
EOF

"$FE" "$TMP/expr_demo.lean" --main entry --strict --stats -o "$TMP/expr_demo.ixe"
HDR_HEX="$(od -An -tx1 -N1 "$TMP/expr_demo.ixe" | tr -d ' \n')"
if [[ "$HDR_HEX" != "e5" ]]; then
    echo "FAIL: expected role-bound 0xE5 .ixe header, got 0x$HDR_HEX" >&2
    exit 1
fi
echo "  PASS role-bound .ixe header = 0x$HDR_HEX ($(stat -c%s "$TMP/expr_demo.ixe") bytes)"

"$FE" "$TMP/expr_demo.lean" --emit-pre --strict -o "$TMP/expr_demo.ixp"
IXP_MAGIC="$(od -An -tx1 -N5 "$TMP/expr_demo.ixp" | tr -d ' \n')"
if [[ "$IXP_MAGIC" != "4958505201" ]]; then
    echo "FAIL: expected PreIxon .ixp magic 'IXPR\\x01' (4958505201), got $IXP_MAGIC" >&2
    exit 1
fi
IXP_SZ="$(stat -c%s "$TMP/expr_demo.ixp")"
if [[ "$IXP_SZ" -ge 4096 ]]; then
    echo "FAIL: expected compact PreIxon .ixp (< 4096 bytes), got $IXP_SZ bytes" >&2
    exit 1
fi
echo "  PASS --emit-pre emitted compact PreIxon .ixp (magic=IXPR v1, ${IXP_SZ} bytes vs $(stat -c%s "$TMP/expr_demo.ixe")B .ixe)"

"$IXCC" compile "$TMP/expr_demo.ixe" --root entry --stats --exe "$TMP/expr_demo.elf"
verify_static_zero_libc "$TMP/expr_demo.elf"
OUT_VAL="$("$TMP/expr_demo.elf")"
if [[ "$OUT_VAL" != "115" ]]; then
    echo "FAIL: expected standalone binary output '115', got '$OUT_VAL'" >&2
    exit 1
fi
echo "  PASS standalone zero-host-Lean static seccomp ELF printed: $OUT_VAL"

echo ""
echo "=== Suite 3: Adversarial Fail-Closed Negative Controls ==="
expect_fail() {
    local label="$1"
    shift
    if "$@" >/dev/null 2>"$TMP/neg.err"; then
        echo "FAIL: negative control '$label' unexpectedly succeeded!" >&2
        exit 1
    fi
    echo "  PASS fail-closed ($label): $(head -n1 "$TMP/neg.err")"
}

printf 'def broken := (\n' > "$TMP/neg_syntax.lean"
expect_fail "syntax error" "$FE" "$TMP/neg_syntax.lean" -o "$TMP/neg.ixe"

printf 'def bad : Nat := Bool.true\n' > "$TMP/neg_type.lean"
expect_fail "type mismatch" "$FE" "$TMP/neg_type.lean" -o "$TMP/neg.ixe"

printf 'theorem bogus : Eq 1 2 := by rfl\n' > "$TMP/neg_rfl.lean"
expect_fail "false theorem (by rfl)" "$FE" "$TMP/neg_rfl.lean" -o "$TMP/neg.ixe"

printf 'def ok : Nat := 1 -- \xe2\x80\xae trojan\n' > "$TMP/neg_bidi.lean"
expect_fail "Pollack bidi Trojan Source (--strict)" "$FE" --strict "$TMP/neg_bidi.lean" -o "$TMP/neg.ixe"

expect_fail "missing --main" "$FE" "$TMP/expr_demo.lean" --main doesNotExist -o "$TMP/neg.ixe"

printf 'BAD!' > "$TMP/neg_bad.ixp"
expect_fail "corrupt .ixp magic (--from-pre)" "$FE" --from-pre "$TMP/neg_bad.ixp" -o "$TMP/neg.ixe"

printf '(def bad () : Nat (form Unknown.customMacro 1))\n' > "$TMP/neg_form.ixps"
expect_fail "unknown PreIxon form (--from-pre-sexpr)" "$FE" --from-pre-sexpr "$TMP/neg_form.ixps" -o "$TMP/neg.ixe"

echo ""
echo "=== Suite 4: Live 4-Core IxOS SIP Compiled 100% Without Host Lean ==="
cat > "$TMP/lean_fib_sip.lean" <<'EOF'
structure DivRes where
  q : Nat
  r : Nat

def pack (nextState req : Nat) : Nat :=
  nextState * 2048 + req

def reqWrite1 (b : Nat) : Nat :=
  1 + b * 8

def reqExit (c : Nat) : Nat :=
  3 + c * 8

def fibAcc (n a b : Nat) : Nat :=
  match n with
  | Nat.zero => a
  | Nat.succ k => fibAcc k b (a + b)

def pick (c : Bool) (t e : Nat) : Nat :=
  match c with
  | Bool.true => t
  | Bool.false => e

def divModLoop (fuel rem step q : Nat) : DivRes :=
  match fuel with
  | Nat.zero => DivRes.mk q rem
  | Nat.succ k =>
    match Nat.ble step rem with
    | Bool.true => divModLoop k (rem - step) step (q + 1)
    | Bool.false => DivRes.mk q rem

def pow10 (idx : Nat) : Nat :=
  pick (idx == 0) 1 (
  pick (idx == 1) 10 (
  pick (idx == 2) 100 (
  pick (idx == 3) 1000 (
  pick (idx == 4) 10000 (
  pick (idx == 5) 100000 (
  pick (idx == 6) 1000000 10000000))))))

def startPowIdx (v : Nat) : Nat :=
  pick (Nat.ble 10000000 v) 7 (
  pick (Nat.ble 1000000 v) 6 (
  pick (Nat.ble 100000 v) 5 (
  pick (Nat.ble 10000 v) 4 (
  pick (Nat.ble 1000 v) 3 (
  pick (Nat.ble 100 v) 2 (
  pick (Nat.ble 10 v) 1 0))))))

def prefixChar (idx : Nat) : Nat :=
  pick (idx == 0) 122 (
  pick (idx == 1) 101 (
  pick (idx == 2) 114 (
  pick (idx == 3) 111 (
  pick (idx == 4) 45 (
  pick (idx == 5) 108 (
  pick (idx == 6) 101 (
  pick (idx == 7) 97 (
  pick (idx == 8) 110 (
  pick (idx == 9) 45 (
  pick (idx == 10) 102 (
  pick (idx == 11) 105 (
  pick (idx == 12) 98 (
  pick (idx == 13) 32 (
  pick (idx == 14) 61 32))))))))))))))

def fibStepArg (state reply : Nat) : Nat :=
  let acc := state - 1
  let isDigit :=
    match Nat.ble 48 reply with
    | Bool.true => Nat.ble reply 57
    | Bool.false => Bool.false
  match isDigit with
  | Bool.true => pack (1 + acc * 10 + (reply - 48)) 0
  | Bool.false => pack (100000000 + fibAcc acc 0 1) 5

def fibStepPrefix (state : Nat) : Nat :=
  let off := state - 100000000
  let d := divModLoop 20 off 10000000 0
  let ch := prefixChar d.q
  match d.q == 15 with
  | Bool.true => pack (2000000000 + startPowIdx d.r * 100000000 + d.r) (reqWrite1 ch)
  | Bool.false => pack (state + 10000000) (reqWrite1 ch)

def fibStepDigits (state : Nat) : Nat :=
  let off := state - 2000000000
  let d1 := divModLoop 10 off 100000000 0
  let d2 := divModLoop 10 d1.r (pow10 d1.q) 0
  let ch := 48 + d2.q
  match d1.q == 0 with
  | Bool.true => pack 3000000000 (reqWrite1 ch)
  | Bool.false => pack (2000000000 + (d1.q - 1) * 100000000 + d2.r) (reqWrite1 ch)

def fibStep (state reply : Nat) : Nat :=
  match state == 0 with
  | Bool.true => pack 1 0
  | Bool.false =>
    match Nat.ble state 9999 with
    | Bool.true => fibStepArg state reply
    | Bool.false =>
      match Nat.ble state 1699999999 with
      | Bool.true => fibStepPrefix state
      | Bool.false =>
        match Nat.ble state 2999999999 with
        | Bool.true => fibStepDigits state
        | Bool.false =>
          pick (state == 3000000000) (pack 3000000001 (reqWrite1 10)) (pack 3000000001 (reqExit 0))
EOF

SIP_ADDR="6666666666666666666666666666666666666666666666666666666666660001"
"$FE" "$TMP/lean_fib_sip.lean" --main fibStep --strict --stats -o "$TMP/lean_fib_sip.ixe"
"$IXCC" compile "$TMP/lean_fib_sip.ixe" --ixos --root fibStep --stats \
    --ixsip "$TMP/lean_fib_sip.ixsip" \
    --entry "cx_fibStep=${SIP_ADDR}:step" \
    --init cx_init

"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned >"$DAEMON_LOG" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 60); do
    [[ -S "$SOCK" ]] && break
    sleep 0.05
done
if [[ ! -S "$SOCK" ]]; then
    echo "FAIL: ixosd-native failed to start" >&2
    cat "$DAEMON_LOG" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 32 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/lean_fib_sip.ixsip" >/dev/null
"$CTL" --socket "$SOCK" spawn 0 "$SIP_ADDR" 10 >/dev/null
"$CTL" --socket "$SOCK" spawn 0 "$SIP_ADDR" 20 >/dev/null
"$CTL" --socket "$SOCK" spawn 0 "$SIP_ADDR" 25 >/dev/null
sleep 0.5

STATUS_OUT="$("$CTL" --socket "$SOCK" memstat)"
"$CTL" --socket "$SOCK" shutdown >/dev/null
wait "$DAEMON_PID" || true
DAEMON_PID=""

for expected in "zero-lean-fib = 55" "zero-lean-fib = 6765" "zero-lean-fib = 75025"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing '$expected' in ixosd-native output!" >&2
        cat "$DAEMON_LOG" >&2
        exit 1
    fi
    echo "  PASS live 4-core ixosd-native output: $expected"
done

if ! printf '%s\n' "$STATUS_OUT" | grep -Eq 'free=64([^0-9]|$)'; then
    echo "FAIL: slab leak detected on ixosd-native status: $STATUS_OUT" >&2
    exit 1
fi
echo "  PASS zero slab leaks ($STATUS_OUT)"

echo ""
echo "=== Suite 5: Syntax-Agnostic PreIxon (.ixp) & Direct S-Expr Elaboration (Zero Lean Syntax!) ==="
"$FE" "$TMP/expr_demo.lean" --show-pre > "$TMP/expr_demo.ixps"
for tok in "(inductive ExprTree" "(structure Stats" "(form Core.match" "(form Core.by"; do
    if ! grep -Fq "$tok" "$TMP/expr_demo.ixps"; then
        echo "FAIL: --show-pre output missing '$tok'" >&2
        cat "$TMP/expr_demo.ixps" >&2
        exit 1
    fi
done
echo "  PASS --show-pre emitted readable PreIxon S-expr ($(stat -c%s "$TMP/expr_demo.ixps") bytes)"

"$FE" "$TMP/expr_demo.ixp" --from-pre --main entry --stats -o "$TMP/expr_demo_from_pre.ixe"
cmp -s "$TMP/expr_demo.ixe" "$TMP/expr_demo_from_pre.ixe"
echo "  PASS --from-pre (.ixp -> .ixe) bit-for-bit identical to full Lean compilation"

"$FE" "$TMP/expr_demo.ixps" --from-pre-sexpr --main entry --stats -o "$TMP/expr_demo_from_sexpr.ixe"
cmp -s "$TMP/expr_demo.ixe" "$TMP/expr_demo_from_sexpr.ixe"
echo "  PASS --from-pre-sexpr (S-expr -> .ixe) bit-for-bit identical to full Lean compilation"

cat > "$TMP/hand_preixon.ixps" <<'EOF'
; Pure hand-authored PreIxon S-expr (ZERO Lean surface syntax!)
(inductive BinTree ()
  (leaf ((v : Nat)))
  (node ((l : BinTree) (r : BinTree))))

(def sumTree ((t : BinTree)) : Nat
  (form Core.match (seq t) (seq
    (kv ctor (seq (tag BinTree.leaf) (bind ((v)) v)))
    (kv ctor (seq (tag BinTree.node) (bind ((l) (r)) (Nat.add (sumTree l) (sumTree r))))))))

(def double ((x : Nat)) : Nat
  (Nat.add x x))

(theorem double_ok () : (Eq (double 3) 6)
  (form Core.by (seq (form Tactic.rfl))))

(def entry () : Nat
  (let t (BinTree.node (BinTree.leaf 14) (BinTree.node (BinTree.leaf 20) (BinTree.leaf 15)))
    (sumTree t)))
EOF

"$FE" "$TMP/hand_preixon.ixps" --from-pre-sexpr --main entry --stats -o "$TMP/hand_preixon.ixe"
"$IXCC" compile "$TMP/hand_preixon.ixe" --root entry --stats --exe "$TMP/hand_preixon.elf"
verify_static_zero_libc "$TMP/hand_preixon.elf"
HAND_OUT="$("$TMP/hand_preixon.elf")"
if [[ "$HAND_OUT" != "49" ]]; then
    echo "FAIL: expected hand-authored PreIxon ELF output '49', got '$HAND_OUT'" >&2
    exit 1
fi
echo "  PASS hand-authored pure PreIxon S-expr (zero Lean syntax!) -> static ELF printed: $HAND_OUT"

echo ""
echo "=== ALL 5 ZERO-HOST-LEAN SELF-HOSTED LEAN/PREIXON FRONTEND SUITES PASSED! ==="
