import IxCCAiur.TypedLower
import IxCCAiur.TypedGadgets
import IxCC.Src.Table.Guess
import IxCC.Fir.Semantics

/-! # Phase 2.2d Tier-2 `guess f c θ [θc]` Lowering (`IxCCAiur.GuessLower`)

Rewrites validated Tier-2 `guess` subjects `f` (`Src.Program.table.guess`) in a
`TypedLower.LoweredProgram` into isolated, non-inlined verify-a-hint wrappers:

```aiur
fn f<fid>(p0: T0, ..., pk-1: Tk-1) -> R {
  let g_y: R = hint("ixcc.guess.f<fid>", (p0, ..., pk-1));
  let _ = <shapeCheck g_y>;           // U4: canonical bounds on raw advice!
  let g_ok = f<cid>(p0, ..., pk-1, g_y);
  assert_eq!(g_ok, <boolTrue>);
  g_y
}
```

Key invariants:
* **Aiur cost law**: Every rewritten guess wrapper is forced `isInline := false`
  so it stays isolated in its own dedicated small chip and is never inlined into
  wide callers.
* **U4 canonicality protection**: `isShapeCheckableRep` fails closed on `.obj`
  and pointer-bearing/cyclic `.data` representations; every accepted return
  representation receives an exact range/constructor check (`check_u56`,
  `check_u8`, `check_u16`, `check_u24`, `sub_borrow_56`, `UInt32::from_fields`,
  `UInt64::from_fields`, or exhaustive enum/data match) before the checker is
  invoked.
* **Certified `Fir.Code` oversized-literal comparison pre-pass**
  (`foldOversizedNatCmp`): folds `<`/`≤`/`==` comparisons between `< 2^56`-typed
  `Nat` operands and constants `M ≥ 2^56` (such as `maxFieldModulus = 2^384` in
  `fqInvMod.check`) directly to `Bool.true`/`Bool.false`, proved sound in
  `IxCCAiur.GuessLowerProof`.
* **Universal advice preparation** (`prepareAdviceProgram`): preserves the
  unmodified pre-guess lowered program with every resolved guess subject exposed
  as a non-inline entrypoint (`Prog::<adviceEntry>`), so both the Lean evaluator
  (`Hints.dispatcherWithAdvice`) and the Rust prover (`ixcc::register_advice_program`)
  generate exact honest advice with zero per-function hardcoding.
* **Plainness preservation**: every emitted expression is proved `Lower.isPlainExpr = true`.

Strictly total (zero `partial`), zero `sorry`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.GuessLower

open IxCC.Fir (Program Fun FunId Var Arg Rhs Code Alt CtorInfo)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit moduleName qualified funName entryName ctorNameOf
   pC callE vE litE letE seqE matchE assertion trapE isPlainExpr isPlainList isPlainArms)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower

/-! ## Channel & Advice Naming -/

/-- Prefix shared by Lean (`Hints.dispatcherWithAdvice`) and Rust (`ixcc::register_advice_program`). -/
def guessChannelPrefix : String := "ixcc.guess."

/-- Hint channel name for a lowered guess subject function `fName`. -/
def guessChannel (fName : String) : String := guessChannelPrefix ++ fName

/-- Entrypoint name (unqualified inside `Prog`) exposed in the companion advice program. -/
def adviceEntryName (fName : String) (usesOpaque : Bool) : String :=
  if usesOpaque then fName ++ "_advice" else fName

/-! ## Certified `Fir.Code` Oversized-Literal Comparison Pre-Pass -/

/-- Whether a `Fir.Shape` is guaranteed by `Fir.Shape.ValOk` to denote a `< natLimit`
(`< 2^56`) natural. Unbounded `Shape.nat` is rejected (`false`) because `ValOk.nat`
permits arbitrary naturals (including `≥ 2^56`). -/
def isSmallNatShape : Shape → Bool
  | .natLt b => b ≤ natLimit
  | .word .w8 => true
  | .word .w16 => true
  | .word .w32 => true
  | _ => false

/-- Soundness of `isSmallNatShape` against `Fir.Shape.ValOk`: any value matching a shape
accepted by `isSmallNatShape` is a natural literal strictly below `natLimit` (`2^56`). -/
theorem valOk_isSmallNatShape {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {σ : Shape} {v : IxCC.Fir.Val}
    (hSmall : isSmallNatShape σ = true)
    (hVal : IxCC.Fir.Shape.ValOk cert enc σ v) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) := by
  cases σ with
  | natLt b =>
    simp only [isSmallNatShape, decide_eq_true_eq] at hSmall
    cases hVal with
    | natLt hlt => exact ⟨_, Nat.lt_of_lt_of_le hlt hSmall, rfl⟩
  | word w =>
    cases w with
    | w8 =>
      cases hVal with
      | word hlt => exact ⟨_, Nat.lt_trans hlt (by decide), rfl⟩
    | w16 =>
      cases hVal with
      | word hlt => exact ⟨_, Nat.lt_trans hlt (by decide), rfl⟩
    | w32 =>
      cases hVal with
      | word hlt => exact ⟨_, Nat.lt_trans hlt (by decide), rfl⟩
    | w64 => simp [isSmallNatShape] at hSmall
  | nat | «enum» _ | data _ | irr | «fn» _ _ | inter _ _ | any | arr _ _ =>
    simp [isSmallNatShape] at hSmall

/-- Environment-level corollary of `valOk_isSmallNatShape`: under `Fir.Shape.EnvOk`, every
bound variable whose shape satisfies `isSmallNatShape` holds a `Nat` literal `< natLimit`. -/
theorem envOk_isSmallNatShape {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : IxCC.Fir.Env} {x : Var} {v : IxCC.Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hSmall : isSmallNatShape (fsh.var x) = true)
    (hGet : ρ.get? x = some v) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) :=
  valOk_isSmallNatShape hSmall (hEnv x v hGet)

/-- Whether a `Fir.Arg` is guaranteed `< natLimit` under `fsh`. -/
def isSmallNatArg (fsh : FunShapes) : Arg → Bool
  | .lit (.nat n) => n < natLimit
  | .var x => isSmallNatShape (fsh.var x)
  | _ => false

/-- Nullary `CtorInfo` for pinned `Bool.true` / `Bool.false`, if present with arity 0. -/
def boolCtorInfo? (P : Program) (b : Bool) : Option CtorInfo := do
  let k ← if b then P.known.boolTrue else P.known.boolFalse
  let info ← P.ctorInfo? k
  if info.arity == 0 then some info else none

/-- Fold a comparison between a `< natLimit` `Nat` operand and a literal `M ≥ natLimit`
directly into the pinned `Bool` constructor. Leaves all other `Rhs` unchanged. -/
def foldOversizedNatCmpRhs (P : Program) (fsh : FunShapes) (r : Rhs) : Rhs :=
  match r with
  | .prim op [a, b] =>
    let foldResult? : Option Bool :=
      match op, a, b with
      | .natBlt, x, .lit (.nat m) =>
        if natLimit ≤ m && isSmallNatArg fsh x then some true else none
      | .natBle, x, .lit (.nat m) =>
        if natLimit ≤ m && isSmallNatArg fsh x then some true else none
      | .natBlt, .lit (.nat m), x =>
        if natLimit ≤ m && isSmallNatArg fsh x then some false else none
      | .natBle, .lit (.nat m), x =>
        if natLimit ≤ m && isSmallNatArg fsh x then some false else none
      | .natBeq, x, .lit (.nat m) =>
        if natLimit ≤ m && isSmallNatArg fsh x then some false else none
      | .natBeq, .lit (.nat m), x =>
        if natLimit ≤ m && isSmallNatArg fsh x then some false else none
      | _, _, _ => none
    match foldResult?.bind (boolCtorInfo? P) with
    | some cInfo => .ctor cInfo []
    | none => r
  | _ => r

/-- Fuel budget for evaluating closed literal-argument helper calls (e.g. `pow2 384`) during
`foldOversizedNatCmpCode`. -/
def closedCallFuel : Nat := 1024

/-- Extract constant `Nat` literal values from an argument list when every argument is `.lit (.nat _)`. -/
def litNatArgs? : List Arg → Option (List IxCC.Fir.Val)
  | [] => some []
  | .lit (.nat n) :: rest => (litNatArgs? rest).map (.lit (.nat n) :: ·)
  | _ :: _ => none

/-- Conservative syntactic check: whether variable `x` is read anywhere inside `a`. -/
def argReadsVar (x : Var) : Arg → Bool
  | .var v => v == x
  | _ => false

/-- Conservative syntactic check: whether variable `x` is read anywhere inside `r`. -/
def rhsReadsVar (x : Var) : Rhs → Bool
  | .arg a => argReadsVar x a
  | .ctor _ as | .prim _ as | .call _ as => as.any (argReadsVar x)
  | .proj v _ _ => v == x

mutual

/-- Conservative syntactic check: whether variable `x` is read anywhere inside `c`
(including inside any nested join point bodies). When `false`, updating `ρ` at `x`
cannot change the evaluation of `c`. -/
def codeReadsVar (x : Var) : Code → Bool
  | .bind _ r k => rhsReadsVar x r || codeReadsVar x k
  | .jp _ _ _ b k => codeReadsVar x b || codeReadsVar x k
  | .jmp _ as | .tcall _ as => as.any (argReadsVar x)
  | .case v alts d => (v == x) || altsReadsVar x alts || optReadsVar x d
  | .ret a => argReadsVar x a
  | .trap => false

def altsReadsVar (x : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeReadsVar x b || altsReadsVar x rest

def optReadsVar (x : Var) : Option Code → Bool
  | none => false
  | some c => codeReadsVar x c

end

/-- Check whether `.bind x (.call g as) (.bind y (.prim op [a, b]) k')` evaluates a closed
`Nat` constant `m ≥ natLimit` whose only use is an oversized comparison against a `< natLimit`
operand; if so, returns the pinned `Bool` constructor `CtorInfo` to replace the pair. -/
def foldOversizedCallStep? (P : Program) (fsh : FunShapes)
    (x : Var) (g : FunId) (as : List Arg)
    (y : Var) (op : Prim) (a b : Arg) (k' : Code) : Option CtorInfo := do
  guard (x != y && !codeReadsVar x k')
  let vs ← litNatArgs? as
  match IxCC.Fir.evalCall P closedCallFuel g vs with
  | .ok (.lit (.nat m)) =>
    guard (natLimit ≤ m)
    let substX := fun (arg : Arg) => if arg == .var x then Arg.lit (.nat m) else arg
    match foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b]) with
    | .ctor cInfo [] => some cInfo
    | _ => none
  | _ => none

/-- Bounded call-depth fuel used to constant-fold closed literal calls returning `< natLimit`. -/
def smallClosedCallFuel : Nat := 64

/-- Fold a closed literal call `.call g as` that evaluates within `smallClosedCallFuel` ticks
to a small `< natLimit` natural `m` (guarded by `Fir.Shape.argOk` so `Fir.Shape.check` is
preserved) directly to `.arg (.lit (.nat m))`. Non-call RHSes are left unchanged. -/
def foldSmallClosedCallRhs (P : Program) (fsh : FunShapes) (x : Var) (r : Rhs) : Rhs :=
  match r with
  | .call g as =>
    match litNatArgs? as with
    | some vs =>
      match IxCC.Fir.evalCall P smallClosedCallFuel g vs with
      | .ok (.lit (.nat m)) =>
        if m < natLimit && IxCC.Fir.Shape.argOk fsh (.lit (.nat m)) (fsh.var x) then
          .arg (.lit (.nat m))
        else r
      | _ => r
    | none => r
  | _ => r

mutual

def foldOversizedNatCmpCode (P : Program) (fsh : FunShapes) : Code → Code
  | .bind x (.call g as) (.bind y (.prim op [a, b]) k') =>
    match foldOversizedCallStep? P fsh x g as y op a b k' with
    | some cInfo => .bind y (.ctor cInfo []) (foldOversizedNatCmpCode P fsh k')
    | none =>
      .bind x (foldSmallClosedCallRhs P fsh x (.call g as))
        (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b]))
          (foldOversizedNatCmpCode P fsh k'))
  | .bind x r k =>
    .bind x (foldSmallClosedCallRhs P fsh x (foldOversizedNatCmpRhs P fsh r))
      (foldOversizedNatCmpCode P fsh k)
  | .jp j ps isRec b k =>
    .jp j ps isRec (foldOversizedNatCmpCode P fsh b) (foldOversizedNatCmpCode P fsh k)
  | .case x alts d =>
    .case x (foldOversizedNatCmpAlts P fsh alts) (foldOversizedNatCmpOpt P fsh d)
  | c => c

def foldOversizedNatCmpAlts (P : Program) (fsh : FunShapes) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    .mk k (foldOversizedNatCmpCode P fsh b) :: foldOversizedNatCmpAlts P fsh rest

def foldOversizedNatCmpOpt (P : Program) (fsh : FunShapes) : Option Code → Option Code
  | none => none
  | some c => some (foldOversizedNatCmpCode P fsh c)

end

mutual

/-- Purely local `foldOversizedNatCmp` pass (no closed-call evaluation, zero clock shift
`k' = k`): rewrites only local `foldOversizedNatCmpRhs` comparisons, leaving all `.call`
bindings intact for certified builds. -/
def foldOversizedNatCmpPureCode (P : Program) (fsh : FunShapes) : Code → Code
  | .bind x r k =>
    .bind x (foldOversizedNatCmpRhs P fsh r) (foldOversizedNatCmpPureCode P fsh k)
  | .jp j ps isRec b k =>
    .jp j ps isRec (foldOversizedNatCmpPureCode P fsh b) (foldOversizedNatCmpPureCode P fsh k)
  | .case x alts d =>
    .case x (foldOversizedNatCmpPureAlts P fsh alts) (foldOversizedNatCmpPureOpt P fsh d)
  | c => c

def foldOversizedNatCmpPureAlts (P : Program) (fsh : FunShapes) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    .mk k (foldOversizedNatCmpPureCode P fsh b) :: foldOversizedNatCmpPureAlts P fsh rest

def foldOversizedNatCmpPureOpt (P : Program) (fsh : FunShapes) : Option Code → Option Code
  | none => none
  | some c => some (foldOversizedNatCmpPureCode P fsh c)

end

/-- Rewrite all function bodies in `P` with oversized-literal comparison folding using `cert`.
When `allowClosedCallFold = true` (default), also folds closed literal-argument calls whose
result `m ≥ natLimit` is consumed solely by an oversized comparison (requires clock
`k ≥ closedCallFuel` for exact preservation). When `allowClosedCallFold = false`, runs
purely local `foldOversizedNatCmpPureCode` with zero clock shift (`k' = k`).
Preserves `size`, `exports`, `ctors`, `known`, function keys, and parameter lists. -/
def foldOversizedNatCmp (P : Program) (cert : ShapeCert)
    (allowClosedCallFold : Bool := true) : Program :=
  let funs' := P.funList.foldl (init := P.funs) fun acc (fid, fd) =>
    let body' :=
      if allowClosedCallFold then foldOversizedNatCmpCode P (cert.fn fid) fd.body
      else foldOversizedNatCmpPureCode P (cert.fn fid) fd.body
    acc.insert fid { fd with body := body' }
  { P with funs := funs' }

/-- Certified purely-local oversized-literal comparison pre-pass (no closed-call evaluation,
zero clock shift `k' = k`). -/
def foldOversizedNatCmpPure (P : Program) (cert : ShapeCert) : Program :=
  foldOversizedNatCmp P cert (allowClosedCallFold := false)

/-! ## Certified 64-Bit Word / `USize` Normalization Pre-Pass -/

/-- Whether a `Fir.Shape` is guaranteed by `Fir.Shape.ValOk` to denote a `< 2^64` natural.
Unbounded `Shape.nat` is rejected (`false`) because `ValOk.nat` permits arbitrary naturals
(including `≥ 2^64`). -/
def isWord64Shape : Shape → Bool
  | .natLt b => b ≤ 2 ^ 64
  | .word _ => true
  | _ => false

/-- Soundness of `isWord64Shape` against `Fir.Shape.ValOk`: any value matching a shape
accepted by `isWord64Shape` is a natural literal strictly below `2^64`. -/
theorem valOk_isWord64Shape {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {σ : Shape} {v : IxCC.Fir.Val}
    (hW64 : isWord64Shape σ = true)
    (hVal : IxCC.Fir.Shape.ValOk cert enc σ v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) := by
  cases σ with
  | natLt b =>
    simp only [isWord64Shape, decide_eq_true_eq] at hW64
    cases hVal with
    | natLt hlt => exact ⟨_, Nat.lt_of_lt_of_le hlt hW64, rfl⟩
  | word w =>
    cases hVal with
    | word hlt =>
      have hle : w.size ≤ 2 ^ 64 := by cases w <;> decide
      exact ⟨_, Nat.lt_of_lt_of_le hlt hle, rfl⟩
  | nat | «enum» _ | data _ | irr | «fn» _ _ | inter _ _ | any | arr _ _ =>
    simp [isWord64Shape] at hW64

/-- Environment-level corollary of `valOk_isWord64Shape`: under `Fir.Shape.EnvOk`, every
bound variable whose shape satisfies `isWord64Shape` holds a `Nat` literal `< 2^64`. -/
theorem envOk_isWord64Shape {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : IxCC.Fir.Env} {x : Var} {v : IxCC.Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hW64 : isWord64Shape (fsh.var x) = true)
    (hGet : ρ.get? x = some v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) :=
  valOk_isWord64Shape hW64 (hEnv x v hGet)

#guard isSmallNatShape .nat == false
#guard isWord64Shape .nat == false
#guard isSmallNatShape (.natLt natLimit) == true
#guard isSmallNatShape (.natLt (natLimit + 1)) == false
#guard isSmallNatShape (.word .w8) == true
#guard isSmallNatShape (.word .w16) == true
#guard isSmallNatShape (.word .w32) == true
#guard isSmallNatShape (.word .w64) == false
#guard isWord64Shape (.natLt (2 ^ 64)) == true
#guard isWord64Shape (.natLt (2 ^ 64 + 1)) == false
#guard isWord64Shape (.word .w8) == true
#guard isWord64Shape (.word .w16) == true
#guard isWord64Shape (.word .w32) == true
#guard isWord64Shape (.word .w64) == true

/-- Whether a `Fir.Arg` is guaranteed `< 2^64` under `fsh`. -/
def isWord64Arg (fsh : FunShapes) : Arg → Bool
  | .lit (.nat n) => n < 2 ^ 64
  | .var x => isWord64Shape (fsh.var x)
  | _ => false

/-- Whether `a` carries an explicit 64-bit shape (`.natLt (2^64)` or `.word .w64`),
so rewriting `natLand`/`natLor`/`natXor` to `.word .w64` keeps 64-bit values unboxed
in `UInt64::U64` instead of passing them through Goldilocks `Field`. -/
def isExplicitW64Arg (fsh : FunShapes) : Arg → Bool
  | .var x => match fsh.var x with
    | .natLt b => b == 2 ^ 64
    | .word .w64 => true
    | _ => false
  | _ => false

/-- Single-RHS 64-bit word normalization (e.g. `USize.ofNat`/`USize.land` in
`Std.DHashMap.Internal.mkIdx` and `UInt64.toNat` on `< 2^64` values), proved sound in
`GuessLowerProof.evalRhs_foldWord64Rhs` and guarded to preserve `Fir.Shape.check`. -/
def foldWord64Rhs (fsh : FunShapes) (y : Var) (r : Rhs) : Rhs :=
  match r with
  | .prim (.word .w64 .toNat) [a] =>
    if isWord64Arg fsh a && IxCC.Fir.Shape.argOk fsh a (fsh.var y) then .arg a else r
  | .prim .natMod [a, .lit (.nat m)] =>
    if 2 ^ 64 ≤ m && isWord64Arg fsh a && IxCC.Fir.Shape.argOk fsh a (fsh.var y) then
      .arg a
    else if m == 2 ^ 64 && (Shape.natLt (2 ^ 64)).le (fsh.var y) then
      .prim (.word .w64 .ofNat) [a]
    else r
  | .prim .natLand [a, b] =>
    if isWord64Arg fsh a && isWord64Arg fsh b &&
        (isExplicitW64Arg fsh a || isExplicitW64Arg fsh b) &&
        (Shape.natLt (2 ^ 64)).le (fsh.var y) then
      .prim (.word .w64 .land) [a, b]
    else r
  | .prim .natLor [a, b] =>
    if isWord64Arg fsh a && isWord64Arg fsh b &&
        (isExplicitW64Arg fsh a || isExplicitW64Arg fsh b) &&
        (Shape.natLt (2 ^ 64)).le (fsh.var y) then
      .prim (.word .w64 .lor) [a, b]
    else r
  | .prim .natXor [a, b] =>
    if isWord64Arg fsh a && isWord64Arg fsh b &&
        (isExplicitW64Arg fsh a || isExplicitW64Arg fsh b) &&
        (Shape.natLt (2 ^ 64)).le (fsh.var y) then
      .prim (.word .w64 .xor) [a, b]
    else r
  | .prim .natPow [.lit (.nat a), .lit (.nat b)] =>
    if a ≤ 256 && b < 56 && a ^ b < natLimit &&
        IxCC.Fir.Shape.argOk fsh (.lit (.nat (a ^ b))) (fsh.var y) then
      .arg (.lit (.nat (a ^ b)))
    else r
  | .prim .natShl [.lit (.nat a), .lit (.nat b)] =>
    if a < natLimit && b < 56 && Nat.shiftLeft a b < natLimit &&
        IxCC.Fir.Shape.argOk fsh (.lit (.nat (Nat.shiftLeft a b))) (fsh.var y) then
      .arg (.lit (.nat (Nat.shiftLeft a b)))
    else r
  | _ => r

/-- Extract `(a, 2^64 - c)` from an addition `[c1, c2]` pairing a `< 2^64` operand `a` with a
constant `c` in `(2^64 - natLimit, 2^64)` (e.g. `2^64 - 1` from `USize.sub · 1`). -/
def foldWord64SubArgs? (fsh : FunShapes) : Arg → Arg → Option (Arg × Nat)
  | .lit (.nat c), a =>
    if 2 ^ 64 - natLimit < c && c < 2 ^ 64 && isWord64Arg fsh a then
      some (a, 2 ^ 64 - c)
    else
      match a with
      | .lit (.nat c') =>
        if 2 ^ 64 - natLimit < c' && c' < 2 ^ 64 && c < 2 ^ 64 then
          some (.lit (.nat c), 2 ^ 64 - c')
        else none
      | _ => none
  | a, .lit (.nat c) =>
    if 2 ^ 64 - natLimit < c && c < 2 ^ 64 && isWord64Arg fsh a then
      some (a, 2 ^ 64 - c)
    else none
  | _, _ => none

/-- Match a 2-step 64-bit modular constant subtraction
`.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat (2^64))]) k')`
where `u` is dead in `k'`, rewriting to `.bind y (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) k'`. -/
def foldWord64SubStep? (fsh : FunShapes) (u : Var) (c1 c2 : Arg)
    (y : Var) (u' : Var) (m : Nat) (k' : Code) : Option (Arg × Nat) :=
  if m == 2 ^ 64 && u' == u && u != y && !codeReadsVar u k' &&
      (Shape.natLt (2 ^ 64)).le (fsh.var y) then
    foldWord64SubArgs? fsh c1 c2
  else none

/-- Match a 3-step 64-bit modular variable subtraction (Lean's `Fin.sub` / `USize.sub`
/ `UInt64.sub` with a runtime subtrahend `b`):
`.bind w (.prim .natSub [.lit (.nat (2^64)), b]) (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat (2^64))]) k'))`
where `(c1, c2)` pairs `.var w` with `a`, `w` and `u` are dead in `k'`, and both `a` and `b`
are `< 2^64` under `fsh`, rewriting to `.bind y (.prim (.word .w64 .sub) [a, b]) k'`. -/
def foldWord64VarSubStep? (fsh : FunShapes) (w : Var) (m1 : Nat) (b : Arg)
    (u : Var) (c1 c2 : Arg) (y u' : Var) (m2 : Nat) (k' : Code) : Option Arg :=
  if m1 == 2 ^ 64 && m2 == 2 ^ 64 && u' == u && w != u && w != y && u != y &&
      !codeReadsVar w k' && !codeReadsVar u k' &&
      isWord64Arg fsh b && (Shape.natLt (2 ^ 64)).le (fsh.var y) then
    if c1 == .var w && !argReadsVar w c2 && isWord64Arg fsh c2 then some c2
    else if c2 == .var w && !argReadsVar w c1 && isWord64Arg fsh c1 then some c1
    else none
  else none

mutual

def foldWord64Code (fsh : FunShapes) : Code → Code
  | .bind w (.prim .natSub [.lit (.nat m1), b])
      (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m2)]) k')) =>
    match foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' with
    | some a =>
      .bind y (.prim (.word .w64 .sub) [a, b]) (foldWord64Code fsh k')
    | none =>
      .bind w (foldWord64Rhs fsh w (.prim .natSub [.lit (.nat m1), b]))
        (foldWord64Code fsh (.bind u (.prim .natAdd [c1, c2])
          (.bind y (.prim .natMod [.var u', .lit (.nat m2)]) k')))
  | .bind w (.prim .natSub [.lit (.nat m1), b])
      (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim (.word .w64 .ofNat) [.var u']) k')) =>
    match foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' (2 ^ 64) k' with
    | some a =>
      .bind y (.prim (.word .w64 .sub) [a, b]) (foldWord64Code fsh k')
    | none =>
      .bind w (foldWord64Rhs fsh w (.prim .natSub [.lit (.nat m1), b]))
        (foldWord64Code fsh (.bind u (.prim .natAdd [c1, c2])
          (.bind y (.prim (.word .w64 .ofNat) [.var u']) k')))
  | .bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k') =>
    match foldWord64SubStep? fsh u c1 c2 y u' m k' with
    | some (a, kLit) =>
      .bind y (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) (foldWord64Code fsh k')
    | none =>
      .bind u (.prim .natAdd [c1, c2])
        (.bind y (foldWord64Rhs fsh y (.prim .natMod [.var u', .lit (.nat m)]))
          (foldWord64Code fsh k'))
  | .bind y r k =>
    .bind y (foldWord64Rhs fsh y r) (foldWord64Code fsh k)
  | .jp j ps isRec b k =>
    .jp j ps isRec (foldWord64Code fsh b) (foldWord64Code fsh k)
  | .case x alts d =>
    .case x (foldWord64Alts fsh alts) (foldWord64Opt fsh d)
  | c => c
termination_by c => c.size
decreasing_by
  all_goals simp only [Code.size]
  all_goals omega

def foldWord64Alts (fsh : FunShapes) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    .mk k (foldWord64Code fsh b) :: foldWord64Alts fsh rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

def foldWord64Opt (fsh : FunShapes) : Option Code → Option Code
  | none => none
  | some c => some (foldWord64Code fsh c)
termination_by d => Code.optSize d + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.optSize]
  all_goals omega

end

/-- Rewrite all function bodies in `P` with `foldWord64Code` using `cert`.
Purely local (performs no closed-call evaluation and introduces zero clock shift, `k' = k`).
Preserves `size`, `exports`, `ctors`, `known`, function keys, and parameter lists. -/
def foldWord64 (P : Program) (cert : ShapeCert) : Program :=
  let funs' := P.funList.foldl (init := P.funs) fun acc (fid, fd) =>
    acc.insert fid { fd with body := foldWord64Code (cert.fn fid) fd.body }
  { P with funs := funs' }

/-! ## Guess-Aware `ShapeCert` Inference -/

/-- Extract source `CId` from a direct/specialized `GKey`. -/
def gkeySourceCId? : GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

/-- Locate a `Fir.FunId` corresponding to source constant `cid` with expected arity `arity`.
Prefers exact `.const cid []` over wrapper/specialized keys. -/
def findFirFunForCId (P : Program) (cid : IxCC.Src.CId) (arity : Nat) : Option (FunId × Fun) :=
  match P.funList.find? fun (_, fd) => fd.key == .const cid [] && fd.params.length == arity with
  | some p => some p
  | none => P.funList.find? fun (_, fd) =>
      gkeySourceCId? fd.key == some cid && fd.params.length == arity

/-- Collect `(fFunId, cFunId)` pairs for every validated `guess` entry present in `P`. -/
def guessFunPairs (src : IxCC.Src.Program) (P : Program) : List (FunId × FunId) :=
  src.table.guess.toList.filterMap fun (fCId, g) => do
    let (fFid, _) ← findFirFunForCId P fCId g.arity
    let (cFid, _) ← findFirFunForCId P g.checker (g.arity + 1)
    return (fFid, cFid)

mutual

private def seedCode (cFid : FunId) (fParams : List Arg) (fresh : Var) : Code → Code
  | .bind x r k => .bind x r (seedCode cFid fParams fresh k)
  | .jp j ps isRec b k =>
    .jp j ps isRec (seedCode cFid fParams fresh b) (seedCode cFid fParams fresh k)
  | .case x alts d =>
    .case x (seedAlts cFid fParams fresh alts) (seedOpt cFid fParams fresh d)
  | .ret a =>
    .bind (fresh + 1) (.call cFid (fParams ++ [a])) (.ret a)
  | .tcall g as =>
    .bind fresh (.call g as)
      (.bind (fresh + 1) (.call cFid (fParams ++ [.var fresh])) (.ret (.var fresh)))
  | c => c

private def seedAlts (cFid : FunId) (fParams : List Arg) (fresh : Var) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (seedCode cFid fParams fresh b) :: seedAlts cFid fParams fresh rest

private def seedOpt (cFid : FunId) (fParams : List Arg) (fresh : Var) : Option Code → Option Code
  | none => none
  | some c => some (seedCode cFid fParams fresh c)

end

/-- Infer a `ShapeCert` on a guess-seeded copy of `P` (where each subject `f` synthetically
calls its checker `c` on `(fParams, ret)` so `c`'s parameter shapes match `f`'s exact
inferred parameter/return shapes, including monomorphic structs like `QuotRem`), then
independently verify `Fir.Shape.check P cert` on the real `P`! Falls back cleanly to
`TypedRep.inferCheckedShapesWithDiag src P` if verification fails. -/
def seedGuessShapesWithDiag (src : IxCC.Src.Program) (P : Program) : ShapeCert × Bool × String :=
  let pairs := guessFunPairs src P
  if pairs.isEmpty then
    TypedRep.inferCheckedShapesWithDiag src P
  else
    let seededFuns := pairs.foldl (init := P.funs) fun acc (fFid, cFid) =>
      match acc.get? fFid with
      | none => acc
      | some fd =>
        let fParams := fd.params.map fun (v, _) => Arg.var v
        let fresh := fd.vars + 1
        acc.insert fFid { fd with body := seedCode cFid fParams fresh fd.body, vars := fresh + 2 }
    let PSeed : Program := { P with funs := seededFuns }
    let (cert, diag) := PolyShapeInfer.inferPolyWithDiag PSeed (shapeInferConfig src)
      (PolyShapeInfer.isPolyIndOfSrc src) (PolyShapeInfer.ctorSelfRecFieldsOfSrc src)
    if IxCC.Fir.Shape.check P cert then
      (cert, true, s!"seeded({pairs.length}) {diag}")
    else
      let (cert1, ok1, diag1) := TypedRep.inferCheckedShapesWithDiag src P
      (cert1, ok1, s!"seededFail({pairs.length})[{diag}] -> {diag1}")

/-- Infer a `ShapeCert` on a guess-seeded copy of `P`, falling back cleanly to
`TypedRep.inferCheckedShapes src P` if verification fails. -/
def seedGuessShapes (src : IxCC.Src.Program) (P : Program) : ShapeCert × Bool :=
  let (cert, ok, _) := seedGuessShapesWithDiag src P
  (cert, ok)

/-! ## Representation Safety, Raw Hint Types & `U4` Shape Checks -/

/-- Whether `r` contains no heap pointers (required by Formal Aiur for hint keys/results). -/
def isPointerFreeRep (P : Program) (cert : ShapeCert) (feat : Features) : Nat → Rep → Bool
  | _, .irr | _, .nat _ | _, .w8 | _, .w16 | _, .w32 | _, .w64 => true
  | _, .enum ind => validEnum P cert ind
  | 0, .data _ => false
  | fuel + 1, .data d =>
    validData P cert d &&
    !dataIsPtr P cert feat d &&
    match cert.data? d with
    | none => false
    | some D =>
      D.ctors.all fun (_, fl) =>
        fl.all fun sh =>
          let fr := repOf P cert feat sh
          !dataFieldNeedsPtr P cert feat d fr && isPointerFreeRep P cert feat fuel fr
  | _, .obj => false

/-- Whether `r` contains neither heap pointers nor opaque library types (`UInt8::U8`,
`UInt32::U32`, `UInt64::U64`), so it may appear directly in a Formal Aiur `hint` type
or an entry signature. -/
def isNonOpaqueRep (P : Program) (cert : ShapeCert) (feat : Features) : Nat → Rep → Bool
  | _, .irr | _, .nat _ | _, .w8 | _, .w16 => true
  | _, .w32 | _, .w64 => false
  | _, .enum ind => validEnum P cert ind
  | 0, .data _ => false
  | fuel + 1, .data d =>
    validData P cert d &&
    !dataIsPtr P cert feat d &&
    match cert.data? d with
    | none => false
    | some D =>
      D.ctors.all fun (_, fl) =>
        fl.all fun sh =>
          let fr := repOf P cert feat sh
          !dataFieldNeedsPtr P cert feat d fr && isNonOpaqueRep P cert feat fuel fr
  | _, .obj => false

/-- Whether `r` is eligible as a guess return representation with a complete, certified `U4`
canonical bounds check. Fails closed on `.obj`, empty `.nat 0`, and cyclic/pointer-bearing
or opaque-containing `.data` structs. -/
def isShapeCheckableRep (P : Program) (cert : ShapeCert) (feat : Features) : Nat → Rep → Bool
  | _, .irr => true
  | _, .nat b => 0 < min b natLimit
  | _, .w8 | _, .w16 | _, .w32 | _, .w64 => true
  | _, .enum ind => validEnum P cert ind
  | 0, .data _ => false
  | fuel + 1, .data d =>
    validData P cert d &&
    !dataIsPtr P cert feat d &&
    match cert.data? d with
    | none => false
    | some D =>
      D.ctors.all fun (_, fl) =>
        fl.all fun sh =>
          let fr := repOf P cert feat sh
          !dataFieldNeedsPtr P cert feat d fr &&
          isNonOpaqueRep P cert feat fuel fr &&
          isShapeCheckableRep P cert feat fuel fr
  | _, .obj => false

/-- Whether a parameter `Rep` can be marshalled through the host hint key channel. -/
def isHintKeyParamRep (P : Program) (cert : ShapeCert) (feat : Features) (fuel : Nat) :
    Rep → Bool
  | .w32 | .w64 => true
  | r => isNonOpaqueRep P cert feat fuel r

/-- Whether `r` uses an opaque library word type (`.w32` or `.w64`) requiring raw `[Field; N]`
hint marshalling. -/
def repUsesOpaque : Rep → Bool
  | .w32 | .w64 => true
  | _ => false

/-- Non-opaque Formal Aiur type transmitted over a hint channel for `r`. -/
def rawHintTy : Rep → Ty
  | .w32 => .array .field 4
  | .w64 => .array .field 8
  | r => r.aiurTy

/-- Convert a value expression `e` of type `r.aiurTy` into its non-opaque raw hint value of
type `rawHintTy r`. -/
def toRawExpr (r : Rep) (e : Expr) : Expr :=
  match r with
  | .w32 =>
    letE "g_bs" (callE "UInt32::to_bytes" [e])
      (.array [
        callE "UInt8::to_field" [.index (vE "g_bs") 0],
        callE "UInt8::to_field" [.index (vE "g_bs") 1],
        callE "UInt8::to_field" [.index (vE "g_bs") 2],
        callE "UInt8::to_field" [.index (vE "g_bs") 3]
      ])
  | .w64 =>
    letE "g_bs" e
      (.array [
        callE "UInt8::to_field" [.index (vE "g_bs") 0],
        callE "UInt8::to_field" [.index (vE "g_bs") 1],
        callE "UInt8::to_field" [.index (vE "g_bs") 2],
        callE "UInt8::to_field" [.index (vE "g_bs") 3],
        callE "UInt8::to_field" [.index (vE "g_bs") 4],
        callE "UInt8::to_field" [.index (vE "g_bs") 5],
        callE "UInt8::to_field" [.index (vE "g_bs") 6],
        callE "UInt8::to_field" [.index (vE "g_bs") 7]
      ])
  | _ => e

/-- Convert a raw hint value `e` of type `rawHintTy r` into a checked value of type `r.aiurTy`.
For `.w32` and `.w64`, `UInt32::from_fields` / `UInt64::from_fields` also performs the complete
`U4` per-byte canonicality check (`< 256` per byte). -/
def fromRawExpr (r : Rep) (e : Expr) : Expr :=
  match r with
  | .w32 => callE "UInt32::from_fields" [e]
  | .w64 => callE "UInt64::from_fields" [e]
  | _ => e

/-- Component-wise logical OR of two `TypedLower.Demand` records. -/
def mergeDemand (a b : Demand) : Demand :=
  { needObj := a.needObj || b.needObj
    needBytes := a.needBytes || b.needBytes
    needCheckU56 := a.needCheckU56 || b.needCheckU56
    needCheckU16 := a.needCheckU16 || b.needCheckU16
    needCheckU24 := a.needCheckU24 || b.needCheckU24
    needSubBorrow56 := a.needSubBorrow56 || b.needSubBorrow56
    needMul56 := a.needMul56 || b.needMul56
    needDivMod56 := a.needDivMod56 || b.needDivMod56
    needPow56 := a.needPow56 || b.needPow56
    needGcd56 := a.needGcd56 || b.needGcd56
    needShl56 := a.needShl56 || b.needShl56
    needShr56 := a.needShr56 || b.needShr56
    needU32Mul := a.needU32Mul || b.needU32Mul
    needU32Comp := a.needU32Comp || b.needU32Comp
    needU32Div := a.needU32Div || b.needU32Div
    needU32Mod := a.needU32Mod || b.needU32Mod
    needU32Shl := a.needU32Shl || b.needU32Shl
    needU32Shr := a.needU32Shr || b.needU32Shr
    needU32OfField := a.needU32OfField || b.needU32OfField
    needU64Bitwise := a.needU64Bitwise || b.needU64Bitwise
    needU64Shl := a.needU64Shl || b.needU64Shl
    needU64Shr := a.needU64Shr || b.needU64Shr
    needU64DivMod := a.needU64DivMod || b.needU64DivMod
    needDataCoerce := a.needDataCoerce || b.needDataCoerce }

/-- Sequence a list of unit-returning expressions followed by `()`. -/
def seqUnitList : List Expr → Expr
  | [] => .tuple []
  | [e] => e
  | e :: es => seqE e (seqUnitList es)

/-- Emit the exact `U4` canonical shape-check expression (returning `()`) for variable `yNm`
of representation `r`, together with any helper `Demand` flags it requires.

Every accepted case guarantees `TVR P cert feat h r v yVal` upon successful evaluation:
* `.irr` → unpacks `let () = yNm; ()`;
* `.nat b` → `check_u56` / `check_u8` / `check_u16` / `check_u24`, or `check_u56` +
  `sub_borrow_56(yNm, min b natLimit).1 == 0` for arbitrary `0 < bound < natLimit`;
* `.w8` / `.w16` → `check_u8` / `check_u16`;
* `.w32` / `.w64` → `()` (canonical byte checks already enforced by `fromRawExpr`);
* `.enum ind` → exhaustive constructor match over `E<ind>`;
* `.data d` → exhaustive constructor match over `D<d>`, recursively checking every field. -/
def shapeCheckExpr (P : Program) (cert : ShapeCert) (feat : Features) :
    Nat → String → Rep → String → Expr × Demand
  | _, _, .irr, yNm =>
    (.letValue (.tuple []) (vE yNm) (.tuple []), {})
  | _, _, .nat b, yNm =>
    let bound := min b natLimit
    if bound == natLimit then
      (callE "check_u56" [vE yNm], { needCheckU56 := true })
    else if bound == 256 then
      (callE "check_u8" [vE yNm], { needCheckU56 := true })
    else if bound == 65536 then
      (callE "check_u16" [vE yNm], { needCheckU16 := true })
    else if bound == 16777216 then
      (callE "check_u24" [vE yNm], { needCheckU24 := true })
    else
      (seqE (callE "check_u56" [vE yNm])
        (.letValue (.tuple [.wildcard, .bind "g_ge"])
          (callE "sub_borrow_56" [vE yNm, litE bound])
          (.builtin (.assertEq (assertion "guess: nat exceeds shape bound"))
            [vE "g_ge", litE 0])),
       { needCheckU56 := true, needSubBorrow56 := true })
  | _, _, .w8, yNm =>
    (callE "check_u8" [vE yNm], { needCheckU56 := true })
  | _, _, .w16, yNm =>
    (callE "check_u16" [vE yNm], { needCheckU16 := true })
  | _, _, .w32, _ =>
    (.tuple [], {})
  | _, _, .w64, _ =>
    (.tuple [], {})
  | _, _, .enum ind, yNm =>
    match cert.enum? ind with
    | none => (trapE "guess: unknown enum", {})
    | some ks =>
      let arms : List (Pat × Expr) := ks.filterMap fun k =>
        (Lower.ctorEntry? P k).map fun (idx, e) =>
          (.construct (.named (enumName ind) []) (ctorNameOf idx e.key) [], .tuple [])
      if arms.isEmpty then (trapE "guess: empty enum", {})
      else (matchE (vE yNm) arms, {})
  | 0, _, .data _, _ =>
    (trapE "guess: data depth exceeded", {})
  | fuel + 1, pfx, .data d, yNm =>
    match cert.data? d with
    | none => (trapE "guess: unknown data", {})
    | some D =>
      let armPairs : List ((Pat × Expr) × Demand) := D.ctors.filterMap fun (k, fl) =>
        (Lower.ctorEntry? P k).map fun (idx, e) =>
          let fieldChecks : List (String × Expr × Demand) :=
            fl.zipIdx.map fun (sh, fi) =>
              let fnm := pfx ++ "_" ++ String.ofList (Lower.natDigits fi)
              let fr := repOf P cert feat sh
              let (fe, fd) := shapeCheckExpr P cert feat fuel fnm fr fnm
              (fnm, fe, fd)
          let pat : Pat := .construct (.named (dataName d) []) (ctorNameOf idx e.key)
            (fieldChecks.map fun (fnm, _, _) => .bind fnm)
          let body := seqUnitList (fieldChecks.map fun (_, fe, _) => fe)
          let dem := fieldChecks.foldl (init := ({} : Demand)) fun acc (_, _, fd) => mergeDemand acc fd
          ((pat, body), dem)
      if armPairs.isEmpty then (trapE "guess: empty data", {})
      else
        let arms := armPairs.map Prod.fst
        let dem := armPairs.foldl (init := ({} : Demand)) fun acc (_, d1) => mergeDemand acc d1
        (matchE (vE yNm) arms, dem)
  | _, _, .obj, _ =>
    (trapE "guess: unsupported obj shape", {})

/-! ## Checking the Checker's `Bool.true` Result -/

/-- How the guess wrapper verifies that `c(args, y)` returned `Bool.true`. -/
inductive BoolCheckKind where
  /-- Dedicated `E<ind>` enumeration (`assert_eq!(g_ok, E<ind>::<trueCtor>)`). -/
  | enumTrue (ind : IxCC.Src.CId) (trueCtorName : String)
  /-- Fallback boxed `Obj` (`match g_ok { Obj::<trueCtor> => g_y, _ => assert_eq!(0, 1); g_y }`). -/
  | objTrue (trueCtorName : String)
  deriving DecidableEq, Repr, Inhabited

/-- Resolve how `c`'s return value of representation `cRetRep` encodes `Bool.true`. -/
def boolCheckKind? (P : Program) (cert : ShapeCert) (cRetRep : Rep) : Option BoolCheckKind := do
  let tt ← P.known.boolTrue
  let (idx, entry) ← Lower.ctorEntry? P tt
  unless entry.arity == 0 do none
  let ctorNm := ctorNameOf idx entry.key
  match cRetRep with
  | .enum ind =>
    let ks ← cert.enum? ind
    if validEnum P cert ind && ks.contains tt then
      some (.enumTrue ind ctorNm)
    else none
  | .obj => some (.objTrue ctorNm)
  | _ => none

/-! ## Guess Resolution, Wrapper Construction & Advice Manifest -/

/-- A fully validated and shape-checked Tier-2 `guess` rewrite target. -/
structure ResolvedGuess where
  fCId : IxCC.Src.CId
  cCId : IxCC.Src.CId
  thmCId : IxCC.Src.CId
  compCId? : Option IxCC.Src.CId
  fFunId : FunId
  cFunId : FunId
  fName : String
  cName : String
  channel : String
  adviceEntry : String
  paramNames : List String
  paramReps : List Rep
  retRep : Rep
  boolCheck : BoolCheckKind
  usesOpaque : Bool
  deriving Repr

/-- Metadata for one advice channel, serialized/inspected by host advice drivers. -/
structure AdviceChannelInfo where
  channel : String
  fName : String
  adviceEntry : String
  paramCount : Nat
  usesOpaque : Bool
  deriving Repr, DecidableEq

/-- Advice manifest listing all `"ixcc.guess.*"` channels emitted by `applyGuesses`. -/
structure AdviceManifest where
  channels : List AdviceChannelInfo := []
  deriving Repr, DecidableEq

/-- Result of applying `GuessLower` to a `TypedLower.LoweredProgram`. -/
structure GuessLowerResult where
  lowered : LoweredProgram
  resolved : List ResolvedGuess
  skipped : List (IxCC.Src.CId × String)
  manifest : AdviceManifest

/-- Decidable predicate asserting that every resolved guess carries a completeness
theorem (`compCId?.isSome`), required for forward completeness of guess-and-verify
lowering (`S3-4`). -/
def allGuessesComplete (specs : List ResolvedGuess) : Bool :=
  specs.all fun g => g.compCId?.isSome

theorem allGuessesComplete_iff (specs : List ResolvedGuess) :
    allGuessesComplete specs = true ↔ ∀ g ∈ specs, g.compCId?.isSome = true := by
  simp [allGuessesComplete]

#guard allGuessesComplete [] == true
#guard allGuessesComplete
  [{ fCId := 0, cCId := 1, thmCId := 2, compCId? := some 3,
     fFunId := 0, cFunId := 1, fName := "f0", cName := "f1",
     channel := "ixcc.guess.f0", adviceEntry := "f0",
     paramNames := [], paramReps := [], retRep := .irr,
     boolCheck := .objTrue "true", usesOpaque := false }] == true
#guard allGuessesComplete
  [{ fCId := 0, cCId := 1, thmCId := 2, compCId? := none,
     fFunId := 0, cFunId := 1, fName := "f0", cName := "f1",
     channel := "ixcc.guess.f0", adviceEntry := "f0",
     paramNames := [], paramReps := [], retRep := .irr,
     boolCheck := .objTrue "true", usesOpaque := false }] == false

/-- Resolve all validated `src.table.guess` entries against `(P, lp)`.
When `requireComplete = true`, also rejects any guess entry missing a completeness theorem
(`g.comp?.isNone`, `S3-4`).
Fails closed (recording a diagnostic in `skipped`) whenever:
* `requireComplete = true` and `g.comp?.isNone`,
* subject or checker is absent from `P` or `lp.program`,
* parameter count or parameter/return `Rep`s do not align between `f` and `c`,
* any parameter is not pointer-free / hint-key-safe,
* `retRep` is not shape-checkable (`U4`, e.g., `.obj` or cyclic `.data`),
* checker return rep cannot represent `Bool.true`, or
* any parameter name collides with the reserved `"g_"` wrapper prefix. -/
def resolveGuesses (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram)
    (requireComplete : Bool := false) :
    List ResolvedGuess × List (IxCC.Src.CId × String) :=
  let cert := lp.cert
  let feat := scanFeatures P
  let fuel := cert.datas.length + 2
  src.table.guess.toList.foldl (init := ([], [])) fun (okAcc, skipAcc) (fCId, g) =>
    let skip (reason : String) := (okAcc, skipAcc ++ [(fCId, reason)])
    if requireComplete && g.comp?.isNone then
      skip "completeness theorem comp? missing (required for certified guess lowering)"
    else
      match findFirFunForCId P fCId g.arity, findFirFunForCId P g.checker (g.arity + 1) with
      | none, _ => skip "subject function not present in FIR with matching arity"
      | _, none => skip "checker function not present in FIR with matching arity"
      | some (fFid, fFd), some (cFid, cFd) =>
        let fName := funName fFid
        let cName := funName cFid
        match lp.program.functions.find? (·.name == fName),
              lp.program.functions.find? (·.name == cName) with
        | none, _ => skip s!"lowered subject {fName} missing"
        | _, none => skip s!"lowered checker {cName} missing"
        | some fFn, some cFn =>
          let fsh := cert.fn fFid
          let csh := cert.fn cFid
          let fParamReps := (fFd.params.map Prod.fst).map fun v => repOf P cert feat (fsh.var v)
          let fRetRep := repOf P cert feat fsh.ret
          let cParamReps := (cFd.params.map Prod.fst).map fun v => repOf P cert feat (csh.var v)
          let cRetRep := repOf P cert feat csh.ret
          let pNames := fFn.params.map Prod.fst
          let retHasBigDataField : Bool := match fRetRep with
            | .data d =>
              match lp.program.enums.find? (·.name == dataName d) with
              | some ed => ed.constructors.any fun ct => ct.fields.any fun ft =>
                  match ft with | .named nm _ => nm.startsWith "Lists::" | _ => false
              | none => false
            | _ => false
          if fFn.params.length != g.arity || cFn.params.length != g.arity + 1 then
            skip "lowered parameter arity mismatch"
          else if cParamReps != fParamReps ++ [fRetRep] then
            skip s!"checker param reps {reprStr cParamReps} != {reprStr (fParamReps ++ [fRetRep])}"
          else if fFn.params.map Prod.snd != fParamReps.map (Rep.aiurTyOf P cert feat) ||
                  fFn.result != fRetRep.aiurTyOf P cert feat ||
                  cFn.params.map Prod.snd != cParamReps.map (Rep.aiurTyOf P cert feat) ||
                  cFn.result != cRetRep.aiurTyOf P cert feat then
            skip "lowered Aiur signature differs from scalar Rep (e.g. BigNat)"
          else if retHasBigDataField then
            skip "lowered return DataDecl contains pointer/BigNat field"
          else if !Lower.allDistinct pNames then
            skip "duplicate parameter names in lowered subject"
          else if pNames.any (·.startsWith "g_") then
            skip "parameter name collides with guess wrapper prefix g_"
          else if !fParamReps.all (isHintKeyParamRep P cert feat fuel) then
            skip s!"non-hintable parameter rep in {reprStr fParamReps}"
          else if !isShapeCheckableRep P cert feat fuel fRetRep then
            skip s!"non-shape-checkable return rep {reprStr fRetRep} (U4 fail-closed)"
          else
            match boolCheckKind? P cert cRetRep with
            | none => skip s!"checker return rep {reprStr cRetRep} is not Bool"
            | some boolCheck =>
              let usesOpaque := fParamReps.any repUsesOpaque || repUsesOpaque fRetRep
              let rg : ResolvedGuess := {
                fCId, cCId := g.checker, thmCId := g.thm, compCId? := g.comp?
                fFunId := fFid, cFunId := cFid
                fName, cName
                channel := guessChannel fName
                adviceEntry := adviceEntryName fName usesOpaque
                paramNames := pNames
                paramReps := fParamReps
                retRep := fRetRep
                boolCheck
                usesOpaque
              }
              (okAcc ++ [rg], skipAcc)

/-- Forward-complete variant of `resolveGuesses` (`requireComplete := true`), rejecting any
guess entry lacking a completeness theorem (`comp? = none`, `S3-4`). -/
def resolveGuessesComplete (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram) :
    List ResolvedGuess × List (IxCC.Src.CId × String) :=
  resolveGuesses src P lp (requireComplete := true)

private theorem foldl_okAcc_prop {α β γ : Type*} (Q : α → Prop)
    (step : List α × List β → γ → List α × List β)
    (hstep : ∀ acc x, (∀ a ∈ acc.1, Q a) → ∀ a ∈ (step acc x).1, Q a)
    (xs : List γ) (init : List α × List β) (hinit : ∀ a ∈ init.1, Q a) :
    ∀ a ∈ (xs.foldl step init).1, Q a := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih => exact ih (step init x) (hstep init x hinit)

theorem resolveGuesses_requireComplete_comp_isSome
    (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram) :
    ∀ g ∈ (resolveGuesses src P lp (requireComplete := true)).1,
      g.compCId?.isSome = true := by
  unfold resolveGuesses
  dsimp only
  refine foldl_okAcc_prop (fun (rg : ResolvedGuess) => rg.compCId?.isSome = true) _ ?_ _ ([], []) (by simp)
  intro ⟨okAcc, skipAcc⟩ ⟨fCId, g⟩ hAcc rg hmem
  dsimp only at hmem
  by_cases hNone : g.comp?.isNone = true
  · simp only [Bool.true_and, hNone, ↓reduceIte] at hmem
    exact hAcc rg hmem
  · have hSome : g.comp?.isSome = true := by
      cases hc : g.comp? <;> simp [hc] at hNone ⊢
    simp only [Bool.true_and, hNone, Bool.false_eq_true, ↓reduceIte] at hmem
    split at hmem
    · exact hAcc rg hmem
    · exact hAcc rg hmem
    · split at hmem
      · exact hAcc rg hmem
      · exact hAcc rg hmem
      · split_ifs at hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · exact hAcc rg hmem
        · split at hmem
          · exact hAcc rg hmem
          · simp only [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hOld | rfl
            · exact hAcc rg hOld
            · exact hSome

theorem allGuessesComplete_resolveGuessesComplete
    (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram) :
    allGuessesComplete (resolveGuessesComplete src P lp).1 = true :=
  (allGuessesComplete_iff _).mpr (resolveGuesses_requireComplete_comp_isSome src P lp)

/-- Emit the verified-hint body for `g` together with the extra helper `Demand` required
by its `U4` shape check. -/
def guessWrapperBody (P : Program) (cert : ShapeCert) (feat : Features) (g : ResolvedGuess) :
    Expr × Demand :=
  let keyExpr : Expr :=
    .tuple ((g.paramNames.zip g.paramReps).map fun (nm, r) => toRawExpr r (vE nm))
  let callChk : Expr := callE g.cName (g.paramNames.map vE ++ [vE "g_y"])
  let checkTail : Expr :=
    letE "g_ok" callChk <|
      match g.boolCheck with
      | .enumTrue ind ctorNm =>
        seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
               [vE "g_ok", .construct (enumName ind) (some []) ctorNm []])
          (vE "g_y")
      | .objTrue ctorNm =>
        matchE (vE "g_ok")
          [(pC ctorNm [], vE "g_y"),
           (.wildcard, seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
             [litE 0, litE 1]) (vE "g_y"))]
  match g.retRep with
  | .w32 =>
    let body :=
      letE "g_raw" (.hint (rawHintTy .w32) keyExpr g.channel) <|
      letE "g_y" (fromRawExpr .w32 (vE "g_raw")) checkTail
    (body, {})
  | .w64 =>
    let body :=
      letE "g_raw" (.hint (rawHintTy .w64) keyExpr g.channel) <|
      letE "g_y" (fromRawExpr .w64 (vE "g_raw")) checkTail
    (body, { needU64Bitwise := true })
  | _ =>
    let (chkExpr, chkDem) :=
      shapeCheckExpr P cert feat (cert.datas.length + 2) "g_f" g.retRep "g_y"
    let body :=
      letE "g_y" (.hint (rawHintTy g.retRep) keyExpr g.channel) <|
      seqE chkExpr checkTail
    (body, chkDem)

/-- Ensure the `LoweredProgram` includes any newly demanded range-check helpers and
upgrades `TableTier.none` → `TableTier.byte256` (or to `.u64` if `needU64Bitwise` was added). -/
def linkDemandedHelpers (lp : LoweredProgram) (extraDemand : Demand) : LoweredProgram :=
  let d := mergeDemand lp.demand extraDemand
  let needsRangeCheck :=
    d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
    d.needMul56 || d.needDivMod56
  let tier :=
    if d.needU64Bitwise then .u64
    else if lp.tier == .none && needsRangeCheck then .byte256
    else lp.tier
  let usePair := tier == .u32 || tier == .u64
  let helpers := demandedHelpers d usePair
  let existingNames := lp.program.functions.map (·.name)
  let missing := helpers.filter fun h => !existingNames.contains h.name
  { lp with
    program := { lp.program with functions := lp.program.functions ++ missing }
    tier
    demand := d }

/-- Rewrite all resolved Tier-2 `guess` subjects in `lp` to isolated (`isInline := false`)
verify-a-hint wrappers, linking any newly required `U4` range-check helpers.
When `requireComplete = true`, only lowers guess entries with a completeness theorem
(`compCId?.isSome`, `S3-4`). -/
def applyGuesses (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram)
    (requireComplete : Bool := false) :
    GuessLowerResult :=
  let (resolved, skipped) := resolveGuesses src P lp requireComplete
  if resolved.isEmpty then
    { lowered := lp, resolved := [], skipped, manifest := {} }
  else
    let feat := scanFeatures P
    let wrappers : List (String × Expr × Demand) :=
      resolved.map fun g =>
        let (body, dem) := guessWrapperBody P lp.cert feat g
        (g.fName, body, dem)
    let extraDemand :=
      wrappers.foldl (init := ({} : Demand)) fun acc (_, _, dem) => mergeDemand acc dem
    let fns' := lp.program.functions.map fun f =>
      match wrappers.find? (·.1 == f.name) with
      | some (_, body, _) => { f with body, isInline := false }
      | none => f
    let lp1 : LoweredProgram :=
      { lp with program := { lp.program with functions := fns' } }
    let lp2 := linkDemandedHelpers lp1 extraDemand
    let manifest : AdviceManifest := {
      channels := resolved.map fun g => {
        channel := g.channel
        fName := g.fName
        adviceEntry := g.adviceEntry
        paramCount := g.paramNames.length
        usesOpaque := g.usesOpaque
      }
    }
    { lowered := lp2, resolved, skipped, manifest }

/-- Forward-complete variant of `applyGuesses` (`requireComplete := true`), lowering only
guess entries that carry a completeness theorem (`compCId?.isSome`, `S3-4`). -/
def applyGuessesComplete (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram) :
    GuessLowerResult :=
  applyGuesses src P lp (requireComplete := true)

theorem allGuessesComplete_applyGuessesComplete
    (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram) :
    allGuessesComplete (applyGuessesComplete src P lp).resolved = true := by
  unfold applyGuessesComplete applyGuesses
  dsimp only
  split
  · rfl
  · exact allGuessesComplete_resolveGuessesComplete src P lp

/-- Prepare the companion unmodified pre-guess `LoweredProgram` for host advice execution:
* forces `isInline := false` on every resolved guess subject so `Aiur.Modules.prepare`
  accepts `Prog::<fName>` as a callable entrypoint;
* appends a non-opaque raw-field adapter `<fName>_advice` whenever `g.usesOpaque = true`;
* returns `(adviceProgram, adviceEntryQualifiedNames)`. -/
def prepareAdviceProgram (lp : LoweredProgram) (resolved : List ResolvedGuess) :
    LoweredProgram × List String :=
  let subjectNames := resolved.map (·.fName)
  let fns0 := lp.program.functions.map fun f =>
    if subjectNames.contains f.name then { f with isInline := false } else f
  let adapters : List Fn := resolved.filterMap fun g =>
    if !g.usesOpaque then none
    else
      let rawParams : List (String × Ty) :=
        (g.paramNames.zip g.paramReps).map fun (nm, r) => (nm, rawHintTy r)
      let callArgs : List Expr :=
        (g.paramNames.zip g.paramReps).map fun (nm, r) => fromRawExpr r (vE nm)
      let body : Expr := toRawExpr g.retRep (callE g.fName callArgs)
      some {
        name := g.adviceEntry
        params := rawParams
        result := rawHintTy g.retRep
        body
        isInline := false
      }
  let lp' : LoweredProgram :=
    { lp with program := { lp.program with functions := fns0 ++ adapters } }
  let entries := resolved.map fun g => qualified g.adviceEntry
  (lp', entries)

/-! ## Plainness Preservation Proofs (Zero `sorry`) -/

section Plainness

theorem isPlainExpr_toRawExpr (r : Rep) (e : Expr) (he : isPlainExpr e = true) :
    isPlainExpr (toRawExpr r e) = true := by
  cases r <;> simp [toRawExpr, letE, callE, vE, isPlainExpr, isPlainList, he]

theorem isPlainExpr_fromRawExpr (r : Rep) (e : Expr) (he : isPlainExpr e = true) :
    isPlainExpr (fromRawExpr r e) = true := by
  cases r <;> simp [fromRawExpr, callE, isPlainExpr, isPlainList, he]

theorem isPlainExpr_seqUnitList :
    ∀ es : List Expr, (∀ e ∈ es, isPlainExpr e = true) → isPlainExpr (seqUnitList es) = true
  | [], _ => rfl
  | [e], h => h e List.mem_cons_self
  | e1 :: e2 :: rest, h => by
    simp only [seqUnitList, seqE, isPlainExpr, Bool.and_eq_true]
    exact ⟨h e1 List.mem_cons_self,
      isPlainExpr_seqUnitList (e2 :: rest) fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem isPlainList_map_true {α : Type*} (f : α → Expr) (xs : List α)
    (h : ∀ x ∈ xs, isPlainExpr (f x) = true) :
    isPlainList (xs.map f) = true := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, isPlainList, Bool.and_eq_true]
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem isPlainArms_of_all (arms : List (Pat × Expr))
    (h : ∀ arm ∈ arms, isPlainExpr arm.2 = true) :
    isPlainArms arms = true := by
  induction arms with
  | nil => rfl
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp only [isPlainArms, Bool.and_eq_true]
    exact ⟨h (p, b) List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem isPlainExpr_shapeCheckExpr (P : Program) (cert : ShapeCert) (feat : Features) :
    ∀ (fuel : Nat) (pfx : String) (r : Rep) (yNm : String),
      isPlainExpr (shapeCheckExpr P cert feat fuel pfx r yNm).1 = true
  | fuel, pfx, .irr, yNm => by
    simp [shapeCheckExpr, vE, isPlainExpr, isPlainList]
  | fuel, pfx, .nat b, yNm => by
    unfold shapeCheckExpr
    dsimp only
    split_ifs <;> simp [callE, vE, litE, seqE, isPlainExpr, isPlainList]
  | fuel, pfx, .w8, yNm => by
    simp [shapeCheckExpr, callE, vE, isPlainExpr, isPlainList]
  | fuel, pfx, .w16, yNm => by
    simp [shapeCheckExpr, callE, vE, isPlainExpr, isPlainList]
  | fuel, pfx, .w32, yNm => by
    simp [shapeCheckExpr, isPlainExpr, isPlainList]
  | fuel, pfx, .w64, yNm => by
    simp [shapeCheckExpr, isPlainExpr, isPlainList]
  | fuel, pfx, .enum ind, yNm => by
    unfold shapeCheckExpr
    cases h : cert.enum? ind with
    | none => simp [trapE, seqE, litE, Lower.erasedE, Lower.mk, isPlainExpr, isPlainList]
    | some ks =>
      dsimp only
      split
      · simp [trapE, seqE, litE, Lower.erasedE, Lower.mk, isPlainExpr, isPlainList]
      · simp only [matchE, vE, isPlainExpr, Bool.true_and]
        apply isPlainArms_of_all
        intro arm harm
        simp only [List.mem_filterMap, Option.map_eq_some_iff] at harm
        obtain ⟨_, _, _, _, rfl⟩ := harm
        rfl
  | 0, pfx, .data d, yNm => by
    simp [shapeCheckExpr, trapE, seqE, litE, Lower.erasedE, Lower.mk, isPlainExpr, isPlainList]
  | fuel + 1, pfx, .data d, yNm => by
    unfold shapeCheckExpr
    cases h : cert.data? d with
    | none => simp [trapE, seqE, litE, Lower.erasedE, Lower.mk, isPlainExpr, isPlainList]
    | some D =>
      dsimp only
      split
      · simp [trapE, seqE, litE, Lower.erasedE, Lower.mk, isPlainExpr, isPlainList]
      · simp only [matchE, vE, isPlainExpr, Bool.true_and]
        apply isPlainArms_of_all
        intro arm harm
        simp only [List.mem_map] at harm
        obtain ⟨⟨arm', _⟩, harm', rfl⟩ := harm
        simp only [List.mem_filterMap] at harm'
        obtain ⟨⟨k, fl⟩, _, hMap⟩ := harm'
        cases hce : Lower.ctorEntry? P k with
        | none => simp [hce] at hMap
        | some ce =>
          rcases ce with ⟨idx, e⟩
          simp only [hce, Option.map_some, Option.some.injEq] at hMap
          have hBodyEq : arm'.2 = seqUnitList ((fl.zipIdx.map fun (sh, fi) =>
              let fnm := pfx ++ "_" ++ String.ofList (Lower.natDigits fi)
              let fr := repOf P cert feat sh
              let (fe, fd) := shapeCheckExpr P cert feat fuel fnm fr fnm
              (fnm, fe, fd)).map fun (_, fe, _) => fe) := by
            have := congrArg (fun p => p.1.2) hMap
            simpa using this.symm
          rw [hBodyEq]
          apply isPlainExpr_seqUnitList
          intro fe hfe
          rw [List.mem_map] at hfe
          obtain ⟨⟨fnm, fe', fd'⟩, hmem, rfl⟩ := hfe
          rw [List.mem_map] at hmem
          obtain ⟨⟨sh, fi⟩, _, hEq2⟩ := hmem
          have hfeEq : fe' = (shapeCheckExpr P cert feat fuel
              (pfx ++ "_" ++ String.ofList (Lower.natDigits fi))
              (repOf P cert feat sh)
              (pfx ++ "_" ++ String.ofList (Lower.natDigits fi))).1 := by
            have := congrArg (fun p => p.2.1) hEq2
            simpa using this.symm
          rw [hfeEq]
          exact isPlainExpr_shapeCheckExpr P cert feat fuel _ _ _
  | fuel, pfx, .obj, yNm => by
    simp [shapeCheckExpr, trapE, seqE, litE, Lower.erasedE, Lower.mk, isPlainExpr, isPlainList]

theorem isPlainExpr_guessWrapperBody (P : Program) (cert : ShapeCert) (feat : Features)
    (g : ResolvedGuess) :
    isPlainExpr (guessWrapperBody P cert feat g).1 = true := by
  have hKey : isPlainExpr
      (Aiur.Generic.Expr.tuple ((g.paramNames.zip g.paramReps).map fun (nm, r) => toRawExpr r (vE nm))) = true := by
    simp only [isPlainExpr]
    exact isPlainList_map_true _ _ fun (nm, r) _ => isPlainExpr_toRawExpr r (vE nm) rfl
  have hCall : isPlainExpr (callE g.cName (g.paramNames.map vE ++ [vE "g_y"])) = true := by
    simp only [callE, isPlainExpr]
    have hmap : isPlainList (g.paramNames.map vE) = true :=
      isPlainList_map_true vE g.paramNames fun _ _ => rfl
    have happ : ∀ (xs ys : List Expr), isPlainList xs = true → isPlainList ys = true →
        isPlainList (xs ++ ys) = true := by
      intro xs ys hxs hys
      induction xs with
      | nil => exact hys
      | cons a tl ih =>
        simp only [List.cons_append, isPlainList, Bool.and_eq_true] at hxs ⊢
        exact ⟨hxs.1, ih hxs.2⟩
    exact happ _ _ hmap (by simp [vE, isPlainList, isPlainExpr])
  have hTail : isPlainExpr
      (match g.boolCheck with
       | .enumTrue ind ctorNm =>
         seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                [vE "g_ok", .construct (enumName ind) (some []) ctorNm []])
           (vE "g_y")
       | .objTrue ctorNm =>
         matchE (vE "g_ok")
           [(pC ctorNm [], vE "g_y"),
            (.wildcard, seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
              [litE 0, litE 1]) (vE "g_y"))]) = true := by
    cases g.boolCheck with
    | enumTrue ind ctorNm =>
      simp [seqE, vE, isPlainExpr, isPlainList]
    | objTrue ctorNm =>
      simp [matchE, seqE, vE, litE, isPlainExpr, isPlainList, isPlainArms]
  unfold guessWrapperBody
  cases hret : g.retRep with
  | w32 =>
    dsimp only
    rw [letE, isPlainExpr, Bool.and_eq_true]
    refine ⟨hKey, ?_⟩
    rw [letE, isPlainExpr, Bool.and_eq_true]
    refine ⟨isPlainExpr_fromRawExpr .w32 (vE "g_raw") rfl, ?_⟩
    rw [letE, isPlainExpr, Bool.and_eq_true]
    exact ⟨hCall, hTail⟩
  | w64 =>
    dsimp only
    rw [letE, isPlainExpr, Bool.and_eq_true]
    refine ⟨hKey, ?_⟩
    rw [letE, isPlainExpr, Bool.and_eq_true]
    refine ⟨isPlainExpr_fromRawExpr .w64 (vE "g_raw") rfl, ?_⟩
    rw [letE, isPlainExpr, Bool.and_eq_true]
    exact ⟨hCall, hTail⟩
  | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
    dsimp only
    rw [letE, isPlainExpr, Bool.and_eq_true]
    refine ⟨hKey, ?_⟩
    rw [seqE, isPlainExpr, Bool.and_eq_true]
    refine ⟨isPlainExpr_shapeCheckExpr P cert feat (cert.datas.length + 2) "g_f" _ "g_y", ?_⟩
    rw [letE, isPlainExpr, Bool.and_eq_true]
    exact ⟨hCall, hTail⟩

theorem isPlainExpr_applyGuesses_with (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram)
    (requireComplete : Bool)
    (hPlain : ∀ f ∈ lp.program.functions, isPlainExpr f.body = true) :
    ∀ f ∈ (applyGuesses src P lp requireComplete).lowered.program.functions,
      isPlainExpr f.body = true := by
  unfold applyGuesses
  dsimp only
  split
  · exact hPlain
  · intro f hf
    unfold linkDemandedHelpers at hf
    simp only [List.mem_append, List.mem_map, List.mem_filter] at hf
    rcases hf with ⟨g0, hg0, rfl⟩ | ⟨hmem, _⟩
    · split
      · rename_i nm body dem hw
        have hmemW := List.mem_of_find?_eq_some hw
        simp only [List.mem_map] at hmemW
        obtain ⟨rg, _, hEq⟩ := hmemW
        have hBodyEq : body = (guessWrapperBody P lp.cert (scanFeatures P) rg).1 := by
          have := congrArg (fun p => p.2.1) hEq
          simpa using this.symm
        simpa [hBodyEq] using isPlainExpr_guessWrapperBody P lp.cert (scanFeatures P) rg
      · exact hPlain g0 hg0
    · exact IxCC.AiurBackend.TypedGadgets.isPlainExpr_demandedHelpers _ _ f hmem

theorem isPlainExpr_applyGuesses (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram)
    (hPlain : ∀ f ∈ lp.program.functions, isPlainExpr f.body = true) :
    ∀ f ∈ (applyGuesses src P lp).lowered.program.functions, isPlainExpr f.body = true :=
  isPlainExpr_applyGuesses_with src P lp false hPlain

theorem isPlainExpr_applyGuessesComplete (src : IxCC.Src.Program) (P : Program) (lp : LoweredProgram)
    (hPlain : ∀ f ∈ lp.program.functions, isPlainExpr f.body = true) :
    ∀ f ∈ (applyGuessesComplete src P lp).lowered.program.functions, isPlainExpr f.body = true :=
  isPlainExpr_applyGuesses_with src P lp true hPlain

end Plainness

end IxCC.AiurBackend.GuessLower
