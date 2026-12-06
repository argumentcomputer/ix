import IxCCAiur.Lower
import IxCCAiur.Gadgets
import IxCCAiur.Backward
import Aiur.Generic.LawfulBEq
import Aiur.Library.U32.Correctness
import Aiur.Library.U32.Goldilocks

/-! # Certified `UInt32` Algebraic Peephole Fusion (`IxCCAiur.Peephole`)

Algebraic peephole rewriter over Formal Aiur `Aiur.Generic.Expr Nat` (supporting
both nested expressions and the ANF `let`-chains emitted by `TypedLower.lean`),
together with exact `isPlainExpr` preservation and operational `EvalExpr`
soundness proofs over `UInt32` contracts.

## Rewrites

Two-phase bottom-up pass (`rewriteExpr := lowerByteShifts [] ∘ fuseExpr []`):

1. **Phase 1 — Algebraic fusion (`fuseExpr`)**:
   * Ternary addition (`UInt32::add3`):
     - `UInt32::add (UInt32::add a b) c` → `UInt32::add3 a b c`
     - `UInt32::add a (UInt32::add b c)` → `UInt32::add3 a b c`
     (both nested and ANF `let`-chains, including tail position).
   * Byte-aligned constant rotations (`UInt32::rotr16`, `UInt32::rotr8`):
     - `UInt32::or (u32_shr x 16) (u32_shl x 16)` → `UInt32::rotr16 x`
     - `UInt32::or (u32_shr x 8) (u32_shl x 24)` → `UInt32::rotr8 x`
     (in either operand order, both nested and ANF `let`-chains).
   * Fused XOR-rotations (`UInt32::xor_rotr12`, `UInt32::xor_rotr7`):
     - `UInt32::or (u32_shr (UInt32::xor a b) 12) (u32_shl (UInt32::xor a b) 20)` → `UInt32::xor_rotr12 a b`
     - `UInt32::or (u32_shr (UInt32::xor a b) 7) (u32_shl (UInt32::xor a b) 25)` → `UInt32::xor_rotr7 a b`
     (in either operand order, both nested and 3- and 4-step ANF `let`-chains).
   * Constant `UInt32` propagation (`u32_of_field`, `UInt32::from_field`,
     `UInt32::from_fields`, and `UInt32::sub` of constants such as `32 - c` from
     `rotr32`) into shift counts, dropping newly-dead pure constant bindings.

2. **Phase 2 — Constant byte-shuffle lowering (`lowerByteShifts`)**:
   Runs *after* rotation fusion so `rotr8`/`rotr16` always fuse first:
   * `u32_shr x 0` / `u32_shl x 0` → `x`
   * `u32_shr x k` / `u32_shl x k` for `k % 32 ∈ {8, 16, 24}` → inline byte
     permutation `UInt32::from_bytes [...]` with a checked zero byte obtained via
     `UInt8::from_fields(0, 0)` (keeping every emitted expression strictly plain
     with `isPlainExpr = true` and reusing the already-linked `pair_inputs` table).

## Soundness Guarantees

* `isPlainExpr_rewriteExpr`: exact Boolean equality
  `isPlainExpr (rewriteExpr e) = isPlainExpr e`.
* Pure `Nat` bitwise/byte-packing identities for `add3`, `rotr8`, `rotr16`,
  `xor_rotr7`, `xor_rotr12`, and byte shifts by `0, 8, 16, 24`.
* `U32Contracts`: operational contracts over `Aiur.Generic.SourceSemantics.EvalFn`
  (plus library-body proofs connecting `Aiur.Library.U32` bodies to `U32Contracts`).
* `EvalExpr` soundness theorems for `add3` (left & right), `rotr16`, `rotr8`,
  `xor_rotr12`, `xor_rotr7`, `byteShrE`, and `byteShlE`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Peephole

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn callE vE litE letE qualified isPlainExpr isPlainList isPlainArms)
open IxCC.AiurBackend.Gadgets

/-! ## Pattern Binding, Free-Variable, and Purity Helpers -/

/-- Local-variable constant environment mapping `UInt32`-typed Aiur locals to their
known value modulo `2^32`. -/
abbrev ConstEnv := List (String × Nat)

def envRemove (names : List String) (env : ConstEnv) : ConstEnv :=
  env.filter fun p => !(names.contains p.1)

mutual

/-- All variable names bound by a pattern. -/
def patBoundNames : Pat → List String
  | .bind n => [n]
  | .literal _ | .wildcard | .global _ _ => []
  | .load p | .repeat p _ => patBoundNames p
  | .orElse l r _ => patBoundNames l ++ patBoundNames r
  | .tuple ps | .array ps | .record _ ps | .construct _ _ ps | .constructAs _ _ _ ps =>
    patBoundNamesList ps

def patBoundNamesList : List Pat → List String
  | [] => []
  | p :: ps => patBoundNames p ++ patBoundNamesList ps

end

mutual

/-- Conservative check whether local variable `nm` occurs free in `e`. -/
def occursFree (nm : String) : Expr → Bool
  | .var n => n == nm
  | .literal _ | .global _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    occursFreeList nm xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x =>
    occursFree nm x
  | .binary _ l r => occursFree nm l || occursFree nm r
  | .letValue p v b =>
    occursFree nm v || (!(patBoundNames p).contains nm && occursFree nm b)
  | .matchValue s arms =>
    occursFree nm s || occursFreeArms nm arms

def occursFreeList (nm : String) : List Expr → Bool
  | [] => false
  | x :: xs => occursFree nm x || occursFreeList nm xs

def occursFreeArms (nm : String) : List (Pat × Expr) → Bool
  | [] => false
  | (p, b) :: rest =>
    (!(patBoundNames p).contains nm && occursFree nm b) || occursFreeArms nm rest

end

/-- Whether `nm` is a known heap-pure `UInt32` / `UInt8` call (never executes `.store`). -/
def isPureU32Callee (nm : String) : Bool :=
  nm == "UInt32::add" || nm == "UInt32::add3" || nm == "UInt32::sub" ||
  nm == "UInt32::xor" || nm == "UInt32::and" || nm == "UInt32::or" ||
  nm == "UInt32::rotr8" || nm == "UInt32::rotr16" ||
  nm == "UInt32::xor_rotr7" || nm == "UInt32::xor_rotr12" ||
  nm == "UInt32::from_bytes" || nm == "UInt32::to_bytes" ||
  nm == "UInt32::from_field" || nm == "UInt32::from_fields" ||
  nm == "UInt32::compact" || nm == "UInt8::from_fields" || nm == "UInt8::to_field" ||
  nm == "u32_of_field" || nm == "Prog::u32_of_field" ||
  nm == "u32_shr" || nm == "Prog::u32_shr" ||
  nm == "u32_shl" || nm == "Prog::u32_shl" ||
  nm == "u32_mul" || nm == "Prog::u32_mul"

mutual

/-- Conservative heap-purity check: guarantees evaluating `e` never allocates on the
heap (contains no `.store` and only calls known heap-pure word operations). -/
def isHeapPure : Expr → Bool
  | .literal _ | .var _ => true
  | .tuple xs | .array xs => isHeapPureList xs
  | .index x _ | .project x _ | .neg x => isHeapPure x
  | .binary _ l r => isHeapPure l && isHeapPure r
  | .call nm (some []) xs => isPureU32Callee nm && isHeapPureList xs
  | _ => false

def isHeapPureList : List Expr → Bool
  | [] => true
  | x :: xs => isHeapPure x && isHeapPureList xs

end

/-- Pure atomic `UInt32` expression that can be safely evaluated earlier without
changing trap or allocation order (variables and constant `UInt32` literals). -/
def isPureU32Atom : Expr → Bool
  | .var _ | .literal _ => true
  | .call nm (some []) [.literal _] =>
    nm == "u32_of_field" || nm == "Prog::u32_of_field" || nm == "UInt32::from_field"
  | _ => false

/-! ## Constant `UInt32` Recognition & Structural Matchers -/

def isShrName (nm : String) : Bool :=
  nm == "u32_shr" || nm == "Prog::u32_shr"

def isShlName (nm : String) : Bool :=
  nm == "u32_shl" || nm == "Prog::u32_shl"

def isU32OfFieldName (nm : String) : Bool :=
  nm == "u32_of_field" || nm == "Prog::u32_of_field" || nm == "UInt32::from_field"

/-- Extract a statically known `UInt32` constant (modulo `2^32`) from an Aiur
expression under constant environment `env`. Recognizes literals, bound constant
locals, `u32_of_field`/`UInt32::from_field` on literals, `UInt32::from_fields` on
4 byte literals, and `UInt32::sub` of two constants (such as `32 - c` in `rotr32`). -/
def extractU32Const? (env : ConstEnv) : Expr → Option Nat
  | .literal k => some (k % U32.base)
  | .var nm => env.lookup nm
  | .call nm (some []) [.literal k] =>
    if isU32OfFieldName nm then some (k % U32.base) else none
  | .call "UInt32::from_fields" (some []) [.array [.literal b0, .literal b1, .literal b2, .literal b3]] =>
    if b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 then
      some (U32.pack b0 b1 b2 b3)
    else none
  | .call "UInt32::sub" (some []) [a, b] =>
    match extractU32Const? env a, extractU32Const? env b with
    | some va, some vb => some ((U32.base + va - vb) % U32.base)
    | _, _ => none
  | _ => none

theorem isPlainExpr_of_extractU32Const? {env : ConstEnv} {e : Expr} {k : Nat}
    (h : extractU32Const? env e = some k) : isPlainExpr e = true := by
  unfold extractU32Const? at h
  split at h
  · rfl
  · rfl
  · rfl
  · rfl
  · next a b =>
    cases ha : extractU32Const? env a with
    | none => simp [ha] at h
    | some va =>
      cases hb : extractU32Const? env b with
      | none => simp [ha, hb] at h
      | some vb =>
        have hpa := isPlainExpr_of_extractU32Const? ha
        have hpb := isPlainExpr_of_extractU32Const? hb
        simp [isPlainExpr, isPlainList, hpa, hpb]
  · cases h
termination_by sizeOf e

/-- Match `UInt32::add(a, b)`. -/
def matchAdd : Expr → Option (Expr × Expr)
  | .call "UInt32::add" (some []) [a, b] => some (a, b)
  | _ => none

/-- Match `UInt32::xor(a, b)`. -/
def matchXor : Expr → Option (Expr × Expr)
  | .call "UInt32::xor" (some []) [a, b] => some (a, b)
  | _ => none

/-- Match `UInt32::or(a, b)`. -/
def matchOr : Expr → Option (Expr × Expr)
  | .call "UInt32::or" (some []) [a, b] => some (a, b)
  | _ => none

/-- Match a constant-count shift `u32_shr(x, c)` (`isRight = true`) or
`u32_shl(x, c)` (`isRight = false`), returning `(isRight, x, k % 32)`. -/
def matchShiftConst (env : ConstEnv) : Expr → Option (Bool × Expr × Nat)
  | .call nm (some []) [x, c] =>
    if isShrName nm then
      (extractU32Const? env c).map fun k => (true, x, k % 32)
    else if isShlName nm then
      (extractU32Const? env c).map fun k => (false, x, k % 32)
    else none
  | _ => none

/-- Match a pair `(e1, e2)` of complementary constant shifts of the same heap-pure
operand `x` (one `u32_shr`, one `u32_shl`, in either order), returning
`(x, kShr, kShl)` with `kShr, kShl < 32`. -/
def matchRotPair (env : ConstEnv) (e1 e2 : Expr) : Option (Expr × Nat × Nat) :=
  match matchShiftConst env e1, matchShiftConst env e2 with
  | some (true, x1, kShr), some (false, x2, kShl) =>
    if x1 == x2 && isHeapPure x1 then some (x1, kShr, kShl) else none
  | some (false, x1, kShl), some (true, x2, kShr) =>
    if x1 == x2 && isHeapPure x1 then some (x1, kShr, kShl) else none
  | _, _ => none

theorem matchAdd_plain {e a b : Expr} (h : matchAdd e = some (a, b)) :
    isPlainExpr e = (isPlainExpr a && isPlainExpr b) := by
  unfold matchAdd at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [isPlainExpr, isPlainList]
  · cases h

theorem matchXor_plain {e a b : Expr} (h : matchXor e = some (a, b)) :
    isPlainExpr e = (isPlainExpr a && isPlainExpr b) := by
  unfold matchXor at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [isPlainExpr, isPlainList]
  · cases h

theorem matchOr_plain {e a b : Expr} (h : matchOr e = some (a, b)) :
    isPlainExpr e = (isPlainExpr a && isPlainExpr b) := by
  unfold matchOr at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [isPlainExpr, isPlainList]
  · cases h

theorem matchShiftConst_plain {env : ConstEnv} {e x : Expr} {d : Bool} {k : Nat}
    (h : matchShiftConst env e = some (d, x, k)) :
    isPlainExpr e = isPlainExpr x := by
  unfold matchShiftConst at h
  split at h
  · next nm a c =>
    split at h
    · cases hc : extractU32Const? env c with
      | none => simp [hc] at h
      | some kv =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h
        have hpc := isPlainExpr_of_extractU32Const? hc
        simp [isPlainExpr, isPlainList, hpc]
    · split at h
      · cases hc : extractU32Const? env c with
        | none => simp [hc] at h
        | some kv =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _⟩ := h
          have hpc := isPlainExpr_of_extractU32Const? hc
          simp [isPlainExpr, isPlainList, hpc]
      · cases h
  · cases h

theorem matchRotPair_plain {env : ConstEnv} {e1 e2 x : Expr} {k1 k2 : Nat}
    (h : matchRotPair env e1 e2 = some (x, k1, k2)) :
    (isPlainExpr e1 && isPlainExpr e2) = isPlainExpr x := by
  unfold matchRotPair at h
  split at h
  · next x1 kShr x2 kShl h1 h2 =>
    have hp1 := matchShiftConst_plain h1
    have hp2 := matchShiftConst_plain h2
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hp1, hp2, ← hcond.1, Bool.and_self]
    · cases h
  · next x1 kShl x2 kShr h1 h2 =>
    have hp1 := matchShiftConst_plain h1
    have hp2 := matchShiftConst_plain h2
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hp1, hp2, ← hcond.1, Bool.and_self]
    · cases h
  · cases h

/-! ## Phase 1: Algebraic Fusion (`add3`, `rotr8`, `rotr16`, `xor_rotr7`, `xor_rotr12`) -/

def rotrFnOf? : Nat → Nat → Option String
  | 16, 16 => some "UInt32::rotr16"
  | 8, 24 => some "UInt32::rotr8"
  | _, _ => none

def xorRotrFnOf? : Nat → Nat → Option String
  | 12, 20 => some "UInt32::xor_rotr12"
  | 7, 25 => some "UInt32::xor_rotr7"
  | _, _ => none

/-- Whether `(o1, o2)` is `{vE a, vE b}` in either order. -/
def isVarPair (a b : String) (o1 o2 : Expr) : Bool :=
  (o1 == vE a && o2 == vE b) || (o1 == vE b && o2 == vE a)

theorem isPlainExpr_of_isVarPair {a b : String} {o1 o2 : Expr}
    (h : isVarPair a b o1 o2 = true) :
    isPlainExpr o1 = true ∧ isPlainExpr o2 = true := by
  simp only [isVarPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- Local non-recursive fusion step on a `.call name types args` whose arguments
have already been fused bottom-up. -/
def tryFuseCall (env : ConstEnv) (name : String) (types : Option (List Lower.Ty))
    (args : List Expr) : Option Expr :=
  match types, args with
  | some [], [a, b] =>
    if name == "UInt32::add" then
      match matchAdd a with
      | some (x, y) => some (callE "UInt32::add3" [x, y, b])
      | none =>
        match matchAdd b with
        | some (y, z) => some (callE "UInt32::add3" [a, y, z])
        | none => none
    else if name == "UInt32::or" then
      match matchRotPair env a b with
      | some (x, kShr, kShl) =>
        match rotrFnOf? kShr kShl with
        | some rotName => some (callE rotName [x])
        | none =>
          match xorRotrFnOf? kShr kShl, matchXor x with
          | some xfn, some (u, v) => some (callE xfn [u, v])
          | _, _ => none
      | none => none
    else if isShrName name || isShlName name then
      -- Inline constant shift-count locals (`let c = u32_of_field(k); u32_shr(x, c)`)
      -- so dead constant bindings can be dropped and ANF rotations become adjacent.
      match b with
      | .var nm =>
        match env.lookup nm with
        | some k => some (callE name [a, callE "u32_of_field" [litE (k % 32)]])
        | none => none
      | _ => none
    else none
  | _, _ => none

theorem tryFuseCall_plain {env : ConstEnv} {name : String} {types : Option (List Lower.Ty)}
    {args : List Expr} {e' : Expr} (h : tryFuseCall env name types args = some e') :
    isPlainExpr e' = isPlainList args := by
  unfold tryFuseCall at h
  split at h
  · next a b =>
    split at h
    · cases ha : matchAdd a with
      | some p =>
        rw [ha] at h; dsimp only at h
        rcases p with ⟨x, y⟩
        simp only [Option.some.injEq] at h
        subst h
        have hpa := matchAdd_plain ha
        simp [callE, isPlainExpr, isPlainList, hpa, Bool.and_assoc]
      | none =>
        rw [ha] at h; dsimp only at h
        cases hb : matchAdd b with
        | none => simp [hb] at h
        | some p =>
          rw [hb] at h; dsimp only at h
          rcases p with ⟨y, z⟩
          simp only [Option.some.injEq] at h
          subst h
          have hpb := matchAdd_plain hb
          simp [callE, isPlainExpr, isPlainList, hpb]
    · split at h
      · cases hr : matchRotPair env a b with
        | none => simp [hr] at h
        | some t =>
          rcases t with ⟨x, kShr, kShl⟩
          rw [hr] at h; dsimp only at h
          have hpr := matchRotPair_plain hr
          cases hrot : rotrFnOf? kShr kShl with
          | some rotName =>
            rw [hrot] at h; dsimp only at h
            simp only [Option.some.injEq] at h
            subst h
            simp [callE, isPlainExpr, isPlainList, hpr]
          | none =>
            rw [hrot] at h; dsimp only at h
            cases hxrot : xorRotrFnOf? kShr kShl with
            | none => simp [hxrot] at h
            | some xfn =>
              cases hxor : matchXor x with
              | none => simp [hxrot, hxor] at h
              | some p =>
                rcases p with ⟨u, v⟩
                rw [hxrot, hxor] at h; dsimp only at h
                simp only [Option.some.injEq] at h
                subst h
                have hpx := matchXor_plain hxor
                simp [callE, isPlainExpr, isPlainList, ← hpx, ← hpr]
      · split at h
        · cases b with
          | var nm =>
            dsimp only at h
            cases hl : env.lookup nm with
            | none => simp [hl] at h
            | some k =>
              rw [hl] at h; dsimp only at h
              simp only [Option.some.injEq] at h
              subst h
              simp [callE, litE, isPlainExpr, isPlainList]
          | _ => cases h
        · cases h
  · cases h

/-! ### Modular ANF `let`-Chain Fusion Helpers -/

/-- (1) Drop a newly-dead pure constant `UInt32` binding. -/
def tryDropDeadConst (env : ConstEnv) (nm : String) (val body : Expr) : Option Expr :=
  match extractU32Const? env val with
  | some _ => if !occursFree nm body then some body else none
  | none => none

/-- (2) ANF 2-step & tail `UInt32::add3` fusion (left- and right-nested). -/
def tryFuseLetAdd3 (nm : String) (val body : Expr) : Option Expr :=
  match matchAdd val with
  | none => none
  | some (a, b) =>
    match body with
    | .letValue (.bind y) rhs rest =>
      match matchAdd rhs with
      | some (p, q) =>
        if p == vE nm && !occursFree nm q && (nm == y || !occursFree nm rest) then
          some (letE y (callE "UInt32::add3" [a, b, q]) rest)
        else if q == vE nm && !occursFree nm p && isPureU32Atom p &&
            (nm == y || !occursFree nm rest) then
          some (letE y (callE "UInt32::add3" [p, a, b]) rest)
        else none
      | none => none
    | _ =>
      match matchAdd body with
      | some (p, q) =>
        if p == vE nm && !occursFree nm q then
          some (callE "UInt32::add3" [a, b, q])
        else if q == vE nm && !occursFree nm p && isPureU32Atom p then
          some (callE "UInt32::add3" [p, a, b])
        else none
      | none => none

/-- (3) ANF 3-step & tail `UInt32::rotr16` / `UInt32::rotr8` fusion. -/
def tryFuseLetRotr (env : ConstEnv) (nm : String) (val body : Expr) : Option Expr :=
  match matchShiftConst env val with
  | none => none
  | some (d1, x1, k1) =>
    if !isHeapPure x1 then none
    else
      match body with
      | .letValue (.bind s2) val2 body2 =>
        if s2 == nm then none
        else
          match matchShiftConst env val2 with
          | none => none
          | some (d2, x2, k2) =>
            if d1 == d2 || !(x1 == x2) || occursFree nm x2 then none
            else
              let kShr := if d1 then k1 else k2
              let kShl := if d1 then k2 else k1
              match rotrFnOf? kShr kShl with
              | none => none
              | some rotName =>
                match body2 with
                | .letValue (.bind y) rhs rest =>
                  match matchOr rhs with
                  | some (o1, o2) =>
                    if isVarPair nm s2 o1 o2 &&
                        (nm == y || !occursFree nm rest) &&
                        (s2 == y || !occursFree s2 rest) then
                      some (letE y (callE rotName [x1]) rest)
                    else none
                  | none => none
                | _ =>
                  match matchOr body2 with
                  | some (o1, o2) =>
                    if isVarPair nm s2 o1 o2 then some (callE rotName [x1]) else none
                  | none => none
      | _ => none

/-- (4a) ANF 4-step & tail `UInt32::xor_rotr12` / `UInt32::xor_rotr7` fusion. -/
def tryFuseLetXorRotr4 (env : ConstEnv) (nm : String) (val body : Expr) : Option Expr :=
  match matchXor val, body with
  | some (a, b), .letValue (.bind s1) val1 (.letValue (.bind s2) val2 body2) =>
    if s1 == nm || s2 == nm || s1 == s2 then none
    else
      match matchShiftConst env val1, matchShiftConst env val2 with
      | some (d1, x1, k1), some (d2, x2, k2) =>
        if d1 == d2 || !(x1 == vE nm) || !(x2 == vE nm) then none
        else
          let kShr := if d1 then k1 else k2
          let kShl := if d1 then k2 else k1
          match xorRotrFnOf? kShr kShl with
          | none => none
          | some xfn =>
            match body2 with
            | .letValue (.bind y) rhs rest =>
              match matchOr rhs with
              | some (o1, o2) =>
                if isVarPair s1 s2 o1 o2 &&
                    (nm == y || !occursFree nm rest) &&
                    (s1 == y || !occursFree s1 rest) &&
                    (s2 == y || !occursFree s2 rest) then
                  some (letE y (callE xfn [a, b]) rest)
                else none
              | none => none
            | _ =>
              match matchOr body2 with
              | some (o1, o2) =>
                if isVarPair s1 s2 o1 o2 then some (callE xfn [a, b]) else none
              | none => none
      | _, _ => none
  | _, _ => none

/-- (4b) Half-nested `let w = xor(a, b); [let y =] or(sh1(w, k1), sh2(w, k2))` fusion. -/
def tryFuseLetXorRotrHalf (env : ConstEnv) (nm : String) (val body : Expr) : Option Expr :=
  match matchXor val with
  | none => none
  | some (a, b) =>
    match body with
    | .letValue (.bind y) rhs rest =>
      match matchOr rhs with
      | some (e1, e2) =>
        match matchRotPair env e1 e2 with
        | some (x, kShr, kShl) =>
          if !(x == vE nm) || !(nm == y || !occursFree nm rest) then none
          else
            match xorRotrFnOf? kShr kShl with
            | some xfn => some (letE y (callE xfn [a, b]) rest)
            | none => none
        | none => none
      | none => none
    | _ =>
      match matchOr body with
      | some (e1, e2) =>
        match matchRotPair env e1 e2 with
        | some (x, kShr, kShl) =>
          if !(x == vE nm) then none
          else
            match xorRotrFnOf? kShr kShl with
            | some xfn => some (callE xfn [a, b])
            | none => none
        | none => none
      | none => none

/-- Combined ANF `let`-chain fusion step for `.letValue (.bind nm) val body`. -/
def tryFuseLet (env : ConstEnv) (nm : String) (val body : Expr) : Option Expr :=
  match tryDropDeadConst env nm val body with
  | some e => some e
  | none =>
    match tryFuseLetAdd3 nm val body with
    | some e => some e
    | none =>
      match tryFuseLetRotr env nm val body with
      | some e => some e
      | none =>
        match tryFuseLetXorRotr4 env nm val body with
        | some e => some e
        | none => tryFuseLetXorRotrHalf env nm val body

private theorem tryDropDeadConst_plain {env : ConstEnv} {nm : String} {val body e' : Expr}
    (h : tryDropDeadConst env nm val body = some e') :
    isPlainExpr e' = (isPlainExpr val && isPlainExpr body) := by
  unfold tryDropDeadConst at h
  cases hc : extractU32Const? env val with
  | none => simp [hc] at h
  | some _ =>
    rw [hc] at h; dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rw [isPlainExpr_of_extractU32Const? hc, Bool.true_and]
    · cases h

private theorem tryFuseLetAdd3_plain {nm : String} {val body e' : Expr}
    (h : tryFuseLetAdd3 nm val body = some e') :
    isPlainExpr e' = (isPlainExpr val && isPlainExpr body) := by
  unfold tryFuseLetAdd3 at h
  cases ha : matchAdd val with
  | none => simp [ha] at h
  | some pab =>
    rcases pab with ⟨a, b⟩
    rw [ha] at h; dsimp only at h
    have hpa := matchAdd_plain ha
    split at h
    · next y rhs rest =>
      cases hr : matchAdd rhs with
      | none => simp [hr] at h
      | some pq =>
        rcases pq with ⟨p, q⟩
        rw [hr] at h; dsimp only at h
        have hpr := matchAdd_plain hr
        split at h
        · next hcond =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hp : isPlainExpr p = true := by rw [hcond.1.1]; rfl
          simp [letE, callE, isPlainExpr, isPlainList, hpa, hpr, hp, Bool.and_assoc]
        · split at h
          · next hcond =>
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hq : isPlainExpr q = true := by rw [hcond.1.1.1]; rfl
            simp only [letE, callE, isPlainExpr, isPlainList, hpa, hpr, hq,
              Bool.and_true]
            cases isPlainExpr a <;> cases isPlainExpr b <;>
              cases isPlainExpr p <;> cases isPlainExpr rest <;> rfl
          · cases h
    · cases hr : matchAdd body with
      | none => simp [hr] at h
      | some pq =>
        rcases pq with ⟨p, q⟩
        rw [hr] at h; dsimp only at h
        have hpr := matchAdd_plain hr
        split at h
        · next hcond =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hp : isPlainExpr p = true := by rw [hcond.1]; rfl
          simp [callE, isPlainExpr, isPlainList, hpa, hpr, hp, Bool.and_assoc]
        · split at h
          · next hcond =>
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hq : isPlainExpr q = true := by rw [hcond.1.1]; rfl
            simp only [callE, isPlainExpr, isPlainList, hpa, hpr, hq,
              Bool.and_true]
            cases isPlainExpr a <;> cases isPlainExpr b <;> cases isPlainExpr p <;> rfl
          · cases h

private theorem tryFuseLetRotr_plain {env : ConstEnv} {nm : String} {val body e' : Expr}
    (h : tryFuseLetRotr env nm val body = some e') :
    isPlainExpr e' = (isPlainExpr val && isPlainExpr body) := by
  unfold tryFuseLetRotr at h
  cases hs1 : matchShiftConst env val with
  | none => simp [hs1] at h
  | some sh1 =>
    rcases sh1 with ⟨d1, x1, k1⟩
    rw [hs1] at h; dsimp only at h
    have hps1 := matchShiftConst_plain hs1
    split at h
    · cases h
    · split at h
      · next s2 val2 body2 =>
        split at h
        · cases h
        · cases hs2 : matchShiftConst env val2 with
          | none => simp [hs2] at h
          | some sh2 =>
            rcases sh2 with ⟨d2, x2, k2⟩
            rw [hs2] at h; dsimp only at h
            have hps2 := matchShiftConst_plain hs2
            split at h
            · cases h
            · next hne =>
              have hxEq : x1 = x2 := by
                by_contra hneq
                apply hne
                simp [beq_false_of_ne hneq]
              cases hrot : rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
              | none => simp [hrot] at h
              | some rotName =>
                rw [hrot] at h; dsimp only at h
                split at h
                · next y rhs rest =>
                  cases hor : matchOr rhs with
                  | none => simp [hor] at h
                  | some po =>
                    rcases po with ⟨o1, o2⟩
                    rw [hor] at h; dsimp only at h
                    have hpor := matchOr_plain hor
                    split at h
                    · next hcond =>
                      simp only [Option.some.injEq] at h; subst h
                      simp only [Bool.and_eq_true] at hcond
                      obtain ⟨ho1, ho2⟩ := isPlainExpr_of_isVarPair hcond.1.1
                      simp [letE, callE, isPlainExpr, isPlainList, hps1, hps2, hpor,
                        ho1, ho2, ← hxEq]
                    · cases h
                · cases hor : matchOr body2 with
                  | none => simp [hor] at h
                  | some po =>
                    rcases po with ⟨o1, o2⟩
                    rw [hor] at h; dsimp only at h
                    have hpor := matchOr_plain hor
                    split at h
                    · next hcond =>
                      simp only [Option.some.injEq] at h; subst h
                      obtain ⟨ho1, ho2⟩ := isPlainExpr_of_isVarPair hcond
                      simp [callE, isPlainExpr, isPlainList, hps1, hps2, hpor,
                        ho1, ho2, ← hxEq]
                    · cases h
      · cases h

private theorem tryFuseLetXorRotr4_plain {env : ConstEnv} {nm : String} {val body e' : Expr}
    (h : tryFuseLetXorRotr4 env nm val body = some e') :
    isPlainExpr e' = (isPlainExpr val && isPlainExpr body) := by
  unfold tryFuseLetXorRotr4 at h
  split at h
  · next a b s1 val1 s2 val2 body2 hx =>
    have hpx := matchXor_plain hx
    split at h
    · cases h
    · split at h
      · next d1 x1 k1 d2 x2 k2 hs1 hs2 =>
        have hps1 := matchShiftConst_plain hs1
        have hps2 := matchShiftConst_plain hs2
        split at h
        · cases h
        · next hne =>
          have hx1 : x1 = vE nm := by
            by_contra hneq; apply hne; simp [beq_false_of_ne hneq]
          have hx2 : x2 = vE nm := by
            by_contra hneq; apply hne; simp [beq_false_of_ne hneq]
          have hpx1 : isPlainExpr x1 = true := by rw [hx1]; rfl
          have hpx2 : isPlainExpr x2 = true := by rw [hx2]; rfl
          dsimp only at h
          cases hxr : xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
          | none => simp [hxr] at h
          | some xfn =>
            rw [hxr] at h; dsimp only at h
            split at h
            · next y rhs rest =>
              cases hor : matchOr rhs with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨o1, o2⟩
                rw [hor] at h; dsimp only at h
                have hpor := matchOr_plain hor
                split at h
                · next hcond =>
                  simp only [Option.some.injEq] at h; subst h
                  simp only [Bool.and_eq_true] at hcond
                  obtain ⟨ho1, ho2⟩ := isPlainExpr_of_isVarPair hcond.1.1.1
                  simp [letE, callE, isPlainExpr, isPlainList, hpx,
                    hps1, hps2, hpx1, hpx2, hpor, ho1, ho2, Bool.and_assoc]
                · cases h
            · cases hor : matchOr body2 with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨o1, o2⟩
                rw [hor] at h; dsimp only at h
                have hpor := matchOr_plain hor
                split at h
                · next hcond =>
                  simp only [Option.some.injEq] at h; subst h
                  obtain ⟨ho1, ho2⟩ := isPlainExpr_of_isVarPair hcond
                  simp [callE, isPlainExpr, isPlainList, hpx,
                    hps1, hps2, hpx1, hpx2, hpor, ho1, ho2]
                · cases h
      · cases h
  · cases h

private theorem tryFuseLetXorRotrHalf_plain {env : ConstEnv} {nm : String} {val body e' : Expr}
    (h : tryFuseLetXorRotrHalf env nm val body = some e') :
    isPlainExpr e' = (isPlainExpr val && isPlainExpr body) := by
  unfold tryFuseLetXorRotrHalf at h
  cases hx : matchXor val with
  | none => simp [hx] at h
  | some pab =>
    rcases pab with ⟨a, b⟩
    rw [hx] at h; dsimp only at h
    have hpx := matchXor_plain hx
    split at h
    · next y rhs rest =>
      cases hor : matchOr rhs with
      | none => simp [hor] at h
      | some po =>
        rcases po with ⟨e1, e2⟩
        rw [hor] at h; dsimp only at h
        have hpor := matchOr_plain hor
        cases hrp : matchRotPair env e1 e2 with
        | none => simp [hrp] at h
        | some tr =>
          rcases tr with ⟨x, kShr, kShl⟩
          rw [hrp] at h; dsimp only at h
          have hprp := matchRotPair_plain hrp
          split at h
          · cases h
          · next hne =>
            have hxv : x = vE nm := by
              by_contra hneq; apply hne; simp [beq_false_of_ne hneq]
            have hpxv : isPlainExpr x = true := by rw [hxv]; rfl
            cases hxr : xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at h
            | some xfn =>
              rw [hxr] at h; dsimp only at h
              simp only [Option.some.injEq] at h; subst h
              simp [letE, callE, isPlainExpr, isPlainList, hpx, hpor, hprp, hpxv, Bool.and_assoc]
    · cases hor : matchOr body with
      | none => simp [hor] at h
      | some po =>
        rcases po with ⟨e1, e2⟩
        rw [hor] at h; dsimp only at h
        have hpor := matchOr_plain hor
        cases hrp : matchRotPair env e1 e2 with
        | none => simp [hrp] at h
        | some tr =>
          rcases tr with ⟨x, kShr, kShl⟩
          rw [hrp] at h; dsimp only at h
          have hprp := matchRotPair_plain hrp
          split at h
          · cases h
          · next hne =>
            have hxv : x = vE nm := by
              by_contra hneq; apply hne; simp [beq_false_of_ne hneq]
            have hpxv : isPlainExpr x = true := by rw [hxv]; rfl
            cases hxr : xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at h
            | some xfn =>
              rw [hxr] at h; dsimp only at h
              simp only [Option.some.injEq] at h; subst h
              simp [callE, isPlainExpr, isPlainList, hpx, hpor, hprp, hpxv]

theorem tryFuseLet_plain {env : ConstEnv} {nm : String} {val body e' : Expr}
    (h : tryFuseLet env nm val body = some e') :
    isPlainExpr e' = (isPlainExpr val && isPlainExpr body) := by
  unfold tryFuseLet at h
  cases h1 : tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at h; simp only [Option.some.injEq] at h; subst h
    exact tryDropDeadConst_plain h1
  | none =>
    rw [h1] at h
    cases h2 : tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at h; simp only [Option.some.injEq] at h; subst h
      exact tryFuseLetAdd3_plain h2
    | none =>
      rw [h2] at h
      cases h3 : tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at h; simp only [Option.some.injEq] at h; subst h
        exact tryFuseLetRotr_plain h3
      | none =>
        rw [h3] at h
        cases h4 : tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at h; simp only [Option.some.injEq] at h; subst h
          exact tryFuseLetXorRotr4_plain h4
        | none =>
          rw [h4] at h
          exact tryFuseLetXorRotrHalf_plain h

mutual

/-- Phase 1 bottom-up algebraic fusion over `Aiur.Generic.Expr Nat`. -/
def fuseExpr (env : ConstEnv) : Expr → Expr
  | .literal x => .literal x
  | .var n => .var n
  | .global n t => .global n t
  | .tuple xs => .tuple (fuseList env xs)
  | .array xs => .array (fuseList env xs)
  | .repeat x n => .repeat (fuseExpr env x) n
  | .index x i => .index (fuseExpr env x) i
  | .slice x s e => .slice (fuseExpr env x) s e
  | .construct n ts c xs => .construct n ts c (fuseList env xs)
  | .constructAs ps t c xs => .constructAs ps t c (fuseList env xs)
  | .record h xs => .record h (fuseList env xs)
  | .member x f => .member (fuseExpr env x) f
  | .update ps xs => .update ps (fuseList env xs)
  | .builtin op xs => .builtin op (fuseList env xs)
  | .project x i => .project (fuseExpr env x) i
  | .store x => .store (fuseExpr env x)
  | .load x => .load (fuseExpr env x)
  | .hint t k ch => .hint t (fuseExpr env k) ch
  | .neg x => .neg (fuseExpr env x)
  | .binary op l r => .binary op (fuseExpr env l) (fuseExpr env r)
  | .control k b => .control k (fuseExpr env b)
  | .call n ts xs =>
    let xs' := fuseList env xs
    (tryFuseCall env n ts xs').getD (.call n ts xs')
  | .letValue p v b =>
    let v' := fuseExpr env v
    match p with
    | .bind nm =>
      let env' :=
        match extractU32Const? env v' with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      let b' := fuseExpr env' b
      (tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b')
    | _ =>
      let env' := envRemove (patBoundNames p) env
      .letValue p v' (fuseExpr env' b)
  | .matchValue s arms =>
    .matchValue (fuseExpr env s) (fuseArms env arms)

def fuseList (env : ConstEnv) : List Expr → List Expr
  | [] => []
  | x :: xs => fuseExpr env x :: fuseList env xs

def fuseArms (env : ConstEnv) : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest => (p, fuseExpr (envRemove (patBoundNames p) env) b) :: fuseArms env rest

end

mutual

theorem isPlainExpr_fuseExpr (env : ConstEnv) :
    ∀ (e : Expr), isPlainExpr (fuseExpr env e) = isPlainExpr e
  | .literal _ | .var _ | .global .. => rfl
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => by
    simp [fuseExpr, isPlainExpr, isPlainExpr_fuseExpr env x]
  | .control .. => by simp [fuseExpr, isPlainExpr]
  | .binary _ l r => by
    simp [fuseExpr, isPlainExpr, isPlainExpr_fuseExpr env l, isPlainExpr_fuseExpr env r]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp [fuseExpr, isPlainExpr, isPlainList_fuseList env xs]
  | .call n ts xs => by
    simp only [fuseExpr]
    cases hf : tryFuseCall env n ts (fuseList env xs) with
    | none => simp [isPlainExpr, isPlainList_fuseList env xs]
    | some e' =>
      simp only [Option.getD_some]
      rw [tryFuseCall_plain hf, isPlainList_fuseList env xs]
      rfl
  | .letValue p v b => by
    cases p with
    | bind nm =>
      simp only [fuseExpr]
      set env' : ConstEnv :=
        match extractU32Const? env (fuseExpr env v) with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      cases hf : tryFuseLet env nm (fuseExpr env v) (fuseExpr env' b) with
      | none =>
        simp [isPlainExpr, isPlainExpr_fuseExpr env v, isPlainExpr_fuseExpr env' b]
      | some e' =>
        simp only [Option.getD_some]
        rw [tryFuseLet_plain hf, isPlainExpr_fuseExpr env v, isPlainExpr_fuseExpr env' b]
        rfl
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [fuseExpr, isPlainExpr, isPlainExpr_fuseExpr env v,
        isPlainExpr_fuseExpr (envRemove (patBoundNames _) env) b]
  | .matchValue s arms => by
    simp [fuseExpr, isPlainExpr, isPlainExpr_fuseExpr env s, isPlainArms_fuseArms env arms]

theorem isPlainList_fuseList (env : ConstEnv) :
    ∀ (xs : List Expr), isPlainList (fuseList env xs) = isPlainList xs
  | [] => rfl
  | x :: xs => by simp [fuseList, isPlainList, isPlainExpr_fuseExpr env x, isPlainList_fuseList env xs]

theorem isPlainArms_fuseArms (env : ConstEnv) :
    ∀ (arms : List (Pat × Expr)), isPlainArms (fuseArms env arms) = isPlainArms arms
  | [] => rfl
  | (p, b) :: rest => by
    simp [fuseArms, isPlainArms, isPlainExpr_fuseExpr (envRemove (patBoundNames p) env) b,
      isPlainArms_fuseArms env rest]

end

/-! ## Phase 2: Constant Byte-Shuffle Shifts (`k ∈ {0, 8, 16, 24}`) -/

/-- Build an inline checked-byte permutation of `x : UInt32::U32` using a checked
zero byte obtained from `UInt8::from_fields(0, 0)`. Because `x` is evaluated
before binding `__peep_b` and `__peep_z` and the body references only those two
fresh locals, no outer binding can ever be captured; and because no `.global` is
used, `isPlainExpr` is strictly preserved (`= isPlainExpr x`). -/
def byteShuffleE (x : Expr) (slots : List (Option Nat)) : Expr :=
  let bName := "__peep_b"
  let zName := "__peep_z"
  let byteAt : Option Nat → Expr
    | some idx => .index (vE bName) idx
    | none => vE zName
  letE bName (callE "UInt32::to_bytes" [x]) <|
  .letValue (.tuple [.bind zName, .wildcard]) (callE "UInt8::from_fields" [litE 0, litE 0]) <|
  callE "UInt32::from_bytes" [.array (slots.map byteAt)]

/-- Zero-cost byte-shuffle right shift for `k ∈ {0, 8, 16, 24}`. -/
def byteShrE (k : Nat) (x : Expr) : Option Expr :=
  match k % 32 with
  | 0 => some x
  | 8 => some (byteShuffleE x [some 1, some 2, some 3, none])
  | 16 => some (byteShuffleE x [some 2, some 3, none, none])
  | 24 => some (byteShuffleE x [some 3, none, none, none])
  | _ => none

/-- Zero-cost byte-shuffle left shift for `k ∈ {0, 8, 16, 24}`. -/
def byteShlE (k : Nat) (x : Expr) : Option Expr :=
  match k % 32 with
  | 0 => some x
  | 8 => some (byteShuffleE x [none, some 0, some 1, some 2])
  | 16 => some (byteShuffleE x [none, none, some 0, some 1])
  | 24 => some (byteShuffleE x [none, none, none, some 0])
  | _ => none

theorem isPlainExpr_byteShuffleE (x : Expr) (slots : List (Option Nat)) :
    isPlainExpr (byteShuffleE x slots) = isPlainExpr x := by
  have hslots : ∀ l : List (Option Nat),
      isPlainList (l.map fun
        | some idx => .index (vE "__peep_b") idx
        | none => vE "__peep_z") = true := by
    intro l
    induction l with
    | nil => rfl
    | cons o tl ih =>
      cases o <;> simp [isPlainList, isPlainExpr, ih] <;> rfl
  simp [byteShuffleE, letE, callE, litE, isPlainExpr, isPlainList, hslots]

theorem byteShrE_plain {k : Nat} {x e' : Expr} (h : byteShrE k x = some e') :
    isPlainExpr e' = isPlainExpr x := by
  unfold byteShrE at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; exact isPlainExpr_byteShuffleE x _
  · simp only [Option.some.injEq] at h; subst h; exact isPlainExpr_byteShuffleE x _
  · simp only [Option.some.injEq] at h; subst h; exact isPlainExpr_byteShuffleE x _
  · cases h

theorem byteShlE_plain {k : Nat} {x e' : Expr} (h : byteShlE k x = some e') :
    isPlainExpr e' = isPlainExpr x := by
  unfold byteShlE at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; exact isPlainExpr_byteShuffleE x _
  · simp only [Option.some.injEq] at h; subst h; exact isPlainExpr_byteShuffleE x _
  · simp only [Option.some.injEq] at h; subst h; exact isPlainExpr_byteShuffleE x _
  · cases h

def tryLowerByteShift (env : ConstEnv) (name : String) (types : Option (List Lower.Ty))
    (args : List Expr) : Option Expr :=
  match types, args with
  | some [], [x, c] =>
    if isShrName name then
      (extractU32Const? env c).bind fun k => byteShrE k x
    else if isShlName name then
      (extractU32Const? env c).bind fun k => byteShlE k x
    else none
  | _, _ => none

theorem tryLowerByteShift_plain {env : ConstEnv} {name : String}
    {types : Option (List Lower.Ty)} {args : List Expr} {e' : Expr}
    (h : tryLowerByteShift env name types args = some e') :
    isPlainExpr e' = isPlainList args := by
  unfold tryLowerByteShift at h
  split at h
  · next x c =>
    split at h
    · cases hc : extractU32Const? env c with
      | none => simp [hc] at h
      | some k =>
        rw [hc] at h
        simp only [Option.bind_some] at h
        rw [byteShrE_plain h, isPlainList, isPlainList, isPlainList,
          isPlainExpr_of_extractU32Const? hc, Bool.and_true, Bool.and_true]
    · split at h
      · cases hc : extractU32Const? env c with
        | none => simp [hc] at h
        | some k =>
          rw [hc] at h
          simp only [Option.bind_some] at h
          rw [byteShlE_plain h, isPlainList, isPlainList, isPlainList,
            isPlainExpr_of_extractU32Const? hc, Bool.and_true, Bool.and_true]
      · cases h
  · cases h

mutual

/-- Phase 2 bottom-up lowering of constant `u32_shr`/`u32_shl` by `{0, 8, 16, 24}`
to inline byte shuffles. -/
def lowerByteShifts (env : ConstEnv) : Expr → Expr
  | .literal x => .literal x
  | .var n => .var n
  | .global n t => .global n t
  | .tuple xs => .tuple (lowerByteShiftsList env xs)
  | .array xs => .array (lowerByteShiftsList env xs)
  | .repeat x n => .repeat (lowerByteShifts env x) n
  | .index x i => .index (lowerByteShifts env x) i
  | .slice x s e => .slice (lowerByteShifts env x) s e
  | .construct n ts c xs => .construct n ts c (lowerByteShiftsList env xs)
  | .constructAs ps t c xs => .constructAs ps t c (lowerByteShiftsList env xs)
  | .record h xs => .record h (lowerByteShiftsList env xs)
  | .member x f => .member (lowerByteShifts env x) f
  | .update ps xs => .update ps (lowerByteShiftsList env xs)
  | .builtin op xs => .builtin op (lowerByteShiftsList env xs)
  | .project x i => .project (lowerByteShifts env x) i
  | .store x => .store (lowerByteShifts env x)
  | .load x => .load (lowerByteShifts env x)
  | .hint t k ch => .hint t (lowerByteShifts env k) ch
  | .neg x => .neg (lowerByteShifts env x)
  | .binary op l r => .binary op (lowerByteShifts env l) (lowerByteShifts env r)
  | .control k b => .control k (lowerByteShifts env b)
  | .call n ts xs =>
    let xs' := lowerByteShiftsList env xs
    (tryLowerByteShift env n ts xs').getD (.call n ts xs')
  | .letValue p v b =>
    let v' := lowerByteShifts env v
    match p with
    | .bind nm =>
      let env' :=
        match extractU32Const? env v' with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      .letValue (.bind nm) v' (lowerByteShifts env' b)
    | _ =>
      .letValue p v' (lowerByteShifts (envRemove (patBoundNames p) env) b)
  | .matchValue s arms =>
    .matchValue (lowerByteShifts env s) (lowerByteShiftsArms env arms)

def lowerByteShiftsList (env : ConstEnv) : List Expr → List Expr
  | [] => []
  | x :: xs => lowerByteShifts env x :: lowerByteShiftsList env xs

def lowerByteShiftsArms (env : ConstEnv) : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (p, lowerByteShifts (envRemove (patBoundNames p) env) b) :: lowerByteShiftsArms env rest

end

mutual

theorem isPlainExpr_lowerByteShifts (env : ConstEnv) :
    ∀ (e : Expr), isPlainExpr (lowerByteShifts env e) = isPlainExpr e
  | .literal _ | .var _ | .global .. => rfl
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => by
    simp [lowerByteShifts, isPlainExpr, isPlainExpr_lowerByteShifts env x]
  | .control .. => by simp [lowerByteShifts, isPlainExpr]
  | .binary _ l r => by
    simp [lowerByteShifts, isPlainExpr,
      isPlainExpr_lowerByteShifts env l, isPlainExpr_lowerByteShifts env r]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp [lowerByteShifts, isPlainExpr, isPlainList_lowerByteShifts env xs]
  | .call n ts xs => by
    simp only [lowerByteShifts]
    cases hf : tryLowerByteShift env n ts (lowerByteShiftsList env xs) with
    | none => simp [isPlainExpr, isPlainList_lowerByteShifts env xs]
    | some e' =>
      simp only [Option.getD_some]
      rw [tryLowerByteShift_plain hf, isPlainList_lowerByteShifts env xs]
      rfl
  | .letValue p v b => by
    cases p with
    | bind nm =>
      simp only [lowerByteShifts]
      set env' : ConstEnv :=
        match extractU32Const? env (lowerByteShifts env v) with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      simp [isPlainExpr, isPlainExpr_lowerByteShifts env v, isPlainExpr_lowerByteShifts env' b]
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [lowerByteShifts, isPlainExpr, isPlainExpr_lowerByteShifts env v,
        isPlainExpr_lowerByteShifts (envRemove (patBoundNames _) env) b]
  | .matchValue s arms => by
    simp [lowerByteShifts, isPlainExpr, isPlainExpr_lowerByteShifts env s,
      isPlainArms_lowerByteShifts env arms]

theorem isPlainList_lowerByteShifts (env : ConstEnv) :
    ∀ (xs : List Expr), isPlainList (lowerByteShiftsList env xs) = isPlainList xs
  | [] => rfl
  | x :: xs => by
    simp [lowerByteShiftsList, isPlainList,
      isPlainExpr_lowerByteShifts env x, isPlainList_lowerByteShifts env xs]

theorem isPlainArms_lowerByteShifts (env : ConstEnv) :
    ∀ (arms : List (Pat × Expr)), isPlainArms (lowerByteShiftsArms env arms) = isPlainArms arms
  | [] => rfl
  | (p, b) :: rest => by
    simp [lowerByteShiftsArms, isPlainArms,
      isPlainExpr_lowerByteShifts (envRemove (patBoundNames p) env) b,
      isPlainArms_lowerByteShifts env rest]

end

/-! ## Public Rewriter Entrypoints & Plainness Theorem -/

/-- Complete two-phase `UInt32` algebraic peephole rewriter over `Aiur.Generic.Expr Nat`. -/
def rewriteExpr (e : Expr) : Expr :=
  lowerByteShifts [] (fuseExpr [] e)

/-- Apply `rewriteExpr` to a lowered Formal Aiur function body. -/
def rewriteFn (f : Fn) : Fn :=
  { f with body := rewriteExpr f.body }

/-- Apply `rewriteFn` to every function in a lowered Formal Aiur program. -/
def rewriteProgram (prog : Aiur.Generic.Program Nat) : Aiur.Generic.Program Nat :=
  { prog with functions := prog.functions.map rewriteFn }

/-- **Exact plainness preservation**: `rewriteExpr` preserves `isPlainExpr` for
every expression `e` (both `true` and `false`!). -/
theorem isPlainExpr_rewriteExpr (e : Expr) : isPlainExpr (rewriteExpr e) = isPlainExpr e := by
  rw [rewriteExpr, isPlainExpr_lowerByteShifts, isPlainExpr_fuseExpr]

/-- Diagnostics summary counting fused `UInt32` primitives in a rewritten expression. -/
structure FusedCounts where
  add3 : Nat := 0
  rotr8 : Nat := 0
  rotr16 : Nat := 0
  xorRotr7 : Nat := 0
  xorRotr12 : Nat := 0
  fromBytes : Nat := 0
  remainingShr : Nat := 0
  remainingShl : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def FusedCounts.merge (a b : FusedCounts) : FusedCounts :=
  { add3 := a.add3 + b.add3
    rotr8 := a.rotr8 + b.rotr8
    rotr16 := a.rotr16 + b.rotr16
    xorRotr7 := a.xorRotr7 + b.xorRotr7
    xorRotr12 := a.xorRotr12 + b.xorRotr12
    fromBytes := a.fromBytes + b.fromBytes
    remainingShr := a.remainingShr + b.remainingShr
    remainingShl := a.remainingShl + b.remainingShl }

mutual

/-- Count fused `UInt32` calls and remaining general `u32_shr`/`u32_shl` calls in `e`. -/
def countFused : Expr → FusedCounts
  | .literal _ | .var _ | .global .. => {}
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => countFusedList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => countFused x
  | .binary _ l r => (countFused l).merge (countFused r)
  | .letValue _ v b => (countFused v).merge (countFused b)
  | .matchValue s arms => (countFused s).merge (countFusedArms arms)
  | .call nm _ xs =>
    let base : FusedCounts :=
      if nm == "UInt32::add3" then { add3 := 1 }
      else if nm == "UInt32::rotr8" then { rotr8 := 1 }
      else if nm == "UInt32::rotr16" then { rotr16 := 1 }
      else if nm == "UInt32::xor_rotr7" then { xorRotr7 := 1 }
      else if nm == "UInt32::xor_rotr12" then { xorRotr12 := 1 }
      else if nm == "UInt32::from_bytes" then { fromBytes := 1 }
      else if isShrName nm then { remainingShr := 1 }
      else if isShlName nm then { remainingShl := 1 }
      else {}
    base.merge (countFusedList xs)

def countFusedList : List Expr → FusedCounts
  | [] => {}
  | x :: xs => (countFused x).merge (countFusedList xs)

def countFusedArms : List (Pat × Expr) → FusedCounts
  | [] => {}
  | (_, b) :: rest => (countFused b).merge (countFusedArms rest)

end

/-! ## Pure `Nat` Bitwise & Byte-Packing Identities for `UInt32` -/

def rotr8Nat (x : Nat) : Nat := (x >>> 8) ||| ((x <<< 24) % U32.base)
def rotr16Nat (x : Nat) : Nat := (x >>> 16) ||| ((x <<< 16) % U32.base)
def rotr12Nat (x : Nat) : Nat := (x >>> 12) ||| ((x <<< 20) % U32.base)
def rotr7Nat (x : Nat) : Nat := (x >>> 7) ||| ((x <<< 25) % U32.base)

theorem add3_left_nat (a b c : Nat) :
    ((a + b) % U32.base + c) % U32.base = (a + b + c) % U32.base := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem add3_right_nat (a b c : Nat) :
    (a + (b + c) % U32.base) % U32.base = (a + b + c) % U32.base := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Helper: bit `i` of `a + b * 2^m` splits cleanly at `m` whenever `a < 2^m`. -/
theorem testBit_add_mul_two_pow {a b m : Nat} (ha : a < 2 ^ m) (i : Nat) :
    (a + b * 2 ^ m).testBit i = if i < m then a.testBit i else b.testBit (i - m) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < m
  · simp only [hi, ↓reduceIte]
    have hsplit : m = i + (m - i) := by omega
    have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add, ← hsplit]
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hdiv : (a + b * 2 ^ m) / 2 ^ i = a / 2 ^ i + b * 2 ^ (m - i) := by
      rw [hpow, show b * (2 ^ i * 2 ^ (m - i)) = (b * 2 ^ (m - i)) * 2 ^ i by ring]
      exact Nat.add_mul_div_right a (b * 2 ^ (m - i)) hpos
    rw [hdiv]
    have h2dvd : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := by
      have hmi : m - i = (m - i - 1) + 1 := by omega
      conv_lhs => rw [hmi]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (a / 2 ^ i + b * 2 ^ (m - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [h2dvd, show b * (2 * 2 ^ (m - i - 1)) = (b * 2 ^ (m - i - 1)) * 2 by ring,
        Nat.add_mul_mod_self_right]
    simp [hmod]
  · simp only [hi, ↓reduceIte]
    have hsplit : i = m + (i - m) := by omega
    have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← Nat.pow_add, ← hsplit]
    have hdiv1 : (a + b * 2 ^ m) / 2 ^ m = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

/-- Disjoint bit ranges combine identically under bitwise OR and addition. -/
theorem lor_eq_add_mul_two_pow {a b m : Nat} (ha : a < 2 ^ m) :
    a ||| (b * 2 ^ m) = a + b * 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_add_mul_two_pow ha]
  have hbm : (b * 2 ^ m).testBit i = if i < m then false else b.testBit (i - m) := by
    simpa using testBit_add_mul_two_pow (a := 0) (b := b) (m := m) (Nat.two_pow_pos m) i
  rw [hbm]
  by_cases hi : i < m
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hlt : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow hlt
    simp [ha0]

/-- Bitwise XOR distributes across disjoint bit ranges separated at `2^m`. -/
theorem xor_add_mul_two_pow {a b c d m : Nat} (ha : a < 2 ^ m) (hc : c < 2 ^ m) :
    Nat.xor (a + b * 2 ^ m) (c + d * 2 ^ m) = Nat.xor a c + Nat.xor b d * 2 ^ m := by
  have hxlt : Nat.xor a c < 2 ^ m := Nat.xor_lt_two_pow ha hc
  apply Nat.eq_of_testBit_eq
  intro i
  change ((a + b * 2 ^ m) ^^^ (c + d * 2 ^ m)).testBit i = _
  rw [Nat.testBit_xor, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hc,
    testBit_add_mul_two_pow hxlt]
  by_cases hi : i < m
  · simp only [hi, ↓reduceIte]
    exact (Nat.testBit_xor a c i).symm
  · simp only [hi, ↓reduceIte]
    exact (Nat.testBit_xor b d (i - m)).symm

theorem xor_pack {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (_ha3 : a3 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (_hb3 : b3 < 256) :
    Nat.xor (U32.pack a0 a1 a2 a3) (U32.pack b0 b1 b2 b3) =
      U32.pack (Nat.xor a0 b0) (Nat.xor a1 b1) (Nat.xor a2 b2) (Nat.xor a3 b3) := by
  have step : ∀ {x0 y0 x1 y1 : Nat}, x0 < 256 → y0 < 256 →
      Nat.xor (x0 + 256 * x1) (y0 + 256 * y1) = Nat.xor x0 y0 + 256 * Nat.xor x1 y1 := by
    intro x0 y0 x1 y1 hx0 hy0
    have h := xor_add_mul_two_pow (a := x0) (b := x1) (c := y0) (d := y1) (m := 8) hx0 hy0
    simpa [Nat.mul_comm] using h
  have hrw : ∀ x0 x1 x2 x3 : Nat,
      U32.pack x0 x1 x2 x3 = x0 + 256 * (x1 + 256 * (x2 + 256 * x3)) := by
    intro x0 x1 x2 x3; unfold U32.pack; ring
  rw [hrw a0 a1 a2 a3, hrw b0 b1 b2 b3, hrw,
    step ha0 hb0, step ha1 hb1, step ha2 hb2]

theorem shr8_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (_h1 : b1 < 256)
    (_h2 : b2 < 256) (_h3 : b3 < 256) :
    U32.pack b0 b1 b2 b3 >>> 8 = U32.pack b1 b2 b3 0 := by
  rw [Nat.shiftRight_eq_div_pow]; unfold U32.pack; omega

theorem shr16_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (_h2 : b2 < 256) (_h3 : b3 < 256) :
    U32.pack b0 b1 b2 b3 >>> 16 = U32.pack b2 b3 0 0 := by
  rw [Nat.shiftRight_eq_div_pow]; unfold U32.pack; omega

theorem shr24_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (_h3 : b3 < 256) :
    U32.pack b0 b1 b2 b3 >>> 24 = U32.pack b3 0 0 0 := by
  rw [Nat.shiftRight_eq_div_pow]; unfold U32.pack; omega

theorem shl8_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (_h3 : b3 < 256) :
    (U32.pack b0 b1 b2 b3 <<< 8) % U32.base = U32.pack 0 b0 b1 b2 := by
  rw [Nat.shiftLeft_eq]; unfold U32.pack U32.base; omega

theorem shl16_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (_h2 : b2 < 256) (_h3 : b3 < 256) :
    (U32.pack b0 b1 b2 b3 <<< 16) % U32.base = U32.pack 0 0 b0 b1 := by
  rw [Nat.shiftLeft_eq]; unfold U32.pack U32.base; omega

theorem shl24_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (_h1 : b1 < 256)
    (_h2 : b2 < 256) (_h3 : b3 < 256) :
    (U32.pack b0 b1 b2 b3 <<< 24) % U32.base = U32.pack 0 0 0 b0 := by
  rw [Nat.shiftLeft_eq]; unfold U32.pack U32.base; omega

theorem rotr8_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) :
    rotr8Nat (U32.pack b0 b1 b2 b3) = U32.pack b1 b2 b3 b0 := by
  unfold rotr8Nat
  rw [shr8_pack h0 h1 h2 h3, shl24_pack h0 h1 h2 h3]
  have ha : U32.pack b1 b2 b3 0 < 2 ^ 24 := by unfold U32.pack; omega
  have hb : U32.pack 0 0 0 b0 = b0 * 2 ^ 24 := by unfold U32.pack; ring
  rw [hb, lor_eq_add_mul_two_pow ha]
  unfold U32.pack; ring

theorem rotr16_pack {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) :
    rotr16Nat (U32.pack b0 b1 b2 b3) = U32.pack b2 b3 b0 b1 := by
  unfold rotr16Nat
  rw [shr16_pack h0 h1 h2 h3, shl16_pack h0 h1 h2 h3]
  have ha : U32.pack b2 b3 0 0 < 2 ^ 16 := by unfold U32.pack; omega
  have hb : U32.pack 0 0 b0 b1 = (b0 + 256 * b1) * 2 ^ 16 := by unfold U32.pack; ring
  rw [hb, lor_eq_add_mul_two_pow ha]
  unfold U32.pack; ring

theorem rotr12_pack {x0 x1 x2 x3 : Nat} (h0 : x0 < 256) (h1 : x1 < 256)
    (h2 : x2 < 256) (h3 : x3 < 256) :
    rotr12Nat (U32.pack x0 x1 x2 x3) =
      U32.pack
        (x1 / 16 + (x2 % 16) * 16)
        (x2 / 16 + (x3 % 16) * 16)
        (x3 / 16 + (x0 % 16) * 16)
        (x0 / 16 + (x1 % 16) * 16) := by
  unfold rotr12Nat
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  set x := U32.pack x0 x1 x2 x3
  have hx : x < U32.base := U32.pack_lt h0 h1 h2 h3
  have ha : x / 2 ^ 12 < 2 ^ 20 := by unfold U32.base at hx; omega
  have hshl : (x * 2 ^ 20) % U32.base = (x % 2 ^ 12) * 2 ^ 20 := by
    unfold U32.base; omega
  rw [hshl, lor_eq_add_mul_two_pow ha]
  unfold x U32.pack
  omega

theorem rotr7_pack {x0 x1 x2 x3 : Nat} (h0 : x0 < 256) (h1 : x1 < 256)
    (h2 : x2 < 256) (h3 : x3 < 256) :
    rotr7Nat (U32.pack x0 x1 x2 x3) =
      U32.pack
        (x0 / 128 + (x1 % 128) * 2)
        (x1 / 128 + (x2 % 128) * 2)
        (x2 / 128 + (x3 % 128) * 2)
        (x3 / 128 + (x0 % 128) * 2) := by
  unfold rotr7Nat
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  set x := U32.pack x0 x1 x2 x3
  have hx : x < U32.base := U32.pack_lt h0 h1 h2 h3
  have ha : x / 2 ^ 7 < 2 ^ 25 := by unfold U32.base at hx; omega
  have hshl : (x * 2 ^ 25) % U32.base = (x % 2 ^ 7) * 2 ^ 25 := by
    unfold U32.base; omega
  rw [hshl, lor_eq_add_mul_two_pow ha]
  unfold x U32.pack
  omega

theorem xor_rotr12_pack {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256) :
    let x0 := Nat.xor a0 b0
    let x1 := Nat.xor a1 b1
    let x2 := Nat.xor a2 b2
    let x3 := Nat.xor a3 b3
    rotr12Nat (Nat.xor (U32.pack a0 a1 a2 a3) (U32.pack b0 b1 b2 b3)) =
      U32.pack
        (x1 / 16 + (x2 % 16) * 16)
        (x2 / 16 + (x3 % 16) * 16)
        (x3 / 16 + (x0 % 16) * 16)
        (x0 / 16 + (x1 % 16) * 16) := by
  dsimp only
  rw [xor_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3]
  exact rotr12_pack
    (U8Facts.xor_lt_256 ha0 hb0) (U8Facts.xor_lt_256 ha1 hb1)
    (U8Facts.xor_lt_256 ha2 hb2) (U8Facts.xor_lt_256 ha3 hb3)

theorem xor_rotr7_pack {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256) :
    let x0 := Nat.xor a0 b0
    let x1 := Nat.xor a1 b1
    let x2 := Nat.xor a2 b2
    let x3 := Nat.xor a3 b3
    rotr7Nat (Nat.xor (U32.pack a0 a1 a2 a3) (U32.pack b0 b1 b2 b3)) =
      U32.pack
        (x0 / 128 + (x1 % 128) * 2)
        (x1 / 128 + (x2 % 128) * 2)
        (x2 / 128 + (x3 % 128) * 2)
        (x3 / 128 + (x0 % 128) * 2) := by
  dsimp only
  rw [xor_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3]
  exact rotr7_pack
    (U8Facts.xor_lt_256 ha0 hb0) (U8Facts.xor_lt_256 ha1 hb1)
    (U8Facts.xor_lt_256 ha2 hb2) (U8Facts.xor_lt_256 ha3 hb3)

/-! ## Operational `UInt32` Contracts & `EvalExpr` Soundness Lemmas -/

section Soundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Checked 32-bit word value: 4 little-endian byte fields `< 256` packing to `n`. -/
def isU32Val (n : Nat) (v : SourceValue F) : Prop :=
  ∃ b0 b1 b2 b3 : Nat,
    b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
    n = U32.pack b0 b1 b2 b3 ∧
    v = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]

omit [DecidableEq F] in
theorem isU32Val_lt {n : Nat} {v : SourceValue F} (h : isU32Val n v) : n < U32.base := by
  obtain ⟨_, _, _, _, h0, h1, h2, h3, rfl, _⟩ := h
  exact U32.pack_lt h0 h1 h2 h3

omit [DecidableEq F] in
theorem isU32Val_unique (comp : U32.Compatible F) {n m : Nat} {v : SourceValue F}
    (hn : isU32Val n v) (hm : isU32Val m v) : n = m := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := hn
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hv⟩ := hm
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hv
  have injByte : ∀ {x y : Nat}, x < 256 → y < 256 → (x : F) = (y : F) → x = y := by
    intro x y hx hy heq
    exact comp (by unfold U32.base; change x < 3 * 4294967296; omega)
      (by unfold U32.base; change y < 3 * 4294967296; omega) heq
  rw [injByte ha0 hb0 hv.1, injByte ha1 hb1 hv.2.1,
    injByte ha2 hb2 hv.2.2.1, injByte ha3 hb3 hv.2.2.2]

omit [DecidableEq F] in
theorem isU32Val_val_unique {n : Nat} {v1 v2 : SourceValue F}
    (h1 : isU32Val n v1) (h2 : isU32Val n v2) : v1 = v2 := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := h1
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hpack, rfl⟩ := h2
  unfold U32.pack at hpack
  have e0 : a0 = b0 := by omega
  have e1 : a1 = b1 := by omega
  have e2 : a2 = b2 := by omega
  have e3 : a3 = b3 := by omega
  subst e0; subst e1; subst e2; subst e3; rfl

/-- Operational contracts over `Aiur.Generic.SourceSemantics.EvalFn` for the
`Aiur.Library.U32` primitives and lowered `u32_shr`/`u32_shl` helpers. -/
structure U32Contracts (world : World F) : Prop where
  add : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::add" [wa, wb] h r h' →
    isU32Val ((a + b) % U32.base) r ∧ h' = h
  add3 : ∀ a b c wa wb wc h r h', isU32Val a wa → isU32Val b wb → isU32Val c wc →
    EvalFn world "UInt32::add3" [wa, wb, wc] h r h' →
    isU32Val ((a + b + c) % U32.base) r ∧ h' = h
  xor : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::xor" [wa, wb] h r h' →
    isU32Val (Nat.xor a b) r ∧ h' = h
  or : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::or" [wa, wb] h r h' →
    isU32Val (a ||| b) r ∧ h' = h
  rotr8 : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::rotr8" [wa] h r h' →
    isU32Val (rotr8Nat a) r ∧ h' = h
  rotr16 : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::rotr16" [wa] h r h' →
    isU32Val (rotr16Nat a) r ∧ h' = h
  xor_rotr7 : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::xor_rotr7" [wa, wb] h r h' →
    isU32Val (rotr7Nat (Nat.xor a b)) r ∧ h' = h
  xor_rotr12 : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::xor_rotr12" [wa, wb] h r h' →
    isU32Val (rotr12Nat (Nat.xor a b)) r ∧ h' = h
  to_bytes : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::to_bytes" [wa] h r h' →
    r = wa ∧ h' = h
  from_bytes : ∀ a wa h r h', isU32Val a wa →
    EvalFn world "UInt32::from_bytes" [wa] h r h' →
    r = wa ∧ h' = h
  u8_from_fields : ∀ v1 v2 h r h',
    EvalFn world "UInt8::from_fields" [v1, v2] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧
      v1 = .field (a : F) ∧ v2 = .field (b : F) ∧ r = .tuple [v1, v2]
  shr : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world (qualified "u32_shr") [wa, wb] h r h' →
    isU32Val (a >>> (b % 32)) r ∧ h' = h
  shl : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world (qualified "u32_shl") [wa, wb] h r h' →
    isU32Val ((a <<< (b % 32)) % U32.base) r ∧ h' = h

private theorem evalExpr_call3_inv {world : World F} {locals : Environment F Nat}
    {name : String} {a b c : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [a, b, c]) h r h') :
    ∃ va vb vc h1 h2 hm,
      EvalExpr world [] locals a h va h1 ∧
      EvalExpr world [] locals b h1 vb h2 ∧
      EvalExpr world [] locals c h2 vc hm ∧
      EvalFn world name [va, vb, vc] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with
  | cons ha ht1 =>
    cases ht1 with
    | cons hb ht2 =>
      cases ht2 with
      | cons hc ht3 =>
        cases ht3
        exact ⟨_, _, _, _, _, _, ha, hb, hc, hcal⟩

private theorem evalExpr_array4_inv {world : World F} {types : Types} {locals : Environment F Nat}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h3 ∧
      EvalExpr world types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, rfl⟩

/-! ### `EvalExpr` Soundness of Every Fused `UInt32` Peephole -/

/-- **Soundness of left-nested `add3` fusion**:
`UInt32::add3(a, b, c)` evaluates to the exact same `UInt32` value as
`UInt32::add(UInt32::add(a, b), c)`. -/
theorem evalExpr_add3_left_sound {world : World F} (C : U32Contracts world)
    {locals : Environment F Nat} {ea eb ec : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {na nb nc : Nat}
    (ev : EvalExpr world [] locals (.call "UInt32::add3" (some []) [ea, eb, ec]) h r h')
    (ha : ∀ v h1, EvalExpr world [] locals ea h v h1 → isU32Val na v ∧ h1 = h)
    (hb : ∀ v h1, EvalExpr world [] locals eb h v h1 → isU32Val nb v ∧ h1 = h)
    (hc : ∀ v h1, EvalExpr world [] locals ec h v h1 → isU32Val nc v ∧ h1 = h) :
    isU32Val (((na + nb) % U32.base + nc) % U32.base) r ∧ h' = h := by
  obtain ⟨va, vb, vc, h1, h2, hm, eva, evb, evc, hfn⟩ := evalExpr_call3_inv ev
  obtain ⟨hva, rfl⟩ := ha va h1 eva
  obtain ⟨hvb, rfl⟩ := hb vb h2 evb
  obtain ⟨hvc, rfl⟩ := hc vc hm evc
  obtain ⟨hr, rfl⟩ := C.add3 na nb nc va vb vc _ r h' hva hvb hvc hfn
  rw [add3_left_nat]
  exact ⟨hr, rfl⟩

/-- **Soundness of right-nested `add3` fusion**:
`UInt32::add3(a, b, c)` evaluates to the exact same `UInt32` value as
`UInt32::add(a, UInt32::add(b, c))`. -/
theorem evalExpr_add3_right_sound {world : World F} (C : U32Contracts world)
    {locals : Environment F Nat} {ea eb ec : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {na nb nc : Nat}
    (ev : EvalExpr world [] locals (.call "UInt32::add3" (some []) [ea, eb, ec]) h r h')
    (ha : ∀ v h1, EvalExpr world [] locals ea h v h1 → isU32Val na v ∧ h1 = h)
    (hb : ∀ v h1, EvalExpr world [] locals eb h v h1 → isU32Val nb v ∧ h1 = h)
    (hc : ∀ v h1, EvalExpr world [] locals ec h v h1 → isU32Val nc v ∧ h1 = h) :
    isU32Val ((na + (nb + nc) % U32.base) % U32.base) r ∧ h' = h := by
  obtain ⟨va, vb, vc, h1, h2, hm, eva, evb, evc, hfn⟩ := evalExpr_call3_inv ev
  obtain ⟨hva, rfl⟩ := ha va h1 eva
  obtain ⟨hvb, rfl⟩ := hb vb h2 evb
  obtain ⟨hvc, rfl⟩ := hc vc hm evc
  obtain ⟨hr, rfl⟩ := C.add3 na nb nc va vb vc _ r h' hva hvb hvc hfn
  rw [add3_right_nat]
  exact ⟨hr, rfl⟩

/-- **Soundness of `rotr16` fusion**:
`UInt32::rotr16(x)` evaluates to `(nx >>> 16) ||| ((nx <<< 16) % 2^32)`, matching
`UInt32::or(u32_shr(x, 16), u32_shl(x, 16))`. -/
theorem evalExpr_rotr16_sound {world : World F} (C : U32Contracts world)
    {locals : Environment F Nat} {ex : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {nx : Nat}
    (ev : EvalExpr world [] locals (.call "UInt32::rotr16" (some []) [ex]) h r h')
    (hx : ∀ v h1, EvalExpr world [] locals ex h v h1 → isU32Val nx v ∧ h1 = h) :
    isU32Val ((nx >>> 16) ||| ((nx <<< 16) % U32.base)) r ∧ h' = h := by
  obtain ⟨vx, hm, evx, hfn⟩ := evalExpr_call1_inv ev
  obtain ⟨hvx, rfl⟩ := hx vx hm evx
  exact C.rotr16 nx vx _ r h' hvx hfn

/-- **Soundness of `rotr8` fusion**:
`UInt32::rotr8(x)` evaluates to `(nx >>> 8) ||| ((nx <<< 24) % 2^32)`, matching
`UInt32::or(u32_shr(x, 8), u32_shl(x, 24))`. -/
theorem evalExpr_rotr8_sound {world : World F} (C : U32Contracts world)
    {locals : Environment F Nat} {ex : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {nx : Nat}
    (ev : EvalExpr world [] locals (.call "UInt32::rotr8" (some []) [ex]) h r h')
    (hx : ∀ v h1, EvalExpr world [] locals ex h v h1 → isU32Val nx v ∧ h1 = h) :
    isU32Val ((nx >>> 8) ||| ((nx <<< 24) % U32.base)) r ∧ h' = h := by
  obtain ⟨vx, hm, evx, hfn⟩ := evalExpr_call1_inv ev
  obtain ⟨hvx, rfl⟩ := hx vx hm evx
  exact C.rotr8 nx vx _ r h' hvx hfn

/-- **Soundness of `xor_rotr12` fusion**:
`UInt32::xor_rotr12(a, b)` evaluates to
`((na ^^^ nb) >>> 12) ||| (((na ^^^ nb) <<< 20) % 2^32)`, matching
`UInt32::or(u32_shr(UInt32::xor(a, b), 12), u32_shl(UInt32::xor(a, b), 20))`. -/
theorem evalExpr_xor_rotr12_sound {world : World F} (C : U32Contracts world)
    {locals : Environment F Nat} {ea eb : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {na nb : Nat}
    (ev : EvalExpr world [] locals (.call "UInt32::xor_rotr12" (some []) [ea, eb]) h r h')
    (ha : ∀ v h1, EvalExpr world [] locals ea h v h1 → isU32Val na v ∧ h1 = h)
    (hb : ∀ v h1, EvalExpr world [] locals eb h v h1 → isU32Val nb v ∧ h1 = h) :
    isU32Val ((Nat.xor na nb >>> 12) ||| ((Nat.xor na nb <<< 20) % U32.base)) r ∧ h' = h := by
  obtain ⟨va, vb, h1, hm, eva, evb, hfn⟩ := evalExpr_call2_inv ev
  obtain ⟨hva, rfl⟩ := ha va h1 eva
  obtain ⟨hvb, rfl⟩ := hb vb hm evb
  exact C.xor_rotr12 na nb va vb _ r h' hva hvb hfn

/-- **Soundness of `xor_rotr7` fusion**:
`UInt32::xor_rotr7(a, b)` evaluates to
`((na ^^^ nb) >>> 7) ||| (((na ^^^ nb) <<< 25) % 2^32)`, matching
`UInt32::or(u32_shr(UInt32::xor(a, b), 7), u32_shl(UInt32::xor(a, b), 25))`. -/
theorem evalExpr_xor_rotr7_sound {world : World F} (C : U32Contracts world)
    {locals : Environment F Nat} {ea eb : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {na nb : Nat}
    (ev : EvalExpr world [] locals (.call "UInt32::xor_rotr7" (some []) [ea, eb]) h r h')
    (ha : ∀ v h1, EvalExpr world [] locals ea h v h1 → isU32Val na v ∧ h1 = h)
    (hb : ∀ v h1, EvalExpr world [] locals eb h v h1 → isU32Val nb v ∧ h1 = h) :
    isU32Val ((Nat.xor na nb >>> 7) ||| ((Nat.xor na nb <<< 25) % U32.base)) r ∧ h' = h := by
  obtain ⟨va, vb, h1, hm, eva, evb, hfn⟩ := evalExpr_call2_inv ev
  obtain ⟨hva, rfl⟩ := ha va h1 eva
  obtain ⟨hvb, rfl⟩ := hb vb hm evb
  exact C.xor_rotr7 na nb va vb _ r h' hva hvb hfn

private def pickByte (b0 b1 b2 b3 : Nat) : Option Nat → Nat
  | some 0 => b0
  | some 1 => b1
  | some 2 => b2
  | some 3 => b3
  | _ => 0

/-- Helper inverting a 4-slot `byteShuffleE` expression specialized to field `F`. -/
private theorem evalExpr_byteShuffleE_inv {world : World F} (C : U32Contracts world)
    (comp : U32.Compatible F) {locals : Environment F Nat} {ex : Aiur.Generic.Expr F}
    {s0 s1 s2 s3 : Option Nat} {h h' : Heap F} {r : SourceValue F} {nx : Nat}
    (hx : ∀ v h1, EvalExpr world [] locals ex h v h1 → isU32Val nx v ∧ h1 = h)
    (ev : EvalExpr world [] locals
      (.letValue (.bind "__peep_b") (.call "UInt32::to_bytes" (some []) [ex])
        (.letValue (.tuple [.bind "__peep_z", .wildcard])
          (.call "UInt8::from_fields" (some []) [.literal (0 : F), .literal (0 : F)])
          (.call "UInt32::from_bytes" (some [])
            [.array [
              match s0 with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z",
              match s1 with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z",
              match s2 with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z",
              match s3 with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z"]])))
      h r h') :
    ∃ b0 b1 b2 b3 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      nx = U32.pack b0 b1 b2 b3 ∧
      (s0.all (· < 4) = true → s1.all (· < 4) = true → s2.all (· < 4) = true → s3.all (· < 4) = true →
        isU32Val (U32.pack (pickByte b0 b1 b2 b3 s0) (pickByte b0 b1 b2 b3 s1)
          (pickByte b0 b1 b2 b3 s2) (pickByte b0 b1 b2 b3 s3)) r ∧ h' = h) := by
  obtain ⟨vb, h1, evTb, evRest1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨vx, h0', evx, hfnTb⟩ := evalExpr_call1_inv evTb
  obtain ⟨hvx, rfl⟩ := hx vx h0' evx
  obtain ⟨rfl, rfl⟩ := C.to_bytes nx vx _ vb h1 hvx hfnTb
  obtain ⟨vz, vw, h2, evZ, evRest2⟩ := evalExpr_let_tuple2_wild_inv evRest1
  obtain ⟨v0, v1, hz1, hz2, evL0, evL1, hfnZ⟩ := evalExpr_call2_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL1
  obtain ⟨rfl, a0, a1, _ha0, _ha1, hfa0, _hfa1, htupZ⟩ := C.u8_from_fields _ _ _ _ _ hfnZ
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupZ
  obtain ⟨rfl, _⟩ := htupZ
  have ha0Zero : a0 = 0 := by
    have heq : ((0 : Nat) : F) = (a0 : F) := by simpa [Value.field.injEq] using hfa0
    exact (comp (by unfold U32.base; change 0 < 3 * 4294967296; omega)
      (by unfold U32.base; change a0 < 3 * 4294967296; omega) heq).symm
  subst ha0Zero
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hnx, rfl⟩ := hvx
  obtain ⟨varr, h3, evArr, hfnFb⟩ := evalExpr_call1_inv evRest2
  obtain ⟨w0, w1, w2, w3, ha1, ha2, ha3, ev0, ev1, ev2, ev3, rfl⟩ := evalExpr_array4_inv evArr
  refine ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hnx, ?_⟩
  intro hs0 hs1 hs2 hs3
  have evalSlot : ∀ (s : Option Nat) (hf : Heap F) (w : SourceValue F) (hf' : Heap F),
      EvalExpr world []
        (("__peep_z", Value.field (0 : F)) ::
          ("__peep_b", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) ::
          locals)
        (match s with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z")
        hf w hf' →
      s.all (· < 4) = true →
      w = .field ((pickByte b0 b1 b2 b3 s : Nat) : F) ∧ hf' = hf := by
    intro s hf w hf' evs hi
    cases s with
    | none =>
      obtain ⟨hlook, rfl⟩ := evalExpr_var_inv evs
      simp at hlook
      exact ⟨by simpa [pickByte, Nat.cast_zero] using hlook.symm, rfl⟩
    | some idx =>
      obtain ⟨vv, evv, hproj⟩ := evalExpr_index_inv evs
      obtain ⟨hlook, rfl⟩ := evalExpr_var_inv evv
      simp at hlook
      subst hlook
      simp only [Option.all_some, decide_eq_true_eq] at hi
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
        · simp [Aiur.projectValue] at hproj
          exact ⟨by simpa [pickByte] using hproj.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalSlot s0 _ w0 ha1 ev0 hs0
  obtain ⟨rfl, rfl⟩ := evalSlot s1 _ w1 ha2 ev1 hs1
  obtain ⟨rfl, rfl⟩ := evalSlot s2 _ w2 ha3 ev2 hs2
  obtain ⟨rfl, rfl⟩ := evalSlot s3 _ w3 h3 ev3 hs3
  have pickLt : ∀ (s : Option Nat), pickByte b0 b1 b2 b3 s < 256 := by
    intro s
    cases s with
    | none => simp [pickByte]
    | some idx => rcases idx with _ | _ | _ | _ | _ <;> simp [pickByte] <;> omega
  have hU32Arr : isU32Val
      (U32.pack (pickByte b0 b1 b2 b3 s0) (pickByte b0 b1 b2 b3 s1)
        (pickByte b0 b1 b2 b3 s2) (pickByte b0 b1 b2 b3 s3))
      (.tuple [
        .field ((pickByte b0 b1 b2 b3 s0 : Nat) : F),
        .field ((pickByte b0 b1 b2 b3 s1 : Nat) : F),
        .field ((pickByte b0 b1 b2 b3 s2 : Nat) : F),
        .field ((pickByte b0 b1 b2 b3 s3 : Nat) : F)]) :=
    ⟨_, _, _, _, pickLt s0, pickLt s1, pickLt s2, pickLt s3, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := C.from_bytes _ _ _ _ _ hU32Arr hfnFb
  exact ⟨hU32Arr, rfl⟩

/-- **Soundness of constant byte-shuffle right shifts** (`k ∈ {0, 8, 16, 24}`):
evaluating `byteShrE k x` (mapped into field `F`) yields `isU32Val (nx >>> (k % 32)) r`
with unchanged heap. -/
theorem evalExpr_byteShr_sound {world : World F} (C : U32Contracts world)
    (comp : U32.Compatible F) {locals : Environment F Nat} {x e' : Expr} {k : Nat}
    {h h' : Heap F} {r : SourceValue F} {nx : Nat}
    (hshr : byteShrE k x = some e')
    (hx : ∀ v h1, EvalExpr world [] locals (x.map Nat.cast) h v h1 → isU32Val nx v ∧ h1 = h)
    (ev : EvalExpr world [] locals (e'.map Nat.cast) h r h') :
    isU32Val (nx >>> (k % 32)) r ∧ h' = h := by
  unfold byteShrE at hshr
  split at hshr
  · next h0 =>
    simp only [Option.some.injEq] at hshr; subst hshr
    rw [h0, Nat.shiftRight_zero]
    exact hx r h' ev
  · next h8 =>
    simp only [Option.some.injEq] at hshr; subst hshr
    rw [h8]
    simp only [byteShuffleE, letE, callE, litE, vE, List.map, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Nat.cast_zero] at ev
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hres⟩ :=
      evalExpr_byteShuffleE_inv C comp (s0 := some 1) (s1 := some 2) (s2 := some 3) (s3 := none) hx ev
    obtain ⟨hu, rfl⟩ := hres rfl rfl rfl rfl
    rw [shr8_pack hb0 hb1 hb2 hb3]
    exact ⟨hu, rfl⟩
  · next h16 =>
    simp only [Option.some.injEq] at hshr; subst hshr
    rw [h16]
    simp only [byteShuffleE, letE, callE, litE, vE, List.map, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Nat.cast_zero] at ev
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hres⟩ :=
      evalExpr_byteShuffleE_inv C comp (s0 := some 2) (s1 := some 3) (s2 := none) (s3 := none) hx ev
    obtain ⟨hu, rfl⟩ := hres rfl rfl rfl rfl
    rw [shr16_pack hb0 hb1 hb2 hb3]
    exact ⟨hu, rfl⟩
  · next h24 =>
    simp only [Option.some.injEq] at hshr; subst hshr
    rw [h24]
    simp only [byteShuffleE, letE, callE, litE, vE, List.map, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Nat.cast_zero] at ev
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hres⟩ :=
      evalExpr_byteShuffleE_inv C comp (s0 := some 3) (s1 := none) (s2 := none) (s3 := none) hx ev
    obtain ⟨hu, rfl⟩ := hres rfl rfl rfl rfl
    rw [shr24_pack hb0 hb1 hb2 hb3]
    exact ⟨hu, rfl⟩
  · cases hshr

/-- **Soundness of constant byte-shuffle left shifts** (`k ∈ {0, 8, 16, 24}`):
evaluating `byteShlE k x` (mapped into field `F`) yields
`isU32Val ((nx <<< (k % 32)) % 2^32) r` with unchanged heap. -/
theorem evalExpr_byteShl_sound {world : World F} (C : U32Contracts world)
    (comp : U32.Compatible F) {locals : Environment F Nat} {x e' : Expr} {k : Nat}
    {h h' : Heap F} {r : SourceValue F} {nx : Nat}
    (hshl : byteShlE k x = some e')
    (hx : ∀ v h1, EvalExpr world [] locals (x.map Nat.cast) h v h1 → isU32Val nx v ∧ h1 = h)
    (ev : EvalExpr world [] locals (e'.map Nat.cast) h r h') :
    isU32Val ((nx <<< (k % 32)) % U32.base) r ∧ h' = h := by
  unfold byteShlE at hshl
  split at hshl
  · next h0 =>
    simp only [Option.some.injEq] at hshl; subst hshl
    obtain ⟨hu, rfl⟩ := hx r h' ev
    rw [h0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (isU32Val_lt hu)]
    exact ⟨hu, rfl⟩
  · next h8 =>
    simp only [Option.some.injEq] at hshl; subst hshl
    rw [h8]
    simp only [byteShuffleE, letE, callE, litE, vE, List.map, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Nat.cast_zero] at ev
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hres⟩ :=
      evalExpr_byteShuffleE_inv C comp (s0 := none) (s1 := some 0) (s2 := some 1) (s3 := some 2) hx ev
    obtain ⟨hu, rfl⟩ := hres rfl rfl rfl rfl
    rw [shl8_pack hb0 hb1 hb2 hb3]
    exact ⟨hu, rfl⟩
  · next h16 =>
    simp only [Option.some.injEq] at hshl; subst hshl
    rw [h16]
    simp only [byteShuffleE, letE, callE, litE, vE, List.map, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Nat.cast_zero] at ev
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hres⟩ :=
      evalExpr_byteShuffleE_inv C comp (s0 := none) (s1 := none) (s2 := some 0) (s3 := some 1) hx ev
    obtain ⟨hu, rfl⟩ := hres rfl rfl rfl rfl
    rw [shl16_pack hb0 hb1 hb2 hb3]
    exact ⟨hu, rfl⟩
  · next h24 =>
    simp only [Option.some.injEq] at hshl; subst hshl
    rw [h24]
    simp only [byteShuffleE, letE, callE, litE, vE, List.map, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Nat.cast_zero] at ev
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, hres⟩ :=
      evalExpr_byteShuffleE_inv C comp (s0 := none) (s1 := none) (s2 := none) (s3 := some 0) hx ev
    obtain ⟨hu, rfl⟩ := hres rfl rfl rfl rfl
    rw [shl24_pack hb0 hb1 hb2 hb3]
    exact ⟨hu, rfl⟩
  · cases hshl

/-! ### Library Body Bridge Theorems (`Aiur.Library.U32` → `U32Contracts`) -/

/-- Exact body of `UInt32::rotr8(a)` from `Aiur.Library.U32`. -/
def u32Rotr8Body : Aiur.Generic.Expr F :=
  .array [.index (.var "a") 1, .index (.var "a") 2, .index (.var "a") 3, .index (.var "a") 0]

/-- Exact body of `UInt32::rotr16(a)` from `Aiur.Library.U32`. -/
def u32Rotr16Body : Aiur.Generic.Expr F :=
  .array [.index (.var "a") 2, .index (.var "a") 3, .index (.var "a") 0, .index (.var "a") 1]

/-- Exact body of `UInt32::xor_rotr7(a, b)` from `Aiur.Library.U32`. -/
def u32XorRotr7Body : Aiur.Generic.Expr F :=
  .letValue (.bind "p0") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "p1") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "p2") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "p3") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 3, .index (.var "b") 3]) <|
  .array [
    .call "UInt8::join7" (some []) [.var "p0", .var "p1"],
    .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
    .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
    .call "UInt8::join7" (some []) [.var "p3", .var "p0"]]

/-- Exact body of `UInt32::xor_rotr12(a, b)` from `Aiur.Library.U32`. -/
def u32XorRotr12Body : Aiur.Generic.Expr F :=
  .letValue (.bind "p0") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "p1") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "p2") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "p3") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 3, .index (.var "b") 3]) <|
  .array [
    .call "UInt8::join4" (some []) [.var "p1", .var "p2"],
    .call "UInt8::join4" (some []) [.var "p2", .var "p3"],
    .call "UInt8::join4" (some []) [.var "p3", .var "p0"],
    .call "UInt8::join4" (some []) [.var "p0", .var "p1"]]

/-- `UInt32::rotr8` library body satisfies its `U32Contracts.rotr8` contract. -/
theorem u32Rotr8_contract_of_body {world : World F}
    (hfn : WorldHasFn world "UInt32::rotr8" ["a"] u32Rotr8Body)
    {a : Nat} {wa : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ha : isU32Val a wa) (ev : EvalFn world "UInt32::rotr8" [wa] h r h') :
    isU32Val (rotr8Nat a) r ∧ h' = h := by
  obtain ⟨_, evBody⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := ha
  obtain ⟨v0, v1, v2, v3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evBody
  obtain ⟨u0, eu0, hp0⟩ := evalExpr_index_inv e0
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv eu0
  simp at hl0; subst hl0; simp [Aiur.projectValue] at hp0; subst hp0
  obtain ⟨u1, eu1, hp1⟩ := evalExpr_index_inv e1
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv eu1
  simp at hl1; subst hl1; simp [Aiur.projectValue] at hp1; subst hp1
  obtain ⟨u2, eu2, hp2⟩ := evalExpr_index_inv e2
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv eu2
  simp at hl2; subst hl2; simp [Aiur.projectValue] at hp2; subst hp2
  obtain ⟨u3, eu3, hp3⟩ := evalExpr_index_inv e3
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv eu3
  simp at hl3; subst hl3; simp [Aiur.projectValue] at hp3; subst hp3
  rw [rotr8_pack hb0 hb1 hb2 hb3]
  exact ⟨⟨b1, b2, b3, b0, hb1, hb2, hb3, hb0, rfl, rfl⟩, rfl⟩

/-- `UInt32::rotr16` library body satisfies its `U32Contracts.rotr16` contract. -/
theorem u32Rotr16_contract_of_body {world : World F}
    (hfn : WorldHasFn world "UInt32::rotr16" ["a"] u32Rotr16Body)
    {a : Nat} {wa : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ha : isU32Val a wa) (ev : EvalFn world "UInt32::rotr16" [wa] h r h') :
    isU32Val (rotr16Nat a) r ∧ h' = h := by
  obtain ⟨_, evBody⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := ha
  obtain ⟨v0, v1, v2, v3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evBody
  obtain ⟨u0, eu0, hp0⟩ := evalExpr_index_inv e0
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv eu0
  simp at hl0; subst hl0; simp [Aiur.projectValue] at hp0; subst hp0
  obtain ⟨u1, eu1, hp1⟩ := evalExpr_index_inv e1
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv eu1
  simp at hl1; subst hl1; simp [Aiur.projectValue] at hp1; subst hp1
  obtain ⟨u2, eu2, hp2⟩ := evalExpr_index_inv e2
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv eu2
  simp at hl2; subst hl2; simp [Aiur.projectValue] at hp2; subst hp2
  obtain ⟨u3, eu3, hp3⟩ := evalExpr_index_inv e3
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv eu3
  simp at hl3; subst hl3; simp [Aiur.projectValue] at hp3; subst hp3
  rw [rotr16_pack hb0 hb1 hb2 hb3]
  exact ⟨⟨b2, b3, b0, b1, hb2, hb3, hb0, hb1, rfl, rfl⟩, rfl⟩

private theorem evalExpr_call_var2_inv {world : World F} {locals : Environment F Nat}
    {name x y : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [.var x, .var y]) h r h') :
    ∃ vx vy,
      locals.find? (·.1 == x) = some (x, vx) ∧
      locals.find? (·.1 == y) = some (y, vy) ∧
      EvalFn world name [vx, vy] h r h' := by
  obtain ⟨vx, vy, h1, h2, evx, evy, hfn⟩ := evalExpr_call2_inv ev
  obtain ⟨hlx, rfl⟩ := evalExpr_var_inv evx
  obtain ⟨hly, rfl⟩ := evalExpr_var_inv evy
  exact ⟨vx, vy, hlx, hly, hfn⟩

/-- `UInt32::xor_rotr7` library body satisfies `U32Contracts.xor_rotr7` given the
byte-split/join contracts of `UInt8::xor_split7` and `UInt8::join7`. -/
theorem u32XorRotr7_contract_of_body {world : World F}
    (hfn : WorldHasFn world "UInt32::xor_rotr7" ["a", "b"] u32XorRotr7Body)
    (hSplit7 : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
      EvalFn world "UInt8::xor_split7" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                            .field (((Nat.xor a b % 128) * 2 : Nat) : F)])
    (hJoin7 : ∀ (x y : Nat) h r h', x < 256 → y < 256 →
      EvalFn world "UInt8::join7"
        [.tuple [.field ((x / 128 : Nat) : F), .field (((x % 128) * 2 : Nat) : F)],
         .tuple [.field ((y / 128 : Nat) : F), .field (((y % 128) * 2 : Nat) : F)]] h r h' →
      h' = h ∧ r = .field ((x / 128 + (y % 128) * 2 : Nat) : F))
    {a b : Nat} {wa wb : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (ev : EvalFn world "UInt32::xor_rotr7" [wa, wb] h r h') :
    isU32Val (rotr7Nat (Nat.xor a b)) r ∧ h' = h := by
  obtain ⟨_, evBody⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  obtain ⟨p0, h1, evp0, evRest1⟩ := evalExpr_let_bind_inv evBody
  obtain ⟨va0, vb0, h0a, h0b, eva0, evb0, hfn0⟩ := evalExpr_call2_inv evp0
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva0; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb0; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit7 a0 b0 _ p0 h1 ha0 hb0 hfn0
  obtain ⟨p1, h2, evp1, evRest2⟩ := evalExpr_let_bind_inv evRest1
  obtain ⟨va1, vb1, h1a, h1b, eva1, evb1, hfn1⟩ := evalExpr_call2_inv evp1
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva1; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb1; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit7 a1 b1 _ p1 h2 ha1 hb1 hfn1
  obtain ⟨p2, h3, evp2, evRest3⟩ := evalExpr_let_bind_inv evRest2
  obtain ⟨va2, vb2, h2a, h2b, eva2, evb2, hfn2⟩ := evalExpr_call2_inv evp2
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva2; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb2; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit7 a2 b2 _ p2 h3 ha2 hb2 hfn2
  obtain ⟨p3, h4, evp3, evRest4⟩ := evalExpr_let_bind_inv evRest3
  obtain ⟨va3, vb3, h3a, h3b, eva3, evb3, hfn3⟩ := evalExpr_call2_inv evp3
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva3; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb3; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit7 a3 b3 _ p3 h4 ha3 hb3 hfn3
  obtain ⟨w0, w1, w2, w3, hj1, hj2, hj3, evj0, evj1, evj2, evj3, rfl⟩ := evalExpr_array4_inv evRest4
  have hx0 := U8Facts.xor_lt_256 ha0 hb0
  have hx1 := U8Facts.xor_lt_256 ha1 hb1
  have hx2 := U8Facts.xor_lt_256 ha2 hb2
  have hx3 := U8Facts.xor_lt_256 ha3 hb3
  obtain ⟨q0, q1, hl0, hl1, hf0⟩ := evalExpr_call_var2_inv evj0
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin7 _ _ _ w0 hj1 hx0 hx1 (by simpa using hf0)
  obtain ⟨q0, q1, hl0, hl1, hf1⟩ := evalExpr_call_var2_inv evj1
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin7 _ _ _ w1 hj2 hx1 hx2 (by simpa using hf1)
  obtain ⟨q0, q1, hl0, hl1, hf2⟩ := evalExpr_call_var2_inv evj2
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin7 _ _ _ w2 hj3 hx2 hx3 (by simpa using hf2)
  obtain ⟨q0, q1, hl0, hl1, hf3⟩ := evalExpr_call_var2_inv evj3
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin7 _ _ _ w3 h' hx3 hx0 (by simpa using hf3)
  rw [xor_rotr7_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3]
  exact ⟨⟨_, _, _, _,
    U32.joined_seven_bits_lt hx0 hx1, U32.joined_seven_bits_lt hx1 hx2,
    U32.joined_seven_bits_lt hx2 hx3, U32.joined_seven_bits_lt hx3 hx0, rfl, rfl⟩, rfl⟩

/-- `UInt32::xor_rotr12` library body satisfies `U32Contracts.xor_rotr12` given
the byte-split/join contracts of `UInt8::xor_split4` and `UInt8::join4`. -/
theorem u32XorRotr12_contract_of_body {world : World F}
    (hfn : WorldHasFn world "UInt32::xor_rotr12" ["a", "b"] u32XorRotr12Body)
    (hSplit4 : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
      EvalFn world "UInt8::xor_split4" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                            .field (((Nat.xor a b % 16) * 16 : Nat) : F)])
    (hJoin4 : ∀ (x y : Nat) h r h', x < 256 → y < 256 →
      EvalFn world "UInt8::join4"
        [.tuple [.field ((x / 16 : Nat) : F), .field (((x % 16) * 16 : Nat) : F)],
         .tuple [.field ((y / 16 : Nat) : F), .field (((y % 16) * 16 : Nat) : F)]] h r h' →
      h' = h ∧ r = .field ((x / 16 + (y % 16) * 16 : Nat) : F))
    {a b : Nat} {wa wb : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (ev : EvalFn world "UInt32::xor_rotr12" [wa, wb] h r h') :
    isU32Val (rotr12Nat (Nat.xor a b)) r ∧ h' = h := by
  obtain ⟨_, evBody⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  obtain ⟨p0, h1, evp0, evRest1⟩ := evalExpr_let_bind_inv evBody
  obtain ⟨va0, vb0, h0a, h0b, eva0, evb0, hfn0⟩ := evalExpr_call2_inv evp0
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva0; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb0; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit4 a0 b0 _ p0 h1 ha0 hb0 hfn0
  obtain ⟨p1, h2, evp1, evRest2⟩ := evalExpr_let_bind_inv evRest1
  obtain ⟨va1, vb1, h1a, h1b, eva1, evb1, hfn1⟩ := evalExpr_call2_inv evp1
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva1; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb1; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit4 a1 b1 _ p1 h2 ha1 hb1 hfn1
  obtain ⟨p2, h3, evp2, evRest3⟩ := evalExpr_let_bind_inv evRest2
  obtain ⟨va2, vb2, h2a, h2b, eva2, evb2, hfn2⟩ := evalExpr_call2_inv evp2
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva2; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb2; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit4 a2 b2 _ p2 h3 ha2 hb2 hfn2
  obtain ⟨p3, h4, evp3, evRest4⟩ := evalExpr_let_bind_inv evRest3
  obtain ⟨va3, vb3, h3a, h3b, eva3, evb3, hfn3⟩ := evalExpr_call2_inv evp3
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv eva3; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨u, eu, hpu⟩ := evalExpr_index_inv evb3; obtain ⟨hl, rfl⟩ := evalExpr_var_inv eu
  simp at hl; subst hl; simp [Aiur.projectValue] at hpu; subst hpu
  obtain ⟨rfl, rfl⟩ := hSplit4 a3 b3 _ p3 h4 ha3 hb3 hfn3
  obtain ⟨w0, w1, w2, w3, hj1, hj2, hj3, evj0, evj1, evj2, evj3, rfl⟩ := evalExpr_array4_inv evRest4
  have hx0 := U8Facts.xor_lt_256 ha0 hb0
  have hx1 := U8Facts.xor_lt_256 ha1 hb1
  have hx2 := U8Facts.xor_lt_256 ha2 hb2
  have hx3 := U8Facts.xor_lt_256 ha3 hb3
  obtain ⟨q0, q1, hl0, hl1, hf0⟩ := evalExpr_call_var2_inv evj0
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin4 _ _ _ w0 hj1 hx1 hx2 (by simpa using hf0)
  obtain ⟨q0, q1, hl0, hl1, hf1⟩ := evalExpr_call_var2_inv evj1
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin4 _ _ _ w1 hj2 hx2 hx3 (by simpa using hf1)
  obtain ⟨q0, q1, hl0, hl1, hf2⟩ := evalExpr_call_var2_inv evj2
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin4 _ _ _ w2 hj3 hx3 hx0 (by simpa using hf2)
  obtain ⟨q0, q1, hl0, hl1, hf3⟩ := evalExpr_call_var2_inv evj3
  simp at hl0 hl1; subst hl0; subst hl1
  obtain ⟨rfl, rfl⟩ := hJoin4 _ _ _ w3 h' hx0 hx1 (by simpa using hf3)
  rw [xor_rotr12_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3]
  exact ⟨⟨_, _, _, _,
    U32.joined_nibbles_lt hx1 hx2, U32.joined_nibbles_lt hx2 hx3,
    U32.joined_nibbles_lt hx3 hx0, U32.joined_nibbles_lt hx0 hx1, rfl, rfl⟩, rfl⟩

omit [DecidableEq F] in
/-- `UInt32::add3` algebraic soundness bridge: any checked result word satisfying
the cubic carry constraint of `Aiur.Library.U32.add3` equals `(a + b + c) % 2^32`. -/
theorem u32Add3_check_sound (comp : U32.Compatible F) {a b c res : Nat}
    {wa wb wc wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hc : isU32Val c wc) (hr : isU32Val res wr)
    (hcarry :
      let carry := ((a : F) + (b : F) + (c : F) - (res : F)) / (U32.base : F)
      carry * (carry - 1) * (carry - 2) = 0) :
    isU32Val ((a + b + c) % U32.base) wr := by
  have heq : res = (a + b + c) % U32.base :=
    (U32.add3_words_check_iff comp (isU32Val_lt ha) (isU32Val_lt hb)
      (isU32Val_lt hc) (isU32Val_lt hr)).1 hcarry
  simpa [heq] using hr

end Soundness

/-! ## Compile-Time Sanity Guards (Blake3 `g` & Block Packing Patterns) -/

section Guards

private def u32Lit (k : Nat) : Expr := callE "u32_of_field" [litE k]

-- Nested `add3` (left and right)
#guard rewriteExpr (callE "UInt32::add" [callE "UInt32::add" [vE "a", vE "b"], vE "c"]) ==
  callE "UInt32::add3" [vE "a", vE "b", vE "c"]
#guard rewriteExpr (callE "UInt32::add" [vE "a", callE "UInt32::add" [vE "b", vE "c"]]) ==
  callE "UInt32::add3" [vE "a", vE "b", vE "c"]

-- Nested `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`
#guard rewriteExpr
  (callE "UInt32::or" [callE "u32_shr" [vE "x", u32Lit 16], callE "u32_shl" [vE "x", u32Lit 16]]) ==
  callE "UInt32::rotr16" [vE "x"]
#guard rewriteExpr
  (callE "UInt32::or" [callE "u32_shr" [vE "x", u32Lit 8], callE "u32_shl" [vE "x", u32Lit 24]]) ==
  callE "UInt32::rotr8" [vE "x"]
#guard rewriteExpr
  (callE "UInt32::or"
    [callE "u32_shr" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 12],
     callE "u32_shl" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 20]]) ==
  callE "UInt32::xor_rotr12" [vE "a", vE "b"]
#guard rewriteExpr
  (callE "UInt32::or"
    [callE "u32_shr" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 7],
     callE "u32_shl" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 25]]) ==
  callE "UInt32::xor_rotr7" [vE "a", vE "b"]

-- ANF `let`-chain mirroring `TypedLower` output on Blake3 `g`:
-- `va = va + vb + mx; vd = rotr32 (vd ^^^ va) 16; vc = vc + vd; vb = rotr32 (vb ^^^ vc) 12; ...`
private def blake3GAnfSample : Expr :=
  letE "t0" (callE "UInt32::add" [vE "va", vE "vb"]) <|
  letE "va1" (callE "UInt32::add" [vE "t0", vE "mx"]) <|
  letE "x1" (callE "UInt32::xor" [vE "vd", vE "va1"]) <|
  letE "s1" (callE "u32_shr" [vE "x1", u32Lit 16]) <|
  letE "s2" (callE "u32_shl" [vE "x1", u32Lit 16]) <|
  letE "vd1" (callE "UInt32::or" [vE "s1", vE "s2"]) <|
  letE "vc1" (callE "UInt32::add" [vE "vc", vE "vd1"]) <|
  letE "x2" (callE "UInt32::xor" [vE "vb", vE "vc1"]) <|
  letE "c32" (u32Lit 32) <|
  letE "c12" (u32Lit 12) <|
  letE "c20" (callE "UInt32::sub" [vE "c32", vE "c12"]) <|
  letE "s3" (callE "u32_shr" [vE "x2", vE "c12"]) <|
  letE "s4" (callE "u32_shl" [vE "x2", vE "c20"]) <|
  letE "vb1" (callE "UInt32::or" [vE "s3", vE "s4"]) <|
  letE "t1" (callE "UInt32::add" [vE "va1", vE "vb1"]) <|
  letE "va2" (callE "UInt32::add" [vE "t1", vE "my"]) <|
  letE "x3" (callE "UInt32::xor" [vE "vd1", vE "va2"]) <|
  letE "s5" (callE "u32_shr" [vE "x3", u32Lit 8]) <|
  letE "s6" (callE "u32_shl" [vE "x3", u32Lit 24]) <|
  letE "vd2" (callE "UInt32::or" [vE "s5", vE "s6"]) <|
  letE "vc2" (callE "UInt32::add" [vE "vc1", vE "vd2"]) <|
  letE "x4" (callE "UInt32::xor" [vE "vb1", vE "vc2"]) <|
  letE "s7" (callE "u32_shr" [vE "x4", u32Lit 7]) <|
  letE "s8" (callE "u32_shl" [vE "x4", u32Lit 25]) <|
  letE "vb2" (callE "UInt32::or" [vE "s7", vE "s8"]) <|
  .tuple [vE "va2", vE "vb2", vE "vc2", vE "vd2"]

#guard countFused (rewriteExpr blake3GAnfSample) ==
  { add3 := 2, rotr8 := 1, rotr16 := 1, xorRotr7 := 1, xorRotr12 := 1,
    fromBytes := 0, remainingShr := 0, remainingShl := 0 }

-- Constant byte shifts (`0`, `8`, `16`, `24`)
#guard rewriteExpr (callE "u32_shr" [vE "w", u32Lit 0]) == vE "w"
#guard rewriteExpr (callE "u32_shl" [vE "w", u32Lit 0]) == vE "w"
#guard (countFused (rewriteExpr (callE "u32_shr" [vE "w", u32Lit 8]))).fromBytes == 1
#guard (countFused (rewriteExpr (callE "u32_shr" [vE "w", u32Lit 8]))).remainingShr == 0
#guard (countFused (rewriteExpr (callE "u32_shl" [vE "w", u32Lit 24]))).fromBytes == 1
#guard (countFused (rewriteExpr (callE "u32_shl" [vE "w", u32Lit 24]))).remainingShl == 0

end Guards

/-! ## Whole-Expression Depth-Tracked Backward Simulation (`PeepholeContracts`)

Proves full whole-expression depth-tracked backward simulation (`EvalExprN`) for:
* `tryDropDeadConst` (`evalExprN_of_tryDropDeadConst`),
* `fuseExpr` (`evalExprN_of_fuseExpr`),
* `lowerByteShifts` (`evalExprN_of_lowerByteShifts`), and
* `rewriteExpr := lowerByteShifts [] ∘ fuseExpr []` (`evalExprN_of_rewriteExpr`),

removing the `isCleanNoU32` restriction completely over a minimal, strictly typed,
non-vacuous `PeepholeContracts` bundle with explicit linear depth bound
`d' ≤ d + rewriteOverhead e * dU32`. -/

section WholeExprBackward

open IxCC.AiurBackend.Lower
  (natLimit qualifyName qualifyTy qualifyPat qualifyPatF qualifyExpr qualifyExprF)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv evalExprN_call_inv)

/-! ### Syntactic Predicates (`isSimpleExpr`, `literalsBounded`, `noLetShadow`) & Overhead -/

mutual

/-- Patterns emitted by `TypedLower` / `BigNatLower` whose bound names equal `patBoundNames`. -/
def isSimplePat : Pat → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .tuple ps | .array ps | .construct _ _ ps => isSimplePatList ps
  | _ => false

def isSimplePatList : List Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

mutual

/-- Plain expression (`no .control`, `no .global`) using only `isSimplePat` patterns
(with NO restriction on `UInt32` calls). -/
def isSimpleExpr : Expr → Bool
  | .control .. | .global .. => false
  | .literal _ | .var _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => isSimpleExprList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isSimpleExpr x
  | .binary _ l r => isSimpleExpr l && isSimpleExpr r
  | .letValue p v b => isSimplePat p && isSimpleExpr v && isSimpleExpr b
  | .matchValue s arms => isSimpleExpr s && isSimpleExprArms arms

def isSimpleExprList : List Expr → Bool
  | [] => true
  | x :: xs => isSimpleExpr x && isSimpleExprList xs

def isSimpleExprArms : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest => isSimplePat p && isSimpleExpr b && isSimpleExprArms rest

end

theorem isSimpleExprList_iff {xs : List Expr} :
    isSimpleExprList xs = true ↔ ∀ x ∈ xs, isSimpleExpr x = true := by
  induction xs with
  | nil => simp [isSimpleExprList]
  | cons x tl ih => simp [isSimpleExprList, ih]

theorem isSimpleExprArms_iff {arms : List (Pat × Expr)} :
    isSimpleExprArms arms = true ↔ ∀ a ∈ arms, isSimplePat a.1 = true ∧ isSimpleExpr a.2 = true := by
  induction arms with
  | nil => simp [isSimpleExprArms]
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp [isSimpleExprArms, ih]

mutual

theorem isPlainExpr_of_isSimpleExpr : ∀ {e : Expr}, isSimpleExpr e = true → isPlainExpr e = true
  | .control .., h | .global .., h => by simp [isSimpleExpr] at h
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    isPlainList_of_isSimpleExprList h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    isPlainExpr_of_isSimpleExpr (e := x) h
  | .binary _ l r, h => by
    simp only [isSimpleExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isSimpleExpr h.1, isPlainExpr_of_isSimpleExpr h.2]
  | .letValue _ v b, h => by
    simp only [isSimpleExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isSimpleExpr h.1.2, isPlainExpr_of_isSimpleExpr h.2]
  | .matchValue s arms, h => by
    simp only [isSimpleExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isSimpleExpr h.1, isPlainArms_of_isSimpleExprArms h.2]

theorem isPlainList_of_isSimpleExprList :
    ∀ {xs : List Expr}, isSimpleExprList xs = true → isPlainList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isSimpleExprList, Bool.and_eq_true] at h
    simp [isPlainList, isPlainExpr_of_isSimpleExpr h.1, isPlainList_of_isSimpleExprList h.2]

theorem isPlainArms_of_isSimpleExprArms :
    ∀ {arms : List (Pat × Expr)}, isSimpleExprArms arms = true → isPlainArms arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isSimpleExprArms, Bool.and_eq_true] at h
    simp [isPlainArms, isPlainExpr_of_isSimpleExpr h.1.2, isPlainArms_of_isSimpleExprArms h.2]

end

mutual

/-- Every `.literal n` occurring anywhere in `e` satisfies `n < bound`. -/
def allLitsLt (bound : Nat) : Expr → Bool
  | .literal n => decide (n < bound)
  | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => allLitsLtList bound xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => allLitsLt bound x
  | .binary _ l r => allLitsLt bound l && allLitsLt bound r
  | .letValue _ v b => allLitsLt bound v && allLitsLt bound b
  | .matchValue s arms => allLitsLt bound s && allLitsLtArms bound arms

def allLitsLtList (bound : Nat) : List Expr → Bool
  | [] => true
  | x :: xs => allLitsLt bound x && allLitsLtList bound xs

def allLitsLtArms (bound : Nat) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => allLitsLt bound b && allLitsLtArms bound rest

end

mutual

/-- Every argument expression passed to `u32_of_field` has all literals `< natLimit` (`2^56`),
and every argument expression passed to `UInt32::from_field` has all literals `< U32.base` (`2^32`). -/
def literalsBounded : Expr → Bool
  | .call nm (some []) [x] =>
    if nm == "u32_of_field" || nm == "Prog::u32_of_field" then
      allLitsLt natLimit x && literalsBounded x
    else if nm == "UInt32::from_field" then
      allLitsLt U32.base x && literalsBounded x
    else literalsBounded x
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => literalsBoundedList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => literalsBounded x
  | .binary _ l r => literalsBounded l && literalsBounded r
  | .letValue _ v b => literalsBounded v && literalsBounded b
  | .matchValue s arms => literalsBounded s && literalsBoundedArms arms
  | .literal _ | .var _ | .global .. => true

def literalsBoundedList : List Expr → Bool
  | [] => true
  | x :: xs => literalsBounded x && literalsBoundedList xs

def literalsBoundedArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => literalsBounded b && literalsBoundedArms rest

end

theorem literalsBoundedList_iff {xs : List Expr} :
    literalsBoundedList xs = true ↔ ∀ x ∈ xs, literalsBounded x = true := by
  induction xs with
  | nil => simp [literalsBoundedList]
  | cons x tl ih => simp [literalsBoundedList, ih]

theorem literalsBoundedArms_iff {arms : List (Pat × Expr)} :
    literalsBoundedArms arms = true ↔ ∀ a ∈ arms, literalsBounded a.2 = true := by
  induction arms with
  | nil => simp [literalsBoundedArms]
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp [literalsBoundedArms, ih]

theorem literalsBounded_call_args {nm : String} {ts : Option (List Lower.Ty)} {xs : List Expr}
    (h : literalsBounded (.call nm ts xs) = true) : literalsBoundedList xs = true := by
  cases ts with
  | none => exact h
  | some t =>
    cases t with
    | cons _ _ => exact h
    | nil =>
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | cons _ _ => exact h
        | nil =>
          simp only [literalsBounded] at h
          split at h
          · simp only [Bool.and_eq_true] at h; simp [literalsBoundedList, h.2]
          · split at h
            · simp only [Bool.and_eq_true] at h; simp [literalsBoundedList, h.2]
            · simp [literalsBoundedList, h]

mutual

/-- No `let`-bound variable shadows any name already in `bound`. Automatically satisfied by
all fresh-local outputs of `TypedLower` and `BigNatLower`. -/
def noLetShadow (bound : List String) : Expr → Bool
  | .letValue p v b =>
    let bns := patBoundNames p
    bns.all (fun n => !bound.contains n) && noLetShadow bound v && noLetShadow (bns ++ bound) b
  | .matchValue s arms => noLetShadow bound s && noLetShadowArms bound arms
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => noLetShadowList bound xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noLetShadow bound x
  | .binary _ l r => noLetShadow bound l && noLetShadow bound r
  | .literal _ | .var _ | .global .. => true

def noLetShadowList (bound : List String) : List Expr → Bool
  | [] => true
  | x :: xs => noLetShadow bound x && noLetShadowList bound xs

def noLetShadowArms (bound : List String) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    let bns := patBoundNames p
    noLetShadow (bns ++ bound) b && noLetShadowArms bound rest

end

mutual

theorem noLetShadow_antitone : ∀ {e : Expr} {b1 b2 : List String},
    (∀ x, x ∈ b1 → x ∈ b2) → noLetShadow b2 e = true → noLetShadow b1 e = true
  | .literal _, _, _, _, _ | .var _, _, _, _, _ | .global .., _, _, _, _ => rfl
  | .tuple xs, _, _, hsub, h | .array xs, _, _, hsub, h | .construct _ _ _ xs, _, _, hsub, h
  | .constructAs _ _ _ xs, _, _, hsub, h | .record _ xs, _, _, hsub, h
  | .update _ xs, _, _, hsub, h | .builtin _ xs, _, _, hsub, h | .call _ _ xs, _, _, hsub, h =>
    noLetShadowList_antitone hsub h
  | .repeat x _, _, _, hsub, h | .index x _, _, _, hsub, h | .slice x _ _, _, _, hsub, h
  | .member x _, _, _, hsub, h | .project x _, _, _, hsub, h | .store x, _, _, hsub, h
  | .load x, _, _, hsub, h | .hint _ x _, _, _, hsub, h | .neg x, _, _, hsub, h
  | .control _ x, _, _, hsub, h =>
    noLetShadow_antitone (e := x) hsub h
  | .binary _ l r, _, _, hsub, h => by
    simp only [noLetShadow, Bool.and_eq_true] at h ⊢
    exact ⟨noLetShadow_antitone hsub h.1, noLetShadow_antitone hsub h.2⟩
  | .letValue p v b, b1, b2, hsub, h => by
    simp only [noLetShadow, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨⟨fun n hn => ?_, noLetShadow_antitone hsub h.1.2⟩, ?_⟩
    · cases hc : b1.contains n with
      | false => rfl
      | true =>
        have hmem2 := hsub n (List.contains_iff_mem.mp hc)
        have hfalse := h.1.1 n hn
        rw [List.contains_iff_mem.mpr hmem2] at hfalse
        cases hfalse
    · exact noLetShadow_antitone (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (hsub x h2)) h.2
  | .matchValue s arms, _, _, hsub, h => by
    simp only [noLetShadow, Bool.and_eq_true] at h ⊢
    exact ⟨noLetShadow_antitone hsub h.1, noLetShadowArms_antitone hsub h.2⟩

theorem noLetShadowList_antitone : ∀ {xs : List Expr} {b1 b2 : List String},
    (∀ x, x ∈ b1 → x ∈ b2) → noLetShadowList b2 xs = true → noLetShadowList b1 xs = true
  | [], _, _, _, _ => rfl
  | x :: xs, _, _, hsub, h => by
    simp only [noLetShadowList, Bool.and_eq_true] at h ⊢
    exact ⟨noLetShadow_antitone hsub h.1, noLetShadowList_antitone hsub h.2⟩

theorem noLetShadowArms_antitone : ∀ {arms : List (Pat × Expr)} {b1 b2 : List String},
    (∀ x, x ∈ b1 → x ∈ b2) → noLetShadowArms b2 arms = true → noLetShadowArms b1 arms = true
  | [], _, _, _, _ => rfl
  | (p, b) :: rest, _, _, hsub, h => by
    simp only [noLetShadowArms, Bool.and_eq_true] at h ⊢
    exact ⟨noLetShadow_antitone (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (hsub x h2)) h.1,
      noLetShadowArms_antitone hsub h.2⟩

end

/-- Whether `nm` is a `UInt32` operation that takes `UInt32::U32` arguments and is inspected
or synthesized by `Peephole`. -/
def takesU32Args (nm : String) : Bool :=
  nm == "UInt32::add" || nm == "UInt32::add3" || nm == "UInt32::sub" ||
  nm == "UInt32::xor" || nm == "UInt32::or" ||
  nm == "UInt32::rotr8" || nm == "UInt32::rotr16" ||
  nm == "UInt32::xor_rotr7" || nm == "UInt32::xor_rotr12" ||
  nm == "u32_shr" || nm == "Prog::u32_shr" ||
  nm == "u32_shl" || nm == "Prog::u32_shl"

/-- Whether `nm` is any `UInt32` operation that `Peephole` inspects or synthesizes. -/
def isPeepholeU32Op (nm : String) : Bool :=
  takesU32Args nm ||
  nm == "UInt32::from_field" || nm == "UInt32::from_fields" ||
  nm == "UInt32::to_bytes" || nm == "UInt32::from_bytes" ||
  nm == "u32_of_field" || nm == "Prog::u32_of_field"

mutual

/-- Count of peephole-relevant `UInt32` calls in `e` (bounds call-depth overhead). -/
def u32CallCount : Expr → Nat
  | .literal _ | .var _ | .global .. => 0
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => u32CallCountList xs
  | .call nm _ xs => (if isPeepholeU32Op nm then 1 else 0) + u32CallCountList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => u32CallCount x
  | .binary _ l r => u32CallCount l + u32CallCount r
  | .letValue _ v b => u32CallCount v + u32CallCount b
  | .matchValue s arms => u32CallCount s + u32CallCountArms arms

def u32CallCountList : List Expr → Nat
  | [] => 0
  | x :: xs => u32CallCount x + u32CallCountList xs

def u32CallCountArms : List (Pat × Expr) → Nat
  | [] => 0
  | (_, b) :: rest => u32CallCount b + u32CallCountArms rest

end

/-- Linear depth-overhead multiplier for `fuseExpr`. -/
def fuseOverhead (e : Expr) : Nat := u32CallCount e

/-- Linear depth-overhead multiplier for `lowerByteShifts`. -/
def lowerByteShiftsOverhead (e : Expr) : Nat := u32CallCount e

/-- Linear depth-overhead multiplier for `rewriteExpr := lowerByteShifts [] ∘ fuseExpr []`. -/
def rewriteOverhead (e : Expr) : Nat := u32CallCount e + u32CallCount (fuseExpr [] e)

/-- Exact call-depth bump: `d` when `k = 0`, `max d dU32` when `k > 0`.
Always satisfies `depthBump d dU32 k ≤ d + k * dU32`. -/
def depthBump (d dU32 k : Nat) : Nat :=
  if k == 0 then d else max d dU32

theorem le_depthBump (d dU32 k : Nat) : d ≤ depthBump d dU32 k := by
  unfold depthBump; split <;> omega

theorem dU32_le_depthBump {d dU32 k : Nat} (hk : 0 < k) : dU32 ≤ depthBump d dU32 k := by
  have hne : (k == 0) = false := beq_false_of_ne (by omega)
  simp [depthBump, hne]

theorem depthBump_mono_k {d dU32 k1 k2 : Nat} (h : k1 ≤ k2) :
    depthBump d dU32 k1 ≤ depthBump d dU32 k2 := by
  unfold depthBump
  cases k1 <;> cases k2 <;> simp_all

theorem depthBump_mono_d {d1 d2 dU32 k : Nat} (h : d1 ≤ d2) :
    depthBump d1 dU32 k ≤ depthBump d2 dU32 k := by
  unfold depthBump; split <;> omega

theorem depthBump_le_add_mul (d dU32 k : Nat) : depthBump d dU32 k ≤ d + k * dU32 := by
  cases k with
  | zero => simp [depthBump]
  | succ k' =>
    have hmul : dU32 ≤ (k' + 1) * dU32 := by
      rw [Nat.succ_mul]; omega
    simp only [depthBump, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
    omega

theorem depthBump_depthBump (d dU32 k1 k2 : Nat) :
    depthBump (depthBump d dU32 k1) dU32 k2 = depthBump d dU32 (k1 + k2) := by
  cases k1 <;> cases k2 <;> simp [depthBump]

/-! ### Preservation of `isSimpleExpr`, `literalsBounded`, and `noLetShadow` under `fuseExpr` -/

private theorem isSimpleExpr_of_extractU32Const? {env : ConstEnv} {e : Expr} {k : Nat}
    (h : extractU32Const? env e = some k) : isSimpleExpr e = true := by
  unfold extractU32Const? at h
  split at h
  · rfl
  · rfl
  · rfl
  · rfl
  · next a b =>
    cases ha : extractU32Const? env a with
    | none => simp [ha] at h
    | some va =>
      cases hb : extractU32Const? env b with
      | none => simp [ha, hb] at h
      | some vb =>
        simp [isSimpleExpr, isSimpleExprList,
          isSimpleExpr_of_extractU32Const? ha, isSimpleExpr_of_extractU32Const? hb]
  · cases h
termination_by sizeOf e

private theorem isSimpleExpr_matchAdd {e a b : Expr} (h : matchAdd e = some (a, b))
    (hs : isSimpleExpr e = true) : isSimpleExpr a = true ∧ isSimpleExpr b = true := by
  unfold matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [isSimpleExpr, isSimpleExprList, Bool.and_eq_true, Bool.and_true] at hs
    exact hs
  · cases h

private theorem isSimpleExpr_matchXor {e a b : Expr} (h : matchXor e = some (a, b))
    (hs : isSimpleExpr e = true) : isSimpleExpr a = true ∧ isSimpleExpr b = true := by
  unfold matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [isSimpleExpr, isSimpleExprList, Bool.and_eq_true, Bool.and_true] at hs
    exact hs
  · cases h

private theorem isSimpleExpr_matchShiftConst {env : ConstEnv} {e x : Expr} {d : Bool} {k : Nat}
    (h : matchShiftConst env e = some (d, x, k)) (hs : isSimpleExpr e = true) :
    isSimpleExpr x = true := by
  unfold matchShiftConst at h; split at h
  · next nm a c =>
    split at h
    · cases hc : extractU32Const? env c <;> simp [hc] at h
      obtain ⟨_, rfl, _⟩ := h
      simp only [isSimpleExpr, isSimpleExprList, Bool.and_eq_true] at hs
      exact hs.1
    · split at h
      · cases hc : extractU32Const? env c <;> simp [hc] at h
        obtain ⟨_, rfl, _⟩ := h
        simp only [isSimpleExpr, isSimpleExprList, Bool.and_eq_true] at hs
        exact hs.1
      · cases h
  · cases h

private theorem isSimpleExpr_matchRotPair {env : ConstEnv} {e1 e2 x : Expr} {k1 k2 : Nat}
    (h : matchRotPair env e1 e2 = some (x, k1, k2))
    (hs1 : isSimpleExpr e1 = true) (_hs2 : isSimpleExpr e2 = true) :
    isSimpleExpr x = true := by
  unfold matchRotPair at h
  split at h
  · next x1 kShr x2 kShl h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact isSimpleExpr_matchShiftConst h1 hs1
    · cases h
  · next x1 kShl x2 kShr h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact isSimpleExpr_matchShiftConst h1 hs1
    · cases h
  · cases h

private theorem literalsBounded_matchAdd {e a b : Expr} (h : matchAdd e = some (a, b))
    (hl : literalsBounded e = true) : literalsBounded a = true ∧ literalsBounded b = true := by
  unfold matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl' := literalsBounded_call_args hl
    simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hl'
    exact hl'
  · cases h

private theorem literalsBounded_matchXor {e a b : Expr} (h : matchXor e = some (a, b))
    (hl : literalsBounded e = true) : literalsBounded a = true ∧ literalsBounded b = true := by
  unfold matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl' := literalsBounded_call_args hl
    simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hl'
    exact hl'
  · cases h

private theorem literalsBounded_matchShiftConst {env : ConstEnv} {e x : Expr} {d : Bool} {k : Nat}
    (h : matchShiftConst env e = some (d, x, k)) (hl : literalsBounded e = true) :
    literalsBounded x = true := by
  unfold matchShiftConst at h; split at h
  · next nm a c =>
    have hl' := literalsBounded_call_args hl
    simp only [literalsBoundedList, Bool.and_eq_true] at hl'
    split at h
    · cases hc : extractU32Const? env c <;> simp [hc] at h
      obtain ⟨_, rfl, _⟩ := h; exact hl'.1
    · split at h
      · cases hc : extractU32Const? env c <;> simp [hc] at h
        obtain ⟨_, rfl, _⟩ := h; exact hl'.1
      · cases h
  · cases h

private theorem literalsBounded_matchRotPair {env : ConstEnv} {e1 e2 x : Expr} {k1 k2 : Nat}
    (h : matchRotPair env e1 e2 = some (x, k1, k2))
    (hl1 : literalsBounded e1 = true) (_hl2 : literalsBounded e2 = true) :
    literalsBounded x = true := by
  unfold matchRotPair at h
  split at h
  · next x1 _ _ _ h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact literalsBounded_matchShiftConst h1 hl1
    · cases h
  · next x1 _ _ _ h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact literalsBounded_matchShiftConst h1 hl1
    · cases h
  · cases h

private theorem noLetShadow_matchAdd {bound : List String} {e a b : Expr}
    (h : matchAdd e = some (a, b)) (hn : noLetShadow bound e = true) :
    noLetShadow bound a = true ∧ noLetShadow bound b = true := by
  unfold matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [noLetShadow, noLetShadowList, Bool.and_eq_true, Bool.and_true] at hn
    exact hn
  · cases h

private theorem noLetShadow_matchXor {bound : List String} {e a b : Expr}
    (h : matchXor e = some (a, b)) (hn : noLetShadow bound e = true) :
    noLetShadow bound a = true ∧ noLetShadow bound b = true := by
  unfold matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [noLetShadow, noLetShadowList, Bool.and_eq_true, Bool.and_true] at hn
    exact hn
  · cases h

private theorem noLetShadow_matchShiftConst {bound : List String} {env : ConstEnv}
    {e x : Expr} {d : Bool} {k : Nat}
    (h : matchShiftConst env e = some (d, x, k)) (hn : noLetShadow bound e = true) :
    noLetShadow bound x = true := by
  unfold matchShiftConst at h; split at h
  · next nm a c =>
    simp only [noLetShadow, noLetShadowList, Bool.and_eq_true] at hn
    split at h
    · cases hc : extractU32Const? env c <;> simp [hc] at h
      obtain ⟨_, rfl, _⟩ := h; exact hn.1
    · split at h
      · cases hc : extractU32Const? env c <;> simp [hc] at h
        obtain ⟨_, rfl, _⟩ := h; exact hn.1
      · cases h
  · cases h

private theorem noLetShadow_matchRotPair {bound : List String} {env : ConstEnv}
    {e1 e2 x : Expr} {k1 k2 : Nat}
    (h : matchRotPair env e1 e2 = some (x, k1, k2))
    (hn1 : noLetShadow bound e1 = true) (_hn2 : noLetShadow bound e2 = true) :
    noLetShadow bound x = true := by
  unfold matchRotPair at h
  split at h
  · next x1 _ _ _ h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact noLetShadow_matchShiftConst h1 hn1
    · cases h
  · next x1 _ _ _ h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact noLetShadow_matchShiftConst h1 hn1
    · cases h
  · cases h

private theorem tryFuseCall_preserves {env : ConstEnv} {bound : List String} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (h : tryFuseCall env nm ts xs = some e')
    (hs : isSimpleExprList xs = true)
    (hl : literalsBoundedList xs = true)
    (hn : noLetShadowList bound xs = true) :
    isSimpleExpr e' = true ∧ literalsBounded e' = true ∧ noLetShadow bound e' = true := by
  unfold tryFuseCall at h
  split at h
  · next a b =>
    simp only [isSimpleExprList, literalsBoundedList, noLetShadowList,
      Bool.and_eq_true, Bool.and_true] at hs hl hn
    split at h
    · cases ha : matchAdd a with
      | some p =>
        rcases p with ⟨x, y⟩; rw [ha] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hsx, hsy⟩ := isSimpleExpr_matchAdd ha hs.1
        obtain ⟨hlx, hly⟩ := literalsBounded_matchAdd ha hl.1
        obtain ⟨hnx, hny⟩ := noLetShadow_matchAdd ha hn.1
        simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded, literalsBoundedList,
          noLetShadow, noLetShadowList, hsx, hsy, hs.2, hlx, hly, hl.2, hnx, hny, hn.2]
      | none =>
        rw [ha] at h; dsimp only at h
        cases hb : matchAdd b with
        | none => simp [hb] at h
        | some p =>
          rcases p with ⟨y, z⟩; rw [hb] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hsy, hsz⟩ := isSimpleExpr_matchAdd hb hs.2
          obtain ⟨hly, hlz⟩ := literalsBounded_matchAdd hb hl.2
          obtain ⟨hny, hnz⟩ := noLetShadow_matchAdd hb hn.2
          simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded, literalsBoundedList,
            noLetShadow, noLetShadowList, hs.1, hsy, hsz, hl.1, hly, hlz, hn.1, hny, hnz]
    · split at h
      · cases hr : matchRotPair env a b with
        | none => simp [hr] at h
        | some t =>
          rcases t with ⟨x, kShr, kShl⟩; rw [hr] at h; dsimp only at h
          have hsx := isSimpleExpr_matchRotPair hr hs.1 hs.2
          have hlx := literalsBounded_matchRotPair hr hl.1 hl.2
          have hnx := noLetShadow_matchRotPair hr hn.1 hn.2
          cases hrot : rotrFnOf? kShr kShl with
          | some rotName =>
            rw [hrot] at h; simp only [Option.some.injEq] at h; subst h
            have hne1 : rotName ≠ "u32_of_field" ∧ rotName ≠ "Prog::u32_of_field" ∧
                rotName ≠ "UInt32::from_field" := by
              unfold rotrFnOf? at hrot; split at hrot <;> simp at hrot <;> subst hrot <;> decide
            refine ⟨by simp [callE, isSimpleExpr, isSimpleExprList, hsx], ?_,
              by simp [callE, noLetShadow, noLetShadowList, hnx]⟩
            simp [callE, literalsBounded, hlx,
              beq_false_of_ne hne1.1, beq_false_of_ne hne1.2.1, beq_false_of_ne hne1.2.2]
          | none =>
            rw [hrot] at h; dsimp only at h
            cases hxr : xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at h
            | some xfn =>
              cases hxor : matchXor x with
              | none => simp [hxr, hxor] at h
              | some p =>
                rcases p with ⟨u, v⟩; rw [hxr, hxor] at h; simp only [Option.some.injEq] at h; subst h
                obtain ⟨hsu, hsv⟩ := isSimpleExpr_matchXor hxor hsx
                obtain ⟨hlu, hlv⟩ := literalsBounded_matchXor hxor hlx
                obtain ⟨hnu, hnv⟩ := noLetShadow_matchXor hxor hnx
                simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded, literalsBoundedList,
                  noLetShadow, noLetShadowList, hsu, hsv, hlu, hlv, hnu, hnv]
      · split at h
        · cases b with
          | var vnm =>
            dsimp only at h
            cases hlu : env.lookup vnm with
            | none => simp [hlu] at h
            | some k =>
              rw [hlu] at h; simp only [Option.some.injEq] at h; subst h
              have hkLt : k % 32 < natLimit := by unfold natLimit; omega
              simp [callE, litE, isSimpleExpr, isSimpleExprList, literalsBounded, allLitsLt,
                literalsBoundedList, noLetShadow, noLetShadowList, hs.1, hl.1, hn.1, hkLt]
          | _ => cases h
        · cases h
  · cases h

private theorem tryFuseLet_preserves {env : ConstEnv} {bound : List String} {nm : String}
    {val body e' : Expr}
    (h : tryFuseLet env nm val body = some e')
    (hsV : isSimpleExpr val = true) (hsB : isSimpleExpr body = true)
    (hlV : literalsBounded val = true) (hlB : literalsBounded body = true)
    (hnV : noLetShadow bound val = true) (hnB : noLetShadow (nm :: bound) body = true) :
    isSimpleExpr e' = true ∧ literalsBounded e' = true ∧ noLetShadow bound e' = true := by
  have hsub1 : ∀ x, x ∈ bound → x ∈ nm :: bound := fun _ hx => List.mem_cons_of_mem _ hx
  unfold tryFuseLet at h
  cases h1 : tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at h; simp only [Option.some.injEq] at h; subst h
    unfold tryDropDeadConst at h1
    cases hc : extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ =>
      rw [hc] at h1; dsimp only at h1
      split at h1
      · simp only [Option.some.injEq] at h1; subst h1
        exact ⟨hsB, hlB, noLetShadow_antitone hsub1 hnB⟩
      · cases h1
  | none =>
    rw [h1] at h
    cases h2 : tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at h; simp only [Option.some.injEq] at h; subst h
      unfold tryFuseLetAdd3 at h2
      cases ha : matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        obtain ⟨hsa, hsb⟩ := isSimpleExpr_matchAdd ha hsV
        obtain ⟨hla, hlb⟩ := literalsBounded_matchAdd ha hlV
        obtain ⟨hna, hnb⟩ := noLetShadow_matchAdd ha hnV
        split at h2
        · next y rhs rest =>
          simp only [isSimpleExpr, literalsBounded, noLetShadow, patBoundNames,
            List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true, Bool.not_eq_true'] at hsB hlB hnB
          have hyNotB : y ∉ bound := by
            have h0 := hnB.1.1; simp at h0; exact h0.2
          cases hr : matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            obtain ⟨hsp, hsq⟩ := isSimpleExpr_matchAdd hr hsB.1.2
            obtain ⟨hlp, hlq⟩ := literalsBounded_matchAdd hr hlB.1
            obtain ⟨hnp, hnq⟩ := noLetShadow_matchAdd hr hnB.1.2
            have hnRest : noLetShadow (y :: bound) rest = true :=
              noLetShadow_antitone (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | htl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)) hnB.2
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [letE, callE, isSimpleExpr, isSimplePat, isSimpleExprList, literalsBounded,
                literalsBoundedList, noLetShadow, patBoundNames, noLetShadowList,
                hsa, hsb, hsq, hsB.2, hla, hlb, hlq, hlB.2, hna, hnb,
                noLetShadow_antitone hsub1 hnq, hnRest, hyNotB]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [letE, callE, isSimpleExpr, isSimplePat, isSimpleExprList, literalsBounded,
                  literalsBoundedList, noLetShadow, patBoundNames, noLetShadowList,
                  hsa, hsb, hsp, hsB.2, hla, hlb, hlp, hlB.2, hna, hnb,
                  noLetShadow_antitone hsub1 hnp, hnRest, hyNotB]
              · cases h2
        · cases hr : matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            obtain ⟨hsp, hsq⟩ := isSimpleExpr_matchAdd hr hsB
            obtain ⟨hlp, hlq⟩ := literalsBounded_matchAdd hr hlB
            obtain ⟨hnp, hnq⟩ := noLetShadow_matchAdd hr hnB
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded, literalsBoundedList,
                noLetShadow, noLetShadowList, hsa, hsb, hsq, hla, hlb, hlq, hna, hnb,
                noLetShadow_antitone hsub1 hnq]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded, literalsBoundedList,
                  noLetShadow, noLetShadowList, hsa, hsb, hsp, hla, hlb, hlp, hna, hnb,
                  noLetShadow_antitone hsub1 hnp]
              · cases h2
    | none =>
      rw [h2] at h
      cases h3 : tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at h; simp only [Option.some.injEq] at h; subst h
        unfold tryFuseLetRotr at h3
        cases hs1 : matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          have hsx1 := isSimpleExpr_matchShiftConst hs1 hsV
          have hlx1 := literalsBounded_matchShiftConst hs1 hlV
          have hnx1 := noLetShadow_matchShiftConst hs1 hnV
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              simp only [isSimpleExpr, literalsBounded, noLetShadow, patBoundNames,
                List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at hsB hlB hnB
              split at h3
              · cases h3
              · cases hs2 : matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have hne1 : rnm ≠ "u32_of_field" ∧ rnm ≠ "Prog::u32_of_field" ∧
                          rnm ≠ "UInt32::from_field" := by
                        unfold rotrFnOf? at hrot; split at hrot <;> simp at hrot <;> subst hrot <;> decide
                      have hlbRot : literalsBounded (callE rnm [x1]) = true := by
                        simp [callE, literalsBounded, hlx1,
                          beq_false_of_ne hne1.1, beq_false_of_ne hne1.2.1, beq_false_of_ne hne1.2.2]
                      split at h3
                      · next y rhs rest =>
                        simp only [isSimpleExpr, literalsBounded, noLetShadow, patBoundNames,
                          List.cons_append, List.nil_append, List.all_cons, List.all_nil,
                          Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hsB hlB hnB
                        have hyNotB : y ∉ bound := by
                          have h0 := hnB.2.1.1; simp at h0; exact h0.2.2
                        have hnRest : noLetShadow (y :: bound) rest = true :=
                          noLetShadow_antitone (fun x hx => by
                            rcases List.mem_cons.mp hx with rfl | htl
                            · exact List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl))) hnB.2.2
                        cases hor : matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3
                          split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            refine ⟨by simp [letE, callE, isSimpleExpr, isSimplePat, isSimpleExprList, hsx1, hsB.2.2],
                              by simp [letE, literalsBounded, hlbRot, hlB.2.2],
                              by simp [letE, callE, noLetShadow, patBoundNames, noLetShadowList, hnx1, hnRest, hyNotB]⟩
                          · cases h3
                      · cases hor : matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3
                          split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            exact ⟨by simp [callE, isSimpleExpr, isSimpleExprList, hsx1],
                              hlbRot, by simp [callE, noLetShadow, noLetShadowList, hnx1]⟩
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at h
        cases h4 : tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at h; simp only [Option.some.injEq] at h; subst h
          unfold tryFuseLetXorRotr4 at h4
          split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            obtain ⟨hsa, hsb⟩ := isSimpleExpr_matchXor hx hsV
            obtain ⟨hla, hlb⟩ := literalsBounded_matchXor hx hlV
            obtain ⟨hna, hnb⟩ := noLetShadow_matchXor hx hnV
            simp only [isSimpleExpr, literalsBounded, noLetShadow, patBoundNames,
              List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true] at hsB hlB hnB
            split at h4
            · cases h4
            · split at h4
              · next d1 x1 k1 d2 x2 k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    split at h4
                    · next y rhs rest =>
                      simp only [isSimpleExpr, literalsBounded, noLetShadow, patBoundNames,
                        List.cons_append, List.nil_append, List.all_cons, List.all_nil,
                        Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hsB hlB hnB
                      have hyNotB : y ∉ bound := by
                        have h0 := hnB.2.2.1.1; simp at h0; exact h0.2.2.2
                      have hnRest : noLetShadow (y :: bound) rest = true :=
                        noLetShadow_antitone (fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | htl
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)))) hnB.2.2.2
                      cases hor : matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4
                        split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp [letE, callE, isSimpleExpr, isSimplePat, isSimpleExprList,
                            literalsBounded, literalsBoundedList, noLetShadow, patBoundNames,
                            noLetShadowList, hsa, hsb, hsB.2.2.2, hla, hlb, hlB.2.2.2,
                            hna, hnb, hnRest, hyNotB]
                        · cases h4
                    · cases hor : matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4
                        split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded,
                            literalsBoundedList, noLetShadow, noLetShadowList,
                            hsa, hsb, hla, hlb, hna, hnb]
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at h
          unfold tryFuseLetXorRotrHalf at h
          cases hx : matchXor val with
          | none => simp [hx] at h
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at h; dsimp only at h
            obtain ⟨hsa, hsb⟩ := isSimpleExpr_matchXor hx hsV
            obtain ⟨hla, hlb⟩ := literalsBounded_matchXor hx hlV
            obtain ⟨hna, hnb⟩ := noLetShadow_matchXor hx hnV
            split at h
            · next y rhs rest =>
              simp only [isSimpleExpr, literalsBounded, noLetShadow, patBoundNames,
                List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, Bool.not_eq_true'] at hsB hlB hnB
              have hyNotB : y ∉ bound := by
                have h0 := hnB.1.1; simp at h0; exact h0.2
              have hnRest : noLetShadow (y :: bound) rest = true :=
                noLetShadow_antitone (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)) hnB.2
              cases hor : matchOr rhs with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at h; dsimp only at h
                cases hrp : matchRotPair env e1 e2 with
                | none => simp [hrp] at h
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at h; dsimp only at h
                  split at h
                  · cases h
                  · cases hxr : xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at h
                    | some xfn =>
                      rw [hxr] at h; simp only [Option.some.injEq] at h; subst h
                      simp [letE, callE, isSimpleExpr, isSimplePat, isSimpleExprList,
                        literalsBounded, literalsBoundedList, noLetShadow, patBoundNames,
                        noLetShadowList, hsa, hsb, hsB.2, hla, hlb, hlB.2,
                        hna, hnb, hnRest, hyNotB]
            · cases hor : matchOr body with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at h; dsimp only at h
                cases hrp : matchRotPair env e1 e2 with
                | none => simp [hrp] at h
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at h; dsimp only at h
                  split at h
                  · cases h
                  · cases hxr : xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at h
                    | some xfn =>
                      rw [hxr] at h; simp only [Option.some.injEq] at h; subst h
                      simp [callE, isSimpleExpr, isSimpleExprList, literalsBounded,
                        literalsBoundedList, noLetShadow, noLetShadowList,
                        hsa, hsb, hla, hlb, hna, hnb]

private theorem allLitsLt_matchAdd {bnd : Nat} {e a b : Expr} (h : matchAdd e = some (a, b))
    (hl : allLitsLt bnd e = true) : allLitsLt bnd a = true ∧ allLitsLt bnd b = true := by
  unfold matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [allLitsLt, allLitsLtList, Bool.and_eq_true, Bool.and_true] at hl; exact hl
  · cases h

private theorem allLitsLt_matchXor {bnd : Nat} {e a b : Expr} (h : matchXor e = some (a, b))
    (hl : allLitsLt bnd e = true) : allLitsLt bnd a = true ∧ allLitsLt bnd b = true := by
  unfold matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [allLitsLt, allLitsLtList, Bool.and_eq_true, Bool.and_true] at hl; exact hl
  · cases h

private theorem allLitsLt_matchShiftConst {bnd : Nat} {env : ConstEnv} {e x : Expr} {d : Bool} {k : Nat}
    (h : matchShiftConst env e = some (d, x, k)) (hl : allLitsLt bnd e = true) :
    allLitsLt bnd x = true := by
  unfold matchShiftConst at h; split at h
  · next _ a c =>
    simp only [allLitsLt, allLitsLtList, Bool.and_eq_true] at hl
    split at h
    · cases hc : extractU32Const? env c <;> simp [hc] at h
      obtain ⟨_, rfl, _⟩ := h; exact hl.1
    · split at h
      · cases hc : extractU32Const? env c <;> simp [hc] at h
        obtain ⟨_, rfl, _⟩ := h; exact hl.1
      · cases h
  · cases h

private theorem allLitsLt_matchRotPair {bnd : Nat} {env : ConstEnv} {e1 e2 x : Expr} {k1 k2 : Nat}
    (h : matchRotPair env e1 e2 = some (x, k1, k2))
    (hl1 : allLitsLt bnd e1 = true) : allLitsLt bnd x = true := by
  unfold matchRotPair at h; split at h
  · next _ _ _ _ h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h
      exact allLitsLt_matchShiftConst h1 hl1
    · cases h
  · next _ _ _ _ h1 _ =>
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h
      exact allLitsLt_matchShiftConst h1 hl1
    · cases h
  · cases h

private theorem allLitsLt_tryFuseCall {bnd : Nat} (hbnd : 32 ≤ bnd)
    {env : ConstEnv} {nm : String} {ts : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (h : tryFuseCall env nm ts xs = some e') (hl : allLitsLtList bnd xs = true) :
    allLitsLt bnd e' = true := by
  unfold tryFuseCall at h; split at h
  · next a b =>
    simp only [allLitsLtList, Bool.and_eq_true, Bool.and_true] at hl
    split at h
    · cases ha : matchAdd a with
      | some p =>
        rcases p with ⟨x, y⟩; rw [ha] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hx, hy⟩ := allLitsLt_matchAdd ha hl.1
        simp [callE, allLitsLt, allLitsLtList, hx, hy, hl.2]
      | none =>
        rw [ha] at h; dsimp only at h
        cases hb : matchAdd b with
        | none => simp [hb] at h
        | some p =>
          rcases p with ⟨y, z⟩; rw [hb] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hy, hz⟩ := allLitsLt_matchAdd hb hl.2
          simp [callE, allLitsLt, allLitsLtList, hl.1, hy, hz]
    · split at h
      · cases hr : matchRotPair env a b with
        | none => simp [hr] at h
        | some t =>
          rcases t with ⟨x, kShr, kShl⟩; rw [hr] at h; dsimp only at h
          have hx := allLitsLt_matchRotPair hr hl.1
          cases hrot : rotrFnOf? kShr kShl with
          | some _ => rw [hrot] at h; simp only [Option.some.injEq] at h; subst h; simp [callE, allLitsLt, allLitsLtList, hx]
          | none =>
            rw [hrot] at h; dsimp only at h
            cases hxr : xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at h
            | some _ =>
              cases hxor : matchXor x with
              | none => simp [hxr, hxor] at h
              | some p =>
                rcases p with ⟨u, v⟩; rw [hxr, hxor] at h; simp only [Option.some.injEq] at h; subst h
                obtain ⟨hu, hv⟩ := allLitsLt_matchXor hxor hx
                simp [callE, allLitsLt, allLitsLtList, hu, hv]
      · split at h
        · cases b with
          | var vnm =>
            dsimp only at h
            cases hlu : env.lookup vnm with
            | none => simp [hlu] at h
            | some k =>
              rw [hlu] at h; simp only [Option.some.injEq] at h; subst h
              have hkLt : k % 32 < bnd := by omega
              simp [callE, litE, allLitsLt, allLitsLtList, hl.1, hkLt]
          | _ => cases h
        · cases h
  · cases h

private theorem allLitsLt_tryFuseLet {bnd : Nat} {env : ConstEnv} {nm : String}
    {val body e' : Expr} (h : tryFuseLet env nm val body = some e')
    (hlV : allLitsLt bnd val = true) (hlB : allLitsLt bnd body = true) :
    allLitsLt bnd e' = true := by
  unfold tryFuseLet at h
  cases h1 : tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at h; simp only [Option.some.injEq] at h; subst h
    unfold tryDropDeadConst at h1
    cases hc : extractU32Const? env val with
    | none => simp [hc] at h1
    | some _ => rw [hc] at h1; dsimp only at h1; split at h1 <;> [ (simp only [Option.some.injEq] at h1; subst h1; exact hlB); cases h1 ]
  | none =>
    rw [h1] at h
    cases h2 : tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at h; simp only [Option.some.injEq] at h; subst h
      unfold tryFuseLetAdd3 at h2
      cases ha : matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        obtain ⟨hla, hlb⟩ := allLitsLt_matchAdd ha hlV
        split at h2
        · next y rhs rest =>
          simp only [allLitsLt, Bool.and_eq_true] at hlB
          cases hr : matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            obtain ⟨hlp, hlq⟩ := allLitsLt_matchAdd hr hlB.1
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [letE, callE, allLitsLt, allLitsLtList, hla, hlb, hlq, hlB.2]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [letE, callE, allLitsLt, allLitsLtList, hla, hlb, hlp, hlB.2]
              · cases h2
        · cases hr : matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            obtain ⟨hlp, hlq⟩ := allLitsLt_matchAdd hr hlB
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              simp [callE, allLitsLt, allLitsLtList, hla, hlb, hlq]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                simp [callE, allLitsLt, allLitsLtList, hla, hlb, hlp]
              · cases h2
    | none =>
      rw [h2] at h
      cases h3 : tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at h; simp only [Option.some.injEq] at h; subst h
        unfold tryFuseLetRotr at h3
        cases hs1 : matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          have hlx1 := allLitsLt_matchShiftConst hs1 hlV
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              simp only [allLitsLt, Bool.and_eq_true] at hlB
              split at h3
              · cases h3
              · cases hs2 : matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some _ =>
                      rw [hrot] at h3; dsimp only at h3
                      split at h3
                      · next y rhs rest =>
                        simp only [allLitsLt, Bool.and_eq_true] at hlB
                        cases hor : matchOr rhs with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3
                          split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            simp [letE, callE, allLitsLt, allLitsLtList, hlx1, hlB.2.2]
                          · cases h3
                      · cases hor : matchOr body2 with
                        | none => simp [hor] at h3
                        | some _ =>
                          rw [hor] at h3; dsimp only at h3
                          split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            simp [callE, allLitsLt, allLitsLtList, hlx1]
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at h
        cases h4 : tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at h; simp only [Option.some.injEq] at h; subst h
          unfold tryFuseLetXorRotr4 at h4
          split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            obtain ⟨hla, hlb⟩ := allLitsLt_matchXor hx hlV
            simp only [allLitsLt, Bool.and_eq_true] at hlB
            split at h4
            · cases h4
            · split at h4
              · next d1 _ k1 d2 _ k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some _ =>
                    rw [hxr] at h4; dsimp only at h4
                    split at h4
                    · next y rhs rest =>
                      simp only [allLitsLt, Bool.and_eq_true] at hlB
                      cases hor : matchOr rhs with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4
                        split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp [letE, callE, allLitsLt, allLitsLtList, hla, hlb, hlB.2.2.2]
                        · cases h4
                    · cases hor : matchOr body2 with
                      | none => simp [hor] at h4
                      | some _ =>
                        rw [hor] at h4; dsimp only at h4
                        split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          simp [callE, allLitsLt, allLitsLtList, hla, hlb]
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at h
          unfold tryFuseLetXorRotrHalf at h
          cases hx : matchXor val with
          | none => simp [hx] at h
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at h; dsimp only at h
            obtain ⟨hla, hlb⟩ := allLitsLt_matchXor hx hlV
            split at h
            · next y rhs rest =>
              simp only [allLitsLt, Bool.and_eq_true] at hlB
              cases hor : matchOr rhs with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at h; dsimp only at h
                cases hrp : matchRotPair env e1 e2 with
                | none => simp [hrp] at h
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at h; dsimp only at h
                  split at h
                  · cases h
                  · cases hxr : xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at h
                    | some _ =>
                      rw [hxr] at h; simp only [Option.some.injEq] at h; subst h
                      simp [letE, callE, allLitsLt, allLitsLtList, hla, hlb, hlB.2]
            · cases hor : matchOr body with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at h; dsimp only at h
                cases hrp : matchRotPair env e1 e2 with
                | none => simp [hrp] at h
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at h; dsimp only at h
                  split at h
                  · cases h
                  · cases hxr : xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at h
                    | some _ =>
                      rw [hxr] at h; simp only [Option.some.injEq] at h; subst h
                      simp [callE, allLitsLt, allLitsLtList, hla, hlb]

mutual

theorem allLitsLt_fuseExpr {bnd : Nat} (hbnd : 32 ≤ bnd) (env : ConstEnv) :
    ∀ {e : Expr}, allLitsLt bnd e = true → allLitsLt bnd (fuseExpr env e) = true
  | .literal _, h | .var _, h | .global .., h => h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    allLitsLtList_fuseList hbnd env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    allLitsLt_fuseExpr hbnd env (e := x) h
  | .binary _ l r, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    simp [fuseExpr, allLitsLt, allLitsLt_fuseExpr hbnd env h.1, allLitsLt_fuseExpr hbnd env h.2]
  | .call nm ts xs, h => by
    simp only [fuseExpr]
    have hxs := allLitsLtList_fuseList hbnd env h
    cases htr : tryFuseCall env nm ts (fuseList env xs) with
    | some e' => simp only [Option.getD_some]; exact allLitsLt_tryFuseCall hbnd htr hxs
    | none => simp [allLitsLt, hxs]
  | .letValue p v b, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    have hv := allLitsLt_fuseExpr hbnd env h.1
    cases p with
    | bind nm =>
      simp only [fuseExpr]
      set env' : ConstEnv :=
        match extractU32Const? env (fuseExpr env v) with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      have hb := allLitsLt_fuseExpr hbnd env' h.2
      cases htr : tryFuseLet env nm (fuseExpr env v) (fuseExpr env' b) with
      | some e' => simp only [Option.getD_some]; exact allLitsLt_tryFuseLet htr hv hb
      | none => simp [allLitsLt, hv, hb]
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [fuseExpr, allLitsLt, hv, allLitsLt_fuseExpr hbnd (envRemove (patBoundNames _) env) h.2]
  | .matchValue s arms, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    simp [fuseExpr, allLitsLt, allLitsLt_fuseExpr hbnd env h.1, allLitsLtArms_fuseArms hbnd env h.2]

theorem allLitsLtList_fuseList {bnd : Nat} (hbnd : 32 ≤ bnd) (env : ConstEnv) :
    ∀ {xs : List Expr}, allLitsLtList bnd xs = true → allLitsLtList bnd (fuseList env xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allLitsLtList, Bool.and_eq_true] at h
    simp [fuseList, allLitsLtList, allLitsLt_fuseExpr hbnd env h.1, allLitsLtList_fuseList hbnd env h.2]

theorem allLitsLtArms_fuseArms {bnd : Nat} (hbnd : 32 ≤ bnd) (env : ConstEnv) :
    ∀ {arms : List (Pat × Expr)}, allLitsLtArms bnd arms = true →
      allLitsLtArms bnd (fuseArms env arms) = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [allLitsLtArms, Bool.and_eq_true] at h
    simp [fuseArms, allLitsLtArms,
      allLitsLt_fuseExpr hbnd (envRemove (patBoundNames p) env) h.1,
      allLitsLtArms_fuseArms hbnd env h.2]

end

mutual

theorem fuseExpr_preserves (env : ConstEnv) (bound : List String) :
    ∀ {e : Expr}, isSimpleExpr e = true → literalsBounded e = true → noLetShadow bound e = true →
      isSimpleExpr (fuseExpr env e) = true ∧
      literalsBounded (fuseExpr env e) = true ∧
      noLetShadow bound (fuseExpr env e) = true
  | .control .., hs, _, _ | .global .., hs, _, _ => by simp [isSimpleExpr] at hs
  | .literal _, _, _, _ | .var _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | .tuple xs, hs, hl, hn | .array xs, hs, hl, hn | .construct _ _ _ xs, hs, hl, hn
  | .constructAs _ _ _ xs, hs, hl, hn | .record _ xs, hs, hl, hn
  | .update _ xs, hs, hl, hn | .builtin _ xs, hs, hl, hn =>
    fuseList_preserves env bound hs hl hn
  | .repeat x _, hs, hl, hn | .index x _, hs, hl, hn | .slice x _ _, hs, hl, hn
  | .member x _, hs, hl, hn | .project x _, hs, hl, hn | .store x, hs, hl, hn
  | .load x, hs, hl, hn | .hint _ x _, hs, hl, hn | .neg x, hs, hl, hn =>
    fuseExpr_preserves env bound (e := x) hs hl hn
  | .binary _ l r, hs, hl, hn => by
    simp only [isSimpleExpr, literalsBounded, noLetShadow, Bool.and_eq_true] at hs hl hn
    obtain ⟨h1, h2, h3⟩ := fuseExpr_preserves env bound hs.1 hl.1 hn.1
    obtain ⟨h4, h5, h6⟩ := fuseExpr_preserves env bound hs.2 hl.2 hn.2
    exact ⟨by simp [fuseExpr, isSimpleExpr, h1, h4],
      by simp [fuseExpr, literalsBounded, h2, h5],
      by simp [fuseExpr, noLetShadow, h3, h6]⟩
  | .call nm ts xs, hs, hl, hn => by
    simp only [fuseExpr]
    obtain ⟨hs', hl', hn'⟩ := fuseList_preserves env bound hs (literalsBounded_call_args hl) hn
    cases htr : tryFuseCall env nm ts (fuseList env xs) with
    | some e' =>
      simp only [Option.getD_some]
      exact tryFuseCall_preserves htr hs' hl' hn'
    | none =>
      simp only [Option.getD_none]
      refine ⟨hs', ?_, hn'⟩
      cases ts with
      | none => exact hl'
      | some t =>
        cases t with
        | cons _ _ => exact hl'
        | nil =>
          cases xs with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | cons _ _ => exact hl'
            | nil =>
              simp only [fuseList, literalsBoundedList, Bool.and_true] at hl'
              simp only [fuseList, literalsBounded] at hl ⊢
              cases hof : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                simp only [hof, ↓reduceIte, Bool.and_eq_true] at hl ⊢
                exact ⟨allLitsLt_fuseExpr (by unfold natLimit; omega) env hl.1, hl'⟩
              | false =>
                simp only [hof, Bool.false_eq_true, ↓reduceIte] at hl ⊢
                cases hff : (nm == "UInt32::from_field") with
                | true =>
                  simp only [hff, ↓reduceIte, Bool.and_eq_true] at hl ⊢
                  exact ⟨allLitsLt_fuseExpr (by unfold U32.base; omega) env hl.1, hl'⟩
                | false =>
                  simp only [hff, Bool.false_eq_true, ↓reduceIte] at hl ⊢
                  exact hl'
  | .letValue p v b, hs, hl, hn => by
    simp only [isSimpleExpr, literalsBounded, noLetShadow, Bool.and_eq_true] at hs hl hn
    obtain ⟨hsV, hlV, hnV⟩ := fuseExpr_preserves env bound hs.1.2 hl.1 hn.1.2
    cases p with
    | bind nm =>
      simp only [fuseExpr]
      set env' : ConstEnv :=
        match extractU32Const? env (fuseExpr env v) with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      obtain ⟨hsB, hlB, hnB⟩ := fuseExpr_preserves env' (nm :: bound) hs.2 hl.2 hn.2
      cases htr : tryFuseLet env nm (fuseExpr env v) (fuseExpr env' b) with
      | some e' =>
        simp only [Option.getD_some]
        exact tryFuseLet_preserves htr hsV hsB hlV hlB hnV hnB
      | none =>
        simp only [Option.getD_none]
        refine ⟨by simp [isSimpleExpr, isSimplePat, hsV, hsB],
          by simp [literalsBounded, hlV, hlB], ?_⟩
        simp only [noLetShadow, patBoundNames, List.cons_append, List.nil_append,
          Bool.and_eq_true] at hn ⊢
        exact ⟨⟨hn.1.1, hnV⟩, hnB⟩
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      obtain ⟨hsB, hlB, hnB⟩ := fuseExpr_preserves _ _ hs.2 hl.2 hn.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [fuseExpr, isSimpleExpr, Bool.and_eq_true]; exact ⟨⟨hs.1.1, hsV⟩, hsB⟩
      · simp only [fuseExpr, literalsBounded, Bool.and_eq_true]; exact ⟨hlV, hlB⟩
      · simp only [fuseExpr, noLetShadow, Bool.and_eq_true]; exact ⟨⟨hn.1.1, hnV⟩, hnB⟩
  | .matchValue s arms, hs, hl, hn => by
    simp only [isSimpleExpr, literalsBounded, noLetShadow, Bool.and_eq_true] at hs hl hn
    obtain ⟨hsS, hlS, hnS⟩ := fuseExpr_preserves env bound hs.1 hl.1 hn.1
    obtain ⟨hsA, hlA, hnA⟩ := fuseArms_preserves env bound hs.2 hl.2 hn.2
    exact ⟨by simp [fuseExpr, isSimpleExpr, hsS, hsA],
      by simp [fuseExpr, literalsBounded, hlS, hlA],
      by simp [fuseExpr, noLetShadow, hnS, hnA]⟩

theorem fuseList_preserves (env : ConstEnv) (bound : List String) :
    ∀ {xs : List Expr}, isSimpleExprList xs = true → literalsBoundedList xs = true →
      noLetShadowList bound xs = true →
      isSimpleExprList (fuseList env xs) = true ∧
      literalsBoundedList (fuseList env xs) = true ∧
      noLetShadowList bound (fuseList env xs) = true
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | x :: xs, hs, hl, hn => by
    simp only [isSimpleExprList, literalsBoundedList, noLetShadowList, Bool.and_eq_true] at hs hl hn
    obtain ⟨h1, h2, h3⟩ := fuseExpr_preserves env bound hs.1 hl.1 hn.1
    obtain ⟨h4, h5, h6⟩ := fuseList_preserves env bound hs.2 hl.2 hn.2
    exact ⟨by simp [fuseList, isSimpleExprList, h1, h4],
      by simp [fuseList, literalsBoundedList, h2, h5],
      by simp [fuseList, noLetShadowList, h3, h6]⟩

theorem fuseArms_preserves (env : ConstEnv) (bound : List String) :
    ∀ {arms : List (Pat × Expr)}, isSimpleExprArms arms = true → literalsBoundedArms arms = true →
      noLetShadowArms bound arms = true →
      isSimpleExprArms (fuseArms env arms) = true ∧
      literalsBoundedArms (fuseArms env arms) = true ∧
      noLetShadowArms bound (fuseArms env arms) = true
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | (p, b) :: rest, hs, hl, hn => by
    simp only [isSimpleExprArms, literalsBoundedArms, noLetShadowArms, Bool.and_eq_true] at hs hl hn
    obtain ⟨h1, h2, h3⟩ := fuseExpr_preserves (envRemove (patBoundNames p) env)
      (patBoundNames p ++ bound) hs.1.2 hl.1 hn.1
    obtain ⟨h4, h5, h6⟩ := fuseArms_preserves env bound hs.2 hl.2 hn.2
    exact ⟨by simp [fuseArms, isSimpleExprArms, hs.1.1, h1, h4],
      by simp [fuseArms, literalsBoundedArms, h2, h5],
      by simp [fuseArms, noLetShadowArms, h3, h6]⟩

end

/-! ### Minimal, Strictly Typed, Non-Vacuous `PeepholeContracts` & `U32ExprSafe` -/

section PeepholeSound

variable {F : Type} [Field F] [DecidableEq F]

/-- Canonical 4-byte `SourceValue F` encoding of `n : Nat`. -/
def u32ValOfNat (F : Type) [NatCast F] (n : Nat) : SourceValue F :=
  .tuple [
    .field ((n % 256 : Nat) : F),
    .field (((n / 256) % 256 : Nat) : F),
    .field (((n / 65536) % 256 : Nat) : F),
    .field (((n / 16777216) % 256 : Nat) : F)]

omit [DecidableEq F] in
theorem isU32Val_u32ValOfNat {n : Nat} (hn : n < U32.base) :
    isU32Val n (u32ValOfNat F n) := by
  refine ⟨n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
    by omega, by omega, by omega, by omega, ?_, rfl⟩
  unfold U32.pack U32.base at *; omega

omit [DecidableEq F] in
theorem fieldCompatible_toU32Compatible (fc : FieldCompatible F) : U32.Compatible F :=
  fun _ ha _ hb heq =>
    fc (lt_trans (b := 3 * U32.base) ha (by unfold U32.base; decide))
       (lt_trans (b := 3 * U32.base) hb (by unfold U32.base; decide)) heq

omit [DecidableEq F] in
theorem isU32Val_ne_field {n : Nat} {x : F} (h : isU32Val n (.field x)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, heq⟩ := h
  cases heq

/-- Minimal, self-contained, strictly typed, **non-vacuous** operational contract bundle
for whole-expression backward simulation of `Peephole.fuseExpr`, `Peephole.lowerByteShifts`,
and `Peephole.rewriteExpr` at bounded U32-helper call depth `< dU32`.

Every constructive builder (`*_mk`) quantifies strictly over well-typed `.field` or
4-byte `isU32Val` values (never unconstrained `SourceValue F`), eliminating root vacuity. -/
structure PeepholeContracts (world : World F) (dU32 : Nat) : Prop where
  /-- Natural casts are injective below `2^57`. -/
  fc : FieldCompatible F
  /-- Backward `EvalFn` contracts for `UInt32` ops and `u32_shr`/`u32_shl`. -/
  u32 : U32Contracts world
  /-- Backward contract for `UInt32::sub` on checked `UInt32` words. -/
  sub : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::sub" [wa, wb] h r h' →
    isU32Val ((U32.base + a - b) % U32.base) r ∧ h' = h
  /-- `UInt32::sub` never succeeds on raw `.field` operands (it projects 4 bytes). -/
  sub_not_field_left : ∀ x wb h r h', ¬ EvalFn world "UInt32::sub" [.field x, wb] h r h'
  sub_not_field_right : ∀ wa y h r h', ¬ EvalFn world "UInt32::sub" [wa, .field y] h r h'
  /-- Backward contract for `UInt32::from_field` on a raw field value. -/
  from_field : ∀ v h r h',
    EvalFn world "UInt32::from_field" [v] h r h' →
    ∃ n, n < U32.base ∧ v = .field (n : F) ∧ isU32Val n r ∧ h' = h
  /-- Backward contract for `UInt32::from_fields` on a 4-field byte array. -/
  from_fields : ∀ v0 v1 v2 v3 h r h',
    EvalFn world "UInt32::from_fields" [.tuple [v0, v1, v2, v3]] h r h' →
    ∃ b0 b1 b2 b3 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      v0 = .field (b0 : F) ∧ v1 = .field (b1 : F) ∧
      v2 = .field (b2 : F) ∧ v3 = .field (b3 : F) ∧
      isU32Val (U32.pack b0 b1 b2 b3) r ∧ h' = h
  /-- Backward contract for `Prog::u32_of_field` on a raw field value. -/
  u32_of_field : ∀ v h r h',
    EvalFn world (qualified "u32_of_field") [v] h r h' →
    ∃ k : Nat, k < natLimit ∧ v = .field (k : F) ∧ isU32Val (k % U32.base) r ∧ h' = h
  /-- Every callee in `isPureU32Callee` is heap-pure (leaves the heap unchanged). -/
  pureCallee : ∀ nm args h r h',
    isPureU32Callee nm = true →
    EvalFn world (qualifyName nm) args h r h' →
    h' = h
  -- Strictly typed constructive forward builders at call depth `< dU32`:
  from_field_mk : ∀ n w h, isU32Val n w →
    ∃ d0 < dU32, EvalFnN world d0 "UInt32::from_field" [.field (n : F)] h w h
  from_fields_mk : ∀ n w h, isU32Val n w →
    ∃ d0 < dU32, EvalFnN world d0 "UInt32::from_fields" [w] h w h
  u32_of_field_mk : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
    ∃ d0 < dU32, EvalFnN world d0 (qualified "u32_of_field") [.field (n : F)] h w h
  add_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((a + b) % U32.base) wr →
    ∃ d0 < dU32, EvalFnN world d0 "UInt32::add" [wa, wb] h wr h
  sub_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((U32.base + a - b) % U32.base) wr →
    ∃ d0 < dU32, EvalFnN world d0 "UInt32::sub" [wa, wb] h wr h
  xor_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val (Nat.xor a b) wr →
    ∃ d0 < dU32, EvalFnN world d0 "UInt32::xor" [wa, wb] h wr h
  or_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val (a ||| b) wr →
    ∃ d0 < dU32, EvalFnN world d0 "UInt32::or" [wa, wb] h wr h
  shr_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val (a >>> (b % 32)) wr →
    ∃ d0 < dU32, EvalFnN world d0 (qualified "u32_shr") [wa, wb] h wr h
  shl_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((a <<< (b % 32)) % U32.base) wr →
    ∃ d0 < dU32, EvalFnN world d0 (qualified "u32_shl") [wa, wb] h wr h

/-- All evaluated argument values of `xs` are valid `isU32Val` words whenever `EvalArgsN` succeeds. -/
def U32ArgsAllWords (world : World F) (xs : List Expr)
    (locals : Environment F Nat) (h : Heap F) : Prop :=
  ∀ d vs h', EvalArgsN world d [] locals (xs.map (qualifyExprF F)) h vs h' →
    ∀ v ∈ vs, ∃ n, isU32Val n v

mutual

/-- Semantic U32-operand validity for `e` at `(locals, h)`: every subexpression appearing in
a `takesU32Args` operand slot evaluates to an `isU32Val` word whenever all arguments of that
call evaluate. Holds trivially (`True`) on all `UInt32`-free expressions, and follows directly
from `TVR` / `BTVR` / `ValOk` on well-typed lowered programs. -/
def U32ExprSafe (world : World F) : Expr → Environment F Nat → Heap F → Prop
  | .literal _, _, _ | .var _, _, _ | .global .., _, _ => True
  | .repeat x _, loc, h | .index x _, loc, h | .slice x _ _, loc, h
  | .member x _, loc, h | .project x _, loc, h | .store x, loc, h
  | .load x, loc, h | .hint _ x _, loc, h | .neg x, loc, h | .control _ x, loc, h =>
    U32ExprSafe world x loc h
  | .binary _ l r, loc, h =>
    U32ExprSafe world l loc h ∧
    ∀ d1 vl h1, EvalExprN world d1 [] loc (qualifyExprF F l) h vl h1 →
      U32ExprSafe world r loc h1
  | .tuple xs, loc, h | .array xs, loc, h | .construct _ _ _ xs, loc, h
  | .constructAs _ _ _ xs, loc, h | .record _ xs, loc, h
  | .update _ xs, loc, h | .builtin _ xs, loc, h =>
    U32ArgsSafe world xs loc h
  | .call nm _ xs, loc, h =>
    U32ArgsSafe world xs loc h ∧
    (takesU32Args nm = true → U32ArgsAllWords world xs loc h)
  | .letValue p v b, loc, h =>
    U32ExprSafe world v loc h ∧
    ∀ d1 vv h1 bs, EvalExprN world d1 [] loc (qualifyExprF F v) h vv h1 →
      world.matchPattern [] h1 (qualifyPatF F p) vv = .ok (some bs) →
      U32ExprSafe world b (bs ++ loc) h1
  | .matchValue s arms, loc, h =>
    U32ExprSafe world s loc h ∧
    ∀ d1 vs h1, EvalExprN world d1 [] loc (qualifyExprF F s) h vs h1 →
      U32ArmsSafe world arms loc h1 vs

def U32ArgsSafe (world : World F) : List Expr → Environment F Nat → Heap F → Prop
  | [], _, _ => True
  | x :: xs, loc, h =>
    U32ExprSafe world x loc h ∧
    ∀ d1 vx h1, EvalExprN world d1 [] loc (qualifyExprF F x) h vx h1 →
      U32ArgsSafe world xs loc h1

def U32ArmsSafe (world : World F) :
    List (Pat × Expr) → Environment F Nat → Heap F → SourceValue F → Prop
  | [], _, _, _ => True
  | (p, b) :: rest, loc, h, vs =>
    (∀ bs, world.matchPattern [] h (qualifyPatF F p) vs = .ok (some bs) →
      U32ExprSafe world b (bs ++ loc) h) ∧
    U32ArmsSafe world rest loc h vs

end

theorem u32ArmsSafe_mem {world : World F} :
    ∀ {arms : List (Pat × Expr)} {loc : Environment F Nat} {h : Heap F} {vs : SourceValue F}
      {p : Pat} {b : Expr} {bs : Environment F Nat},
      U32ArmsSafe world arms loc h vs → (p, b) ∈ arms →
      world.matchPattern [] h (qualifyPatF F p) vs = .ok (some bs) →
      U32ExprSafe world b (bs ++ loc) h
  | [], _, _, _, _, _, _, _, hmem, _ => by cases hmem
  | (p0, b0) :: rest, _, _, _, p, b, bs, hsafe, hmem, hm => by
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact hsafe.1 bs hm
    · exact u32ArmsSafe_mem hsafe.2 htl hm

/-- Runtime agreement invariant for `ConstEnv`: every `(nm, k)` tracked in `env` is bound in
`locals` to either a checked `isU32Val k v` word OR a raw `.field (n : F)` with `n % 2^32 = k`. -/
def ConstEnvOk (env : ConstEnv) (locals : Environment F Nat) : Prop :=
  ∀ nm k, env.lookup nm = some k →
    ∃ v, locals.find? (·.1 == nm) = some (nm, v) ∧
      (isU32Val k v ∨ ∃ n : Nat, v = .field (n : F) ∧ n % U32.base = k)

omit [Field F] [DecidableEq F] in
private theorem lookup_envRemove {names : List String} {env : ConstEnv} {nm : String} {k : Nat}
    (h : (envRemove names env).lookup nm = some k) :
    nm ∉ names ∧ env.lookup nm = some k := by
  induction env with
  | nil => simp [envRemove] at h
  | cons p tl ih =>
    rcases p with ⟨a, va⟩
    simp only [envRemove, List.filter_cons] at h
    by_cases ha : names.contains a = true
    · simp only [ha, Bool.not_true] at h
      obtain ⟨hnm, htl⟩ := ih h
      have hne : nm ≠ a := fun heq => hnm (heq ▸ List.contains_iff_mem.mp ha)
      exact ⟨hnm, by simp [List.lookup, beq_false_of_ne hne, htl]⟩
    · have haf : names.contains a = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.not_false, ite_true, List.lookup] at h
      by_cases heq : nm = a
      · subst heq
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨fun hm => ha (List.contains_iff_mem.mpr hm), by simp [List.lookup]⟩
      · simp only [beq_false_of_ne heq] at h
        obtain ⟨hnm, htl⟩ := ih h
        exact ⟨hnm, by simp [List.lookup, beq_false_of_ne heq, htl]⟩

omit [DecidableEq F] in
private theorem constEnvOk_append_remove {env : ConstEnv} {bs locals : Environment F Nat}
    {names : List String} (hce : ConstEnvOk env locals) (hnames : bs.map Prod.fst = names) :
    ConstEnvOk (envRemove names env) (bs ++ locals) := by
  intro nm k hlook
  obtain ⟨hni, hlook'⟩ := lookup_envRemove hlook
  obtain ⟨v, hv, hval⟩ := hce nm k hlook'
  refine ⟨v, ?_, hval⟩
  rw [List.find?_append]
  have hnone : bs.find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    exact hni (hnames ▸ List.mem_map.mpr ⟨p, hp, heq⟩)
  rw [hnone]; exact hv

omit [DecidableEq F] in
private theorem constEnvOk_cons_not_mem {env : ConstEnv} {locals : Environment F Nat}
    {nm : String} {v : SourceValue F} (hce : ConstEnvOk env locals)
    (hnot : nm ∉ env.map Prod.fst) :
    ConstEnvOk env ((nm, v) :: locals) := by
  intro y k hlook
  have hyMem : y ∈ env.map Prod.fst := by
    clear hce hnot
    induction env with
    | nil => simp [List.lookup] at hlook
    | cons p tl ih =>
      rcases p with ⟨a, va⟩
      simp only [List.lookup] at hlook
      by_cases hya : y = a
      · subst hya; exact List.mem_cons_self
      · simp only [beq_false_of_ne hya] at hlook
        exact List.mem_cons_of_mem _ (ih hlook)
  have hne : nm ≠ y := fun heq => hnot (heq ▸ hyMem)
  obtain ⟨vy, hvy, hval⟩ := hce y k hlook
  exact ⟨vy, by simp [beq_false_of_ne hne, hvy], hval⟩

omit [DecidableEq F] in
private theorem constEnvOk_cons_some {env : ConstEnv} {locals : Environment F Nat}
    {nm : String} {k : Nat} {v : SourceValue F} (hce : ConstEnvOk env locals)
    (hv : isU32Val k v ∨ ∃ n : Nat, v = .field (n : F) ∧ n % U32.base = k) :
    ConstEnvOk ((nm, k) :: envRemove [nm] env) ((nm, v) :: locals) := by
  intro y ky hlook
  by_cases hyn : y = nm
  · subst hyn
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
    subst hlook
    exact ⟨v, by simp, hv⟩
  · simp only [List.lookup, beq_false_of_ne hyn] at hlook
    exact constEnvOk_append_remove (bs := [(nm, v)]) hce rfl y ky hlook

omit [Field F] [DecidableEq F] in
private theorem envRemove_mem_sub {names : List String} {env : ConstEnv} {x : String}
    (hx : x ∈ (envRemove names env).map Prod.fst) : x ∈ env.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩

/-! ### `EvalExprN` Inversion Helpers & Local-Environment Congruence -/

private theorem evalExprN_call1_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {a : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [a]) h r h') :
    ∃ d' va hm, d' < d ∧
      EvalExprN world d [] locals a h va hm ∧
      EvalFnN world d' nm [va] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ha ht =>
  cases ht
  exact ⟨d', _, hm, hlt, ha, hcal⟩

private theorem evalExprN_call2_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {a b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [a, b]) h r h') :
    ∃ d' va vb h1 hm, d' < d ∧
      EvalExprN world d [] locals a h va h1 ∧
      EvalExprN world d [] locals b h1 vb hm ∧
      EvalFnN world d' nm [va, vb] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ha ht1 =>
  cases ht1 with | cons hb ht2 =>
  cases ht2
  exact ⟨d', _, _, _, hm, hlt, ha, hb, hcal⟩

private theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {nm : String} {a b c : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call nm (some []) [a, b, c]) h r h') :
    ∃ d' va vb vc h1 h2 hm, d' < d ∧
      EvalExprN world d [] locals a h va h1 ∧
      EvalExprN world d [] locals b h1 vb h2 ∧
      EvalExprN world d [] locals c h2 vc hm ∧
      EvalFnN world d' nm [va, vb, vc] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons ha ht1 =>
  cases ht1 with | cons hb ht2 =>
  cases ht2 with | cons hc ht3 =>
  cases ht3
  exact ⟨d', _, _, _, _, _, hm, hlt, ha, hb, hc, hcal⟩

private theorem evalExprN_array4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons h0 t0 =>
    cases t0 with | cons h1 t1 =>
    cases t1 with | cons h2 t2 =>
    cases t2 with | cons h3 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, _, _, h0, h1, h2, h3, rfl⟩

private theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e i) h r h') :
    ∃ v, EvalExprN world d types locals e h v h' ∧ projectValue v i = .ok r := by
  cases ev with | index evE hp => exact ⟨_, evE, hp⟩

private theorem evalExprN_let_tuple2_wild_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x : String} {v b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.letValue (.tuple [.bind x, .wildcard]) v b) h r h') :
    ∃ vx vw hm,
      EvalExprN world d types locals v h (.tuple [vx, vw]) hm ∧
      EvalExprN world d types ((x, vx) :: locals) b hm r h' := by
  cases ev with
  | letValue evV hm evB =>
    rename_i input _ bindings
    cases input with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      rcases vs with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
      · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
      · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
      · simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
          pure, Except.pure] at hm
        subst hm
        exact ⟨v1, v2, _, evV, evB⟩
      · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {α β : Type}
    (f : β → SourceValue F → Except EvalError (Option (Environment F Nat))) (g : α → β) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith f (l.map g) vs = matchListWith (fun a v => f (g a) v) l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases f (g a) v with
    | error _ => rfl
    | ok o => cases o <;> simp [matchListWith_map]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach {α : Type}
    (f : α → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith (fun p val => f p.val val) l.attach vs = matchListWith f l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.attach_cons, matchListWith, bind, Except.bind]
    cases f a v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ => rw [matchListWith_map, matchListWith_attach f tl vt]

mutual

private theorem matchPattern_names_of_simple {world : World F} {h : Heap F} :
    ∀ {p : Pat} {v : SourceValue F} {bs : Environment F Nat},
      isSimplePat p = true →
      world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      bs.map Prod.fst = patBoundNames p
  | .literal c, v, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field x =>
      by_cases hx : (c : F) = x
      · subst hx; simp [Aiur.Pattern.bindings] at hm; subst hm; rfl
      · simp [Aiur.Pattern.bindings, hx] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | .wildcard, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; rfl
  | .bind x, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; rfl
  | .tuple ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .array ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .construct ty ctor ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | construct nm c vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases htest : (nm != constructorName [] (qualifyTy ty) || c != ctor || (ps.length != vals.length)) = true
      · simp [htest, pure, Except.pure] at hm
      · simp only [htest, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .global .., _, _, hs, _ | .load _, _, _, hs, _ | .orElse .., _, _, hs, _
  | .repeat .., _, _, hs, _ | .record .., _, _, hs, _ | .constructAs .., _, _, hs, _ => by
    simp [isSimplePat] at hs

private theorem matchPatternList_names_of_simple {world : World F} {h : Heap F} :
    ∀ {qs : List Pat} {vs : List (SourceValue F)} {bs : Environment F Nat},
      isSimplePatList qs = true →
      matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) qs vs = .ok (some bs) →
      bs.map Prod.fst = patBoundNamesList qs
  | [], [], bs, _, hml => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
    subst hml; rfl
  | [], _ :: _, _, _, hml | _ :: _, [], _, _, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | q :: qt, v :: vt, bs, hsp, hml => by
    simp only [isSimplePatList, Bool.and_eq_true] at hsp
    simp only [matchListWith, bind, Except.bind] at hml
    cases h1 : world.matchPattern [] h (qualifyPatF F q) v with
    | error _ => simp [h1] at hml
    | ok o1 =>
      cases o1 with
      | none => simp [h1, pure, Except.pure] at hml
      | some b1 =>
        simp only [h1] at hml
        cases h2 : matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) qt vt with
        | error _ => simp [h2] at hml
        | ok o2 =>
          cases o2 with
          | none => simp [h2, pure, Except.pure] at hml
          | some b2 =>
            simp only [h2, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
            subst hml
            simp [patBoundNamesList,
              matchPattern_names_of_simple hsp.1 h1,
              matchPatternList_names_of_simple hsp.2 h2]

end

private theorem selectArm_map_inv {world : World F} {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {bs : Environment F Nat} {bodyF : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) = .ok (some (bs, bodyF)) →
      ∃ p b, (p, b) ∈ arms ∧ bodyF = qualifyExprF F b ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)
  | [], _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, bs, bodyF, hsel => by
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok o =>
      cases o with
      | some bs' =>
        simp only [hm, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, List.mem_cons_self, rfl, hm⟩
      | none =>
        simp only [hm] at hsel
        obtain ⟨p', b', hmem, heq, hm'⟩ := selectArm_map_inv hsel
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, heq, hm'⟩

omit [Field F] [DecidableEq F] in
private theorem find?_append_agree {bs loc1 loc2 : Environment F Nat} {x : String}
    (h : x ∉ bs.map Prod.fst → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) :
    (bs ++ loc1).find? (·.1 == x) = (bs ++ loc2).find? (·.1 == x) := by
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == x) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    apply h
    intro hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    have hnone := List.find?_eq_none.mp hf p hp
    simp at hnone

omit [DecidableEq F] in
private theorem map_qualifyExprF (xs : List Expr) :
    List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) (List.map qualifyExpr xs) =
      xs.map (qualifyExprF F) := by
  simp [qualifyExprF, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem map_qualifyArmsF (arms : List (Pat × Expr)) :
    List.map (fun arm => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) arm.1,
        Aiur.Generic.Expr.map (Nat.cast : Nat → F) arm.2))
      (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) arms) =
    arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2) := by
  simp [qualifyPatF, qualifyExprF, List.map_map, Function.comp_def]

mutual

/-- Local-environment congruence for `EvalExprN` on ALL simple expressions (including U32 calls!). -/
theorem evalExprN_localsAgree {world : World F} {d : Nat} :
    ∀ {e : Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isSimpleExpr e = true →
      (∀ x, occursFree x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalExprN world d [] loc1 (qualifyExprF F e) h r h' →
      EvalExprN world d [] loc2 (qualifyExprF F e) h r h'
  | .control .., _, _, _, _, _, hc, _, _ | .global .., _, _, _, _, _, hc, _, _ => by
    simp [isSimpleExpr] at hc
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev; exact .literal
  | .var nm, _, _, _, _, _, _, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev
    exact .var (by rw [← hag nm (by simp [occursFree])]; exact hl)
  | .tuple xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .array xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .repeat x n, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_localsAgree hc hag item)
  | .index x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_localsAgree hc hag item) hp
  | .slice x s t, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_localsAgree hc hag item) hs
  | .builtin op xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_localsAgree hc (fun x hx => hag x hx) items) ha
  | .update ps xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_localsAgree hc (fun x hx => hag x hx) items) ha
  | .record hd xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .member x f, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_localsAgree hc hag item) hp
  | .construct n ts c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .constructAs ps t c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_localsAgree hc (fun x hx => hag x hx) items)
  | .project x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_localsAgree hc hag item) hp
  | .store x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_localsAgree hc hag item)
  | .load x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_localsAgree hc hag item) hl
  | .hint t x ch, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_localsAgree hc hag item) ht
  | .neg x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_localsAgree hc hag item) hop
  | .binary op l r, _, _, _, _, _, hc, hag, ev => by
    simp only [isSimpleExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_localsAgree hc.1 (fun x hx => hag x (by simp [occursFree, hx])) el)
        (evalExprN_localsAgree hc.2 (fun x hx => hag x (by simp [occursFree, hx])) er) hop
  | .call nm ts xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal =>
      exact .call hlt (evalArgsN_localsAgree hc (fun x hx => hag x hx) items) hcal
  | .letValue p v b, _, _, _, _, _, hc, hag, ev => by
    simp only [isSimpleExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      have hnames := matchPattern_names_of_simple hp hm
      refine .letValue
        (evalExprN_localsAgree hv (fun x hx => hag x (by simp [occursFree, hx])) evV) hm ?_
      apply evalExprN_localsAgree hb _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      exact hag x (by simp [occursFree, hnotmem, hx])
  | .matchValue s arms, _, _, _, _, _, hc, hag, ev => by
    simp only [isSimpleExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have hsel' := hsel
      rw [map_qualifyArmsF] at hsel'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel'
      have hpa := (isSimpleExprArms_iff.mp hc.2) (p, b) hmem
      have hnames := matchPattern_names_of_simple hpa.1 hm
      refine .matchValue
        (evalExprN_localsAgree hc.1 (fun x hx => hag x (by simp [occursFree, hx])) evS)
        hsel ?_
      apply evalExprN_localsAgree hpa.2 _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      have hmemArm : occursFreeArms x arms = true := by
        clear evS hsel hsel' evB hm hnames hc hag
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp [occursFreeArms, hnotmem, hx]
          · simp [occursFreeArms, ih htl]
      exact hag x (by simp [occursFree, hmemArm])
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_localsAgree {world : World F} {d : Nat} :
    ∀ {xs : List Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {ws : List (SourceValue F)},
      isSimpleExprList xs = true →
      (∀ x, occursFreeList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalArgsN world d [] loc1 (xs.map (qualifyExprF F)) h ws h' →
      EvalArgsN world d [] loc2 (xs.map (qualifyExprF F)) h ws h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, _, hc, hag, ev => by
    simp only [isSimpleExprList, Bool.and_eq_true] at hc
    cases ev with
    | cons hd rest =>
      exact .cons
        (evalExprN_localsAgree hc.1 (fun x hx => hag x (by simp [occursFreeList, hx])) hd)
        (evalArgsN_localsAgree hc.2 (fun x hx => hag x (by simp [occursFreeList, hx])) rest)
termination_by xs => sizeOf xs

end

mutual

/-- Local-environment congruence for `U32ExprSafe`. -/
theorem u32ExprSafe_localsAgree {world : World F} :
    ∀ {e : Expr} {loc1 loc2 : Environment F Nat} {h : Heap F},
      isSimpleExpr e = true →
      (∀ x, occursFree x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      U32ExprSafe world e loc1 h →
      U32ExprSafe world e loc2 h
  | .control .., _, _, _, hc, _, _ | .global .., _, _, _, hc, _, _ => by simp [isSimpleExpr] at hc
  | .literal _, _, _, _, _, _, _ | .var _, _, _, _, _, _, _ => trivial
  | .repeat x _, _, _, _, hc, hag, hs | .index x _, _, _, _, hc, hag, hs
  | .slice x _ _, _, _, _, hc, hag, hs | .member x _, _, _, _, hc, hag, hs
  | .project x _, _, _, _, hc, hag, hs | .store x, _, _, _, hc, hag, hs
  | .load x, _, _, _, hc, hag, hs | .hint _ x _, _, _, _, hc, hag, hs
  | .neg x, _, _, _, hc, hag, hs =>
    u32ExprSafe_localsAgree (e := x) hc hag hs
  | .binary _ l r, _, _, _, hc, hag, hs => by
    simp only [isSimpleExpr, Bool.and_eq_true] at hc
    refine ⟨u32ExprSafe_localsAgree hc.1 (fun x hx => hag x (by simp [occursFree, hx])) hs.1, ?_⟩
    intro d1 vl h1 evL
    have evL1 := evalExprN_localsAgree hc.1 (fun x hx => (hag x (by simp [occursFree, hx])).symm) evL
    exact u32ExprSafe_localsAgree hc.2 (fun x hx => hag x (by simp [occursFree, hx])) (hs.2 d1 vl h1 evL1)
  | .tuple xs, _, _, _, hc, hag, hs | .array xs, _, _, _, hc, hag, hs
  | .construct _ _ _ xs, _, _, _, hc, hag, hs | .constructAs _ _ _ xs, _, _, _, hc, hag, hs
  | .record _ xs, _, _, _, hc, hag, hs | .update _ xs, _, _, _, hc, hag, hs
  | .builtin _ xs, _, _, _, hc, hag, hs =>
    u32ArgsSafe_localsAgree hc (fun x hx => hag x hx) hs
  | .call nm _ xs, _, _, _, hc, hag, hs => by
    refine ⟨u32ArgsSafe_localsAgree hc (fun x hx => hag x hx) hs.1, ?_⟩
    intro ht d1 vs h1 evArgs
    have evArgs1 := evalArgsN_localsAgree hc (fun x hx => (hag x hx).symm) evArgs
    exact hs.2 ht d1 vs h1 evArgs1
  | .letValue p v b, _, _, _, hc, hag, hs => by
    simp only [isSimpleExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc
    refine ⟨u32ExprSafe_localsAgree hv (fun x hx => hag x (by simp [occursFree, hx])) hs.1, ?_⟩
    intro d1 vv h1 bs evV hm
    have evV1 := evalExprN_localsAgree hv (fun x hx => (hag x (by simp [occursFree, hx])).symm) evV
    have hnames := matchPattern_names_of_simple hp hm
    apply u32ExprSafe_localsAgree hb _ (hs.2 d1 vv h1 bs evV1 hm)
    intro x hx
    apply find?_append_agree
    intro hnotmem; rw [hnames] at hnotmem
    exact hag x (by simp [occursFree, hnotmem, hx])
  | .matchValue s arms, _, _, _, hc, hag, hs => by
    simp only [isSimpleExpr, Bool.and_eq_true] at hc
    refine ⟨u32ExprSafe_localsAgree hc.1 (fun x hx => hag x (by simp [occursFree, hx])) hs.1, ?_⟩
    intro d1 vs h1 evS
    have evS1 := evalExprN_localsAgree hc.1 (fun x hx => (hag x (by simp [occursFree, hx])).symm) evS
    exact u32ArmsSafe_localsAgree hc.2 (fun x hx => hag x (by simp [occursFree, hx])) (hs.2 d1 vs h1 evS1)

theorem u32ArgsSafe_localsAgree {world : World F} :
    ∀ {xs : List Expr} {loc1 loc2 : Environment F Nat} {h : Heap F},
      isSimpleExprList xs = true →
      (∀ x, occursFreeList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      U32ArgsSafe world xs loc1 h →
      U32ArgsSafe world xs loc2 h
  | [], _, _, _, _, _, _ => trivial
  | x :: xs, _, _, _, hc, hag, hs => by
    simp only [isSimpleExprList, Bool.and_eq_true] at hc
    refine ⟨u32ExprSafe_localsAgree hc.1 (fun y hy => hag y (by simp [occursFreeList, hy])) hs.1, ?_⟩
    intro d1 vx h1 evX
    have evX1 := evalExprN_localsAgree hc.1 (fun y hy => (hag y (by simp [occursFreeList, hy])).symm) evX
    exact u32ArgsSafe_localsAgree hc.2 (fun y hy => hag y (by simp [occursFreeList, hy])) (hs.2 d1 vx h1 evX1)

theorem u32ArmsSafe_localsAgree {world : World F} :
    ∀ {arms : List (Pat × Expr)} {loc1 loc2 : Environment F Nat} {h : Heap F} {vs : SourceValue F},
      isSimpleExprArms arms = true →
      (∀ x, occursFreeArms x arms = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      U32ArmsSafe world arms loc1 h vs →
      U32ArmsSafe world arms loc2 h vs
  | [], _, _, _, _, _, _, _ => trivial
  | (p, b) :: rest, _, _, _, _, hc, hag, hs => by
    simp only [isSimpleExprArms, Bool.and_eq_true] at hc
    refine ⟨fun bs hm => ?_, u32ArmsSafe_localsAgree hc.2 (fun x hx => hag x (by simp [occursFreeArms, hx])) hs.2⟩
    have hnames := matchPattern_names_of_simple hc.1.1 hm
    apply u32ExprSafe_localsAgree hc.1.2 _ (hs.1 bs hm)
    intro x hx
    apply find?_append_agree
    intro hnotmem; rw [hnames] at hnotmem
    exact hag x (by simp [occursFreeArms, hnotmem, hx])

end

/-! ### Heap Purity (`isHeapPure`, `isPureU32Atom`) & `extractU32Const?` Soundness / Builder -/

mutual

/-- Every `isHeapPure` expression leaves the heap strictly unchanged under `PeepholeContracts`. -/
theorem evalExprN_isHeapPure {world : World F} {dU32 d : Nat} (C : PeepholeContracts world dU32) :
    ∀ {e : Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isHeapPure e = true →
      EvalExprN world d [] locals (qualifyExprF F e) h r h' →
      h' = h
  | .literal _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    exact (evalExprN_literal_inv ev).2
  | .var _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    exact (evalExprN_var_inv ev).2
  | .tuple xs, _, _, _, _, hp, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev; rw [map_qualifyExprF] at ev
    cases ev with | tuple items => exact evalArgsN_isHeapPure C hp items
  | .array xs, _, _, _, _, hp, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev; rw [map_qualifyExprF] at ev
    cases ev with | array items => exact evalArgsN_isHeapPure C hp items
  | .index x _, _, _, _, _, hp, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | index item _ => exact evalExprN_isHeapPure C (e := x) hp item
  | .project x _, _, _, _, _, hp, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | project item _ => exact evalExprN_isHeapPure C (e := x) hp item
  | .neg x, _, _, _, _, hp, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | neg item _ => exact evalExprN_isHeapPure C (e := x) hp item
  | .binary _ l r, _, _, _, _, hp, ev => by
    simp only [isHeapPure, Bool.and_eq_true] at hp
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | binary el er _ =>
      have h1 := evalExprN_isHeapPure C hp.1 el; subst h1
      exact evalExprN_isHeapPure C hp.2 er
  | .call nm ts xs, _, _, _, _, hp, ev => by
    cases ts with
    | none => simp [isHeapPure] at hp
    | some t =>
      cases t with
      | cons _ _ => simp [isHeapPure] at hp
      | nil =>
        simp only [isHeapPure, Bool.and_eq_true] at hp
        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
          Aiur.Generic.Expr.map] at ev
        rw [map_qualifyExprF] at ev
        obtain ⟨_, _, _, _, hargs, hcal⟩ := evalExprN_call_inv ev
        have h1 := evalArgsN_isHeapPure C hp.2 hargs; subst h1
        exact C.pureCallee nm _ _ _ _ hp.1 hcal.toEvalFn
  | .global .., _, _, _, _, hp, _ | .repeat .., _, _, _, _, hp, _ | .slice .., _, _, _, _, hp, _
  | .construct .., _, _, _, _, hp, _ | .constructAs .., _, _, _, _, hp, _
  | .record .., _, _, _, _, hp, _ | .member .., _, _, _, _, hp, _ | .update .., _, _, _, _, hp, _
  | .builtin .., _, _, _, _, hp, _ | .store _, _, _, _, _, hp, _ | .load _, _, _, _, _, hp, _
  | .hint .., _, _, _, _, hp, _ | .letValue .., _, _, _, _, hp, _
  | .matchValue .., _, _, _, _, hp, _ | .control .., _, _, _, _, hp, _ => by
    simp [isHeapPure] at hp

theorem evalArgsN_isHeapPure {world : World F} {dU32 d : Nat} (C : PeepholeContracts world dU32) :
    ∀ {xs : List Expr} {locals : Environment F Nat} {h h' : Heap F} {ws : List (SourceValue F)},
      isHeapPureList xs = true →
      EvalArgsN world d [] locals (xs.map (qualifyExprF F)) h ws h' →
      h' = h
  | [], _, _, _, _, _, ev => by cases ev; rfl
  | x :: xs, _, _, _, _, hp, ev => by
    simp only [isHeapPureList, Bool.and_eq_true] at hp
    cases ev with
    | cons hd tl =>
      have h1 := evalExprN_isHeapPure C hp.1 hd; subst h1
      exact evalArgsN_isHeapPure C hp.2 tl

end

/-- Any `isPureU32Atom` leaves the heap unchanged and re-evaluates identically at any heap `h2`. -/
theorem evalExprN_isPureU32Atom_heapIndep {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {locals : Environment F Nat}
    {e : Expr} {h h' h2 : Heap F} {r : SourceValue F}
    (hatom : isPureU32Atom e = true) (hlb : literalsBounded e = true)
    (ev : EvalExprN world d [] locals (qualifyExprF F e) h r h') :
    h' = h ∧
    EvalExprN world (depthBump d dU32 (u32CallCount e)) [] locals (qualifyExprF F e) h2 r h2 := by
  unfold isPureU32Atom at hatom
  split at hatom
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev
    exact ⟨rfl, .var hl⟩
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
    exact ⟨rfl, .literal⟩
  · next nm n =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hatom
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨_, v0, hm, _, evL, hfn⟩ := evalExprN_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
    have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
      simp [instanceName, Instance.symbol]
    rcases hatom with (rfl | rfl) | rfl
    · have hnLt : n < natLimit := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨k, hk, hfeq, hr, rfl⟩ := C.u32_of_field _ _ _ _ hfn.toEvalFn
      have hnk : n = k := C.fc.natCast_inj56 hnLt hk (Value.field.inj hfeq)
      subst hnk
      obtain ⟨d0, hd0, hmk⟩ := C.u32_of_field_mk n r h2 hnLt hr
      have hlt : d0 < depthBump d dU32 (u32CallCount (.call "u32_of_field" (some []) [.literal n])) :=
        lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
      exact ⟨rfl, .call hlt (.cons .literal .nil) (by rw [hinst]; exact hmk)⟩
    · have hnLt : n < natLimit := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨k, hk, hfeq, hr, rfl⟩ := C.u32_of_field _ _ _ _ hfn.toEvalFn
      have hnk : n = k := C.fc.natCast_inj56 hnLt hk (Value.field.inj hfeq)
      subst hnk
      obtain ⟨d0, hd0, hmk⟩ := C.u32_of_field_mk n r h2 hnLt hr
      have hlt : d0 < depthBump d dU32 (u32CallCount (.call "Prog::u32_of_field" (some []) [.literal n])) :=
        lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
      have hq : qualifyName "Prog::u32_of_field" = qualified "u32_of_field" := rfl
      exact ⟨rfl, .call hlt (.cons .literal .nil) (by rw [hinst, hq]; exact hmk)⟩
    · have hnLt : n < U32.base := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨k, hk, hfeq, hr, rfl⟩ := C.from_field _ _ _ _ hfn.toEvalFn
      have hnk : n = k := C.fc.natCast_inj56
        (lt_trans hnLt (by decide)) (lt_trans hk (by decide)) (Value.field.inj hfeq)
      subst hnk
      obtain ⟨d0, hd0, hmk⟩ := C.from_field_mk n r h2 hr
      have hlt : d0 < depthBump d dU32 (u32CallCount (.call "UInt32::from_field" (some []) [.literal n])) :=
        lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
      have hq : qualifyName "UInt32::from_field" = "UInt32::from_field" := rfl
      exact ⟨rfl, .call hlt (.cons .literal .nil) (by rw [hinst, hq]; exact hmk)⟩
  · cases hatom

omit [Field F] [DecidableEq F] in
private theorem extractU32Const?_inv {env : ConstEnv} {e : Expr} {k : Nat}
    (h : extractU32Const? env e = some k) :
    (∃ n, e = .literal n ∧ k = n % U32.base) ∨
    (∃ nm, e = .var nm ∧ env.lookup nm = some k) ∨
    (∃ nm n, e = .call nm (some []) [.literal n] ∧ isU32OfFieldName nm = true ∧ k = n % U32.base) ∨
    (∃ b0 b1 b2 b3, e = .call "UInt32::from_fields" (some [])
      [.array [.literal b0, .literal b1, .literal b2, .literal b3]] ∧
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ k = U32.pack b0 b1 b2 b3) ∨
    (∃ a b va vb, e = .call "UInt32::sub" (some []) [a, b] ∧
      extractU32Const? env a = some va ∧
      extractU32Const? env b = some vb ∧
      k = (U32.base + va - vb) % U32.base) := by
  unfold extractU32Const? at h
  split at h
  · simp only [Option.some.injEq] at h; exact Or.inl ⟨_, rfl, h.symm⟩
  · exact Or.inr (Or.inl ⟨_, rfl, h⟩)
  · split at h
    · next his => simp only [Option.some.injEq] at h; exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, his, h.symm⟩))
    · cases h
  · split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl,
        hlt.1.1.1, hlt.1.1.2, hlt.1.2, hlt.2, h.symm⟩)))
    · cases h
  · next a b =>
    cases ha : extractU32Const? env a with
    | none => simp [ha] at h
    | some va =>
      cases hb : extractU32Const? env b with
      | none => simp [ha, hb] at h
      | some vb =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, va, vb, rfl, ha, hb, h.symm⟩)))
  · cases h

/-- Backward soundness of `extractU32Const?`: whenever `e` evaluates under `EvalExprN`,
it leaves the heap unchanged and satisfies the `ConstEnvOk` value invariant at `k`. -/
theorem evalExprN_extractU32Const?_sound {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {locals : Environment F Nat}
    {e : Expr} {k : Nat} {h h' : Heap F} {v : SourceValue F}
    (hex : extractU32Const? env e = some k) (hlb : literalsBounded e = true)
    (hce : ConstEnvOk env locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F e) h v h') :
    (isU32Val k v ∨ ∃ n : Nat, v = .field (n : F) ∧ n % U32.base = k) ∧ h' = h := by
  rcases extractU32Const?_inv hex with
    ⟨n, rfl, rfl⟩ |
    ⟨nm, rfl, hlook⟩ |
    ⟨nm, n, rfl, his, rfl⟩ |
    ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3, rfl⟩ |
    ⟨a, b, va, vb, rfl, ha, hb, rfl⟩
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
    exact ⟨Or.inr ⟨n, rfl, rfl⟩, rfl⟩
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨hfound, rfl⟩ := evalExprN_var_inv ev
    obtain ⟨v0, hfound0, hval⟩ := hce nm k hlook
    rw [hfound0, Option.some.injEq, Prod.mk.injEq] at hfound
    obtain ⟨_, rfl⟩ := hfound
    exact ⟨hval, rfl⟩
  · simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map] at ev
    obtain ⟨_, v0, hm, _, evL, hfn⟩ := evalExprN_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
    simp only [isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at his
    rcases his with (rfl | rfl) | rfl
    · have hnLt : n < natLimit := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨k', hk', hfeq, hr, rfl⟩ := C.u32_of_field _ _ _ _ hfn.toEvalFn
      have heq : n = k' := C.fc.natCast_inj56 hnLt hk' (Value.field.inj hfeq)
      subst heq; exact ⟨Or.inl hr, rfl⟩
    · have hnLt : n < natLimit := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨k', hk', hfeq, hr, rfl⟩ := C.u32_of_field _ _ _ _ hfn.toEvalFn
      have heq : n = k' := C.fc.natCast_inj56 hnLt hk' (Value.field.inj hfeq)
      subst heq; exact ⟨Or.inl hr, rfl⟩
    · have hnLt : n < U32.base := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨k', hk', hfeq, hr, rfl⟩ := C.from_field _ _ _ _ hfn.toEvalFn
      have heq : n = k' := C.fc.natCast_inj56
        (lt_trans hnLt (by decide)) (lt_trans hk' (by decide)) (Value.field.inj hfeq)
      subst heq; rw [Nat.mod_eq_of_lt hnLt]; exact ⟨Or.inl hr, rfl⟩
  · simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, show qualifyName "UInt32::from_fields" = "UInt32::from_fields" from rfl] at ev
    obtain ⟨_, varr, hm, _, evArr, hfn⟩ := evalExprN_call1_inv ev
    obtain ⟨w0, w1, w2, w3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evArr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e3
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, he0, he1, he2, he3, hr, rfl⟩ :=
      C.from_fields _ _ _ _ _ _ _ hfn.toEvalFn
    have injB : ∀ {x y : Nat}, x < 256 → y < 256 →
        (Value.field (x : F) : SourceValue F) = .field (y : F) → x = y := fun hx hy he =>
      C.fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Value.field.inj he)
    rw [injB hb0 hc0 he0, injB hb1 hc1 he1, injB hb2 hc2 he2, injB hb3 hc3 he3]
    exact ⟨Or.inl hr, rfl⟩
  · have hlbArgs := literalsBounded_call_args hlb
    simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, show qualifyName "UInt32::sub" = "UInt32::sub" from rfl] at ev
    obtain ⟨_, wa, wb, h1, hm, _, evA, evB, hfn⟩ := evalExprN_call2_inv ev
    obtain ⟨hwa, rfl⟩ := evalExprN_extractU32Const?_sound C ha hlbArgs.1 hce evA
    obtain ⟨hwb, rfl⟩ := evalExprN_extractU32Const?_sound C hb hlbArgs.2.1 hce evB
    rcases hwa with hwaU | ⟨na, rfl, _⟩
    · rcases hwb with hwbU | ⟨nb, rfl, _⟩
      · obtain ⟨hr, rfl⟩ := C.sub va vb wa wb _ v h' hwaU hwbU hfn.toEvalFn
        exact ⟨Or.inl hr, rfl⟩
      · exact False.elim (C.sub_not_field_right wa (nb : F) _ _ _ hfn.toEvalFn)
    · exact False.elim (C.sub_not_field_left (na : F) wb _ _ _ hfn.toEvalFn)
termination_by sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp only [Aiur.Generic.Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

/-- Constructive heap-pure `EvalExprN` builder for any `extractU32Const?`-recognized expression,
at exact call depth `depthBump d dU32 (u32CallCount e)`. -/
theorem evalExprN_extractU32Const?_mk {world : World F} {dU32 : Nat} (d : Nat)
    (C : PeepholeContracts world dU32) {env : ConstEnv} {locals : Environment F Nat}
    {e : Expr} {k : Nat} (h : Heap F)
    (hex : extractU32Const? env e = some k) (hlb : literalsBounded e = true)
    (hsafe : U32ExprSafe world e locals h) (hce : ConstEnvOk env locals) :
    ∃ v, EvalExprN world (depthBump d dU32 (u32CallCount e)) [] locals (qualifyExprF F e) h v h ∧
      (isU32Val k v ∨ ∃ n : Nat, v = .field (n : F) ∧ n % U32.base = k) := by
  rcases extractU32Const?_inv hex with
    ⟨n, rfl, rfl⟩ |
    ⟨nm, rfl, hlook⟩ |
    ⟨nm, n, rfl, his, rfl⟩ |
    ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3, rfl⟩ |
    ⟨a, b, va, vb, rfl, ha, hb, rfl⟩
  · exact ⟨.field (n : F), by simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal,
      Or.inr ⟨n, rfl, rfl⟩⟩
  · obtain ⟨v0, hfound, hval⟩ := hce nm k hlook
    exact ⟨v0, by simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hfound, hval⟩
  · have hw : isU32Val (n % U32.base) (u32ValOfNat F (n % U32.base)) :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨u32ValOfNat F (n % U32.base), ?_, Or.inl hw⟩
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map]
    simp only [isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at his
    rcases his with (rfl | rfl) | rfl
    · have hnLt : n < natLimit := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨d0, hd0, hmk⟩ := C.u32_of_field_mk n _ h hnLt hw
      have hlt : d0 < depthBump d dU32 (u32CallCount (.call "u32_of_field" (some []) [.literal n])) :=
        lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
      have hq : qualifyName "u32_of_field" = qualified "u32_of_field" := rfl
      exact .call hlt (.cons .literal .nil) (by simpa [instanceName, Instance.symbol, hq] using hmk)
    · have hnLt : n < natLimit := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      obtain ⟨d0, hd0, hmk⟩ := C.u32_of_field_mk n _ h hnLt hw
      have hlt : d0 < depthBump d dU32 (u32CallCount (.call "Prog::u32_of_field" (some []) [.literal n])) :=
        lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
      have hq : qualifyName "Prog::u32_of_field" = qualified "u32_of_field" := rfl
      exact .call hlt (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol, hq] using hmk)
    · have hnLt : n < U32.base := by simp [literalsBounded, allLitsLt] at hlb; exact hlb
      have hw' : isU32Val n (u32ValOfNat F (n % U32.base)) := by
        simpa [Nat.mod_eq_of_lt hnLt] using hw
      obtain ⟨d0, hd0, hmk⟩ := C.from_field_mk n _ h hw'
      have hlt : d0 < depthBump d dU32 (u32CallCount (.call "UInt32::from_field" (some []) [.literal n])) :=
        lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
      have hq : qualifyName "UInt32::from_field" = "UInt32::from_field" := rfl
      exact .call hlt (.cons .literal .nil) (by simpa [instanceName, Instance.symbol, hq] using hmk)
  · let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
    have hw : isU32Val (U32.pack b0 b1 b2 b3) w := ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
    refine ⟨w, ?_, Or.inl hw⟩
    obtain ⟨d0, hd0, hmk⟩ := C.from_fields_mk _ w h hw
    have hlt : d0 < depthBump d dU32
        (u32CallCount (.call "UInt32::from_fields" (some [])
          [.array [.literal b0, .literal b1, .literal b2, .literal b3]])) :=
      lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op]))
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, show qualifyName "UInt32::from_fields" = "UInt32::from_fields" from rfl]
    exact .call hlt
      (.cons (.array (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using hmk)
  · have hlbArgs := literalsBounded_call_args hlb
    simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
    have hsafeA : U32ExprSafe world a locals h := hsafe.1.1
    obtain ⟨wa, evA, hwa⟩ := evalExprN_extractU32Const?_mk d C h ha hlbArgs.1 hsafeA hce
    have hsafeB : U32ExprSafe world b locals h := (hsafe.1.2 _ _ _ evA).1
    obtain ⟨wb, evB, hwb⟩ := evalExprN_extractU32Const?_mk d C h hb hlbArgs.2.1 hsafeB hce
    set dTot := depthBump d dU32 (u32CallCount (.call "UInt32::sub" (some []) [a, b]))
    have hleA : depthBump d dU32 (u32CallCount a) ≤ dTot :=
      depthBump_mono_k (by simp [u32CallCount, u32CallCountList]; omega)
    have hleB : depthBump d dU32 (u32CallCount b) ≤ dTot :=
      depthBump_mono_k (by simp [u32CallCount, u32CallCountList]; omega)
    have evArgs : EvalArgsN world dTot [] locals ([a, b].map (qualifyExprF F)) h [wa, wb] h :=
      .cons (evA.mono hleA) (.cons (evB.mono hleB) .nil)
    have hallW := hsafe.2 (by decide) dTot [wa, wb] h evArgs
    have hwaU : isU32Val va wa := by
      rcases hwa with h1 | ⟨_, rfl, _⟩
      · exact h1
      · obtain ⟨_, hbad⟩ := hallW _ List.mem_cons_self
        exact False.elim (isU32Val_ne_field hbad)
    have hwbU : isU32Val vb wb := by
      rcases hwb with h1 | ⟨_, rfl, _⟩
      · exact h1
      · obtain ⟨_, hbad⟩ := hallW _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (isU32Val_ne_field hbad)
    let wr := u32ValOfNat F ((U32.base + va - vb) % U32.base)
    have hwr : isU32Val ((U32.base + va - vb) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    obtain ⟨d0, hd0, hmk⟩ := C.sub_mk va vb wa wb wr h hwaU hwbU hwr
    have hlt : d0 < dTot :=
      lt_of_lt_of_le hd0 (dU32_le_depthBump (by simp [u32CallCount, isPeepholeU32Op, takesU32Args]))
    refine ⟨wr, ?_, Or.inl hwr⟩
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, show qualifyName "UInt32::sub" = "UInt32::sub" from rfl]
    exact .call hlt (.cons (evA.mono hleA) (.cons (evB.mono hleB) .nil))
      (by simpa [instanceName, Instance.symbol] using hmk)
termination_by sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp only [Aiur.Generic.Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

/-! ### Backward Simulation of `tryDropDeadConst` -/

/-- Exact depth-tracked backward simulation for `tryDropDeadConst` (at exact depth `depthBump`). -/
theorem evalExprN_of_tryDropDeadConst_exact {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {nm : String} {val body e' : Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (htr : tryDropDeadConst env nm val body = some e')
    (hsB : isSimpleExpr body = true) (hlV : literalsBounded val = true)
    (hsafeV : U32ExprSafe world val locals h) (hce : ConstEnvOk env locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F e') h r h') :
    EvalExprN world (depthBump d dU32 (u32CallCount val)) [] locals
      (qualifyExprF F (.letValue (.bind nm) val body)) h r h' := by
  unfold tryDropDeadConst at htr
  cases hex : extractU32Const? env val with
  | none => simp [hex] at htr
  | some k =>
    rw [hex] at htr; dsimp only at htr
    split at htr
    · next hnf =>
      simp only [Option.some.injEq] at htr; subst htr
      have hnf' : occursFree nm body = false := by cases h0 : occursFree nm body <;> simp_all
      obtain ⟨vv, evV, _⟩ := evalExprN_extractU32Const?_mk d C h hex hlV hsafeV hce
      have evB : EvalExprN world (depthBump d dU32 (u32CallCount val)) [] ((nm, vv) :: locals)
          (qualifyExprF F body) h r h' := by
        apply (evalExprN_localsAgree hsB _ ev).mono (le_depthBump d dU32 _)
        intro x hx
        have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnf'; cases hnf'
        simp [beq_false_of_ne hne]
      simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map]
      exact .letValue (bindings := [(nm, vv)]) evV
        (by simp [World.matchPattern, matchPatternWith]) evB
    · cases htr

/-- **Depth-tracked backward simulation of `tryDropDeadConst`** with explicit linear bound
`d' ≤ d + fuseOverhead val * dU32`. -/
theorem evalExprN_of_tryDropDeadConst {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {nm : String} {val body e' : Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (htr : tryDropDeadConst env nm val body = some e')
    (hsB : isSimpleExpr body = true) (hlV : literalsBounded val = true)
    (hsafeV : U32ExprSafe world val locals h) (hce : ConstEnvOk env locals)
    (ev : EvalExprN world d [] locals (qualifyExprF F e') h r h') :
    ∃ d', d' ≤ d + fuseOverhead val * dU32 ∧
      EvalExprN world d' [] locals
        (qualifyExprF F (.letValue (.bind nm) val body)) h r h' :=
  ⟨depthBump d dU32 (u32CallCount val), depthBump_le_add_mul d dU32 (u32CallCount val),
    evalExprN_of_tryDropDeadConst_exact C htr hsB hlV hsafeV hce ev⟩

/-! ### Helper Lemmas for `fuseExpr` and `lowerByteShifts` Backward Simulation -/

omit [Field F] [DecidableEq F] in
private theorem depthBump_le_of_zero_imp {d dU32 k1 k2 : Nat} (h : k1 = 0 → k2 = 0) :
    depthBump d dU32 k2 ≤ depthBump d dU32 k1 := by
  cases k1 with
  | zero => rw [h rfl]
  | succ _ =>
    cases k2 with
    | zero => exact le_depthBump _ _ _
    | succ _ => simp [depthBump]

omit [Field F] [DecidableEq F] in
private theorem nat_lor_comm (a b : Nat) : a ||| b = b ||| a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

omit [Field F] [DecidableEq F] in
private theorem rotrFnOf?_inv {k1 k2 : Nat} {nm : String} (h : rotrFnOf? k1 k2 = some nm) :
    (k1 = 16 ∧ k2 = 16 ∧ nm = "UInt32::rotr16") ∨
    (k1 = 8 ∧ k2 = 24 ∧ nm = "UInt32::rotr8") := by
  unfold rotrFnOf? at h
  split at h <;> simp at h
  · exact Or.inl ⟨rfl, rfl, h.symm⟩
  · exact Or.inr ⟨rfl, rfl, h.symm⟩

omit [Field F] [DecidableEq F] in
private theorem xorRotrFnOf?_inv {k1 k2 : Nat} {nm : String} (h : xorRotrFnOf? k1 k2 = some nm) :
    (k1 = 12 ∧ k2 = 20 ∧ nm = "UInt32::xor_rotr12") ∨
    (k1 = 7 ∧ k2 = 25 ∧ nm = "UInt32::xor_rotr7") := by
  unfold xorRotrFnOf? at h
  split at h <;> simp at h
  · exact Or.inl ⟨rfl, rfl, h.symm⟩
  · exact Or.inr ⟨rfl, rfl, h.symm⟩

omit [Field F] [DecidableEq F] in
private theorem isVarPair_inv {a b : String} {o1 o2 : Expr} (h : isVarPair a b o1 o2 = true) :
    (o1 = vE a ∧ o2 = vE b) ∨ (o1 = vE b ∧ o2 = vE a) := by
  simp only [isVarPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

omit [Field F] [DecidableEq F] in
private theorem matchAdd_inv {e a b : Expr} (h : matchAdd e = some (a, b)) :
    e = .call "UInt32::add" (some []) [a, b] := by
  unfold matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

omit [Field F] [DecidableEq F] in
private theorem matchXor_inv {e a b : Expr} (h : matchXor e = some (a, b)) :
    e = .call "UInt32::xor" (some []) [a, b] := by
  unfold matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

omit [Field F] [DecidableEq F] in
private theorem matchOr_inv {e a b : Expr} (h : matchOr e = some (a, b)) :
    e = .call "UInt32::or" (some []) [a, b] := by
  unfold matchOr at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

omit [Field F] [DecidableEq F] in
private theorem matchShiftConst_inv {env : ConstEnv} {e x : Expr} {isRight : Bool} {k : Nat}
    (h : matchShiftConst env e = some (isRight, x, k)) :
    ∃ nm c kv, e = .call nm (some []) [x, c] ∧
      extractU32Const? env c = some kv ∧ kv % 32 = k ∧
      (if isRight then isShrName nm = true else isShlName nm = true) := by
  unfold matchShiftConst at h; split at h
  · next nm a c =>
    split at h
    · next hshr =>
      cases hc : extractU32Const? env c with
      | none => simp [hc] at h
      | some kv =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨nm, c, kv, rfl, hc, rfl, hshr⟩
    · split at h
      · next hshl =>
        cases hc : extractU32Const? env c with
        | none => simp [hc] at h
        | some kv =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨nm, c, kv, rfl, hc, rfl, hshl⟩
      · cases h
  · cases h

omit [Field F] [DecidableEq F] in
private theorem qualifyName_of_isShrName {nm : String} (h : isShrName nm = true) :
    qualifyName nm = qualified "u32_shr" := by
  simp only [isShrName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

omit [Field F] [DecidableEq F] in
private theorem qualifyName_of_isShlName {nm : String} (h : isShlName nm = true) :
    qualifyName nm = qualified "u32_shl" := by
  simp only [isShlName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

omit [Field F] [DecidableEq F] in
private theorem u32CallCount_of_matchShiftConst {env : ConstEnv} {e x : Expr} {isRight : Bool} {k : Nat}
    (h : matchShiftConst env e = some (isRight, x, k)) : 0 < u32CallCount e := by
  obtain ⟨nm, c, _, rfl, _, _, hnm⟩ := matchShiftConst_inv h
  cases isRight with
  | true =>
    simp only [↓reduceIte, isShrName, Bool.or_eq_true, beq_iff_eq] at hnm
    rcases hnm with rfl | rfl <;> simp [u32CallCount, isPeepholeU32Op, takesU32Args]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, isShlName, Bool.or_eq_true, beq_iff_eq] at hnm
    rcases hnm with rfl | rfl <;> simp [u32CallCount, isPeepholeU32Op, takesU32Args]

end PeepholeSound

mutual

private theorem u32CallCount_fuseExpr_eq_zero (env : ConstEnv) :
    ∀ {e : Expr}, u32CallCount e = 0 → u32CallCount (fuseExpr env e) = 0
  | .literal _, _ | .var _, _ | .global .., _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    u32CallCount_fuseList_eq_zero env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    u32CallCount_fuseExpr_eq_zero env (e := x) h
  | .binary _ l r, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    simp [fuseExpr, u32CallCount,
      u32CallCount_fuseExpr_eq_zero env h.1, u32CallCount_fuseExpr_eq_zero env h.2]
  | .call nm ts xs, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    have hnotOp : isPeepholeU32Op nm = false := by
      cases hp : isPeepholeU32Op nm
      · rfl
      · simp [hp] at h
    have hxs0 := u32CallCount_fuseList_eq_zero env h.2
    have htrNone : tryFuseCall env nm ts (fuseList env xs) = none := by
      unfold tryFuseCall; split
      · have hneAdd : (nm == "UInt32::add") = false := by
          cases hc : nm == "UInt32::add"
          · rfl
          · simp only [beq_iff_eq] at hc; subst hc; simp [isPeepholeU32Op, takesU32Args] at hnotOp
        have hneOr : (nm == "UInt32::or") = false := by
          cases hc : nm == "UInt32::or"
          · rfl
          · simp only [beq_iff_eq] at hc; subst hc; simp [isPeepholeU32Op, takesU32Args] at hnotOp
        have hneShr : isShrName nm = false := by
          cases hc : isShrName nm
          · rfl
          · simp only [isShrName, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl <;> simp [isPeepholeU32Op, takesU32Args] at hnotOp
        have hneShl : isShlName nm = false := by
          cases hc : isShlName nm
          · rfl
          · simp only [isShlName, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl <;> simp [isPeepholeU32Op, takesU32Args] at hnotOp
        simp [hneAdd, hneOr, hneShr, hneShl]
      · rfl
    simp [fuseExpr, htrNone, u32CallCount, hnotOp, hxs0]
  | .letValue p v b, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    have hv0 := u32CallCount_fuseExpr_eq_zero env h.1
    cases p with
    | bind nm =>
      simp only [fuseExpr]
      set env' : ConstEnv :=
        match extractU32Const? env (fuseExpr env v) with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      have hb0 := u32CallCount_fuseExpr_eq_zero env' h.2
      have hma : matchAdd (fuseExpr env v) = none := by
        cases hm : matchAdd (fuseExpr env v) with
        | none => rfl
        | some p =>
          have heq := matchAdd_inv hm
          rw [heq] at hv0; simp [u32CallCount, isPeepholeU32Op, takesU32Args] at hv0
      have hmx : matchXor (fuseExpr env v) = none := by
        cases hm : matchXor (fuseExpr env v) with
        | none => rfl
        | some p =>
          have heq := matchXor_inv hm
          rw [heq] at hv0; simp [u32CallCount, isPeepholeU32Op, takesU32Args] at hv0
      have hms : matchShiftConst env (fuseExpr env v) = none := by
        cases hm : matchShiftConst env (fuseExpr env v) with
        | none => rfl
        | some t =>
          have hpos := u32CallCount_of_matchShiftConst hm
          omega
      have htr : tryFuseLet env nm (fuseExpr env v) (fuseExpr env' b) =
          tryDropDeadConst env nm (fuseExpr env v) (fuseExpr env' b) := by
        unfold tryFuseLet
        cases hd : tryDropDeadConst env nm (fuseExpr env v) (fuseExpr env' b) with
        | some _ => rfl
        | none =>
          have h1 : tryFuseLetAdd3 nm (fuseExpr env v) (fuseExpr env' b) = none := by
            unfold tryFuseLetAdd3; rw [hma]
          have h2 : tryFuseLetRotr env nm (fuseExpr env v) (fuseExpr env' b) = none := by
            unfold tryFuseLetRotr; rw [hms]
          have h3 : tryFuseLetXorRotr4 env nm (fuseExpr env v) (fuseExpr env' b) = none := by
            unfold tryFuseLetXorRotr4; rw [hmx]
          have h4 : tryFuseLetXorRotrHalf env nm (fuseExpr env v) (fuseExpr env' b) = none := by
            unfold tryFuseLetXorRotrHalf; rw [hmx]
          simp [h1, h2, h3, h4]
      rw [htr]
      unfold tryDropDeadConst
      cases hex : extractU32Const? env (fuseExpr env v) with
      | none => simp [u32CallCount, hv0, hb0]
      | some _ =>
        dsimp only
        split
        · simp [hb0]
        · simp [u32CallCount, hv0, hb0]
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [fuseExpr, u32CallCount, Nat.add_eq_zero_iff]
      exact ⟨hv0, u32CallCount_fuseExpr_eq_zero _ h.2⟩
  | .matchValue s arms, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    simp [fuseExpr, u32CallCount,
      u32CallCount_fuseExpr_eq_zero env h.1, u32CallCount_fuseArms_eq_zero env h.2]

private theorem u32CallCount_fuseList_eq_zero (env : ConstEnv) :
    ∀ {xs : List Expr}, u32CallCountList xs = 0 → u32CallCountList (fuseList env xs) = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [u32CallCountList, Nat.add_eq_zero_iff] at h
    simp [fuseList, u32CallCountList,
      u32CallCount_fuseExpr_eq_zero env h.1, u32CallCount_fuseList_eq_zero env h.2]

private theorem u32CallCount_fuseArms_eq_zero (env : ConstEnv) :
    ∀ {arms : List (Pat × Expr)}, u32CallCountArms arms = 0 → u32CallCountArms (fuseArms env arms) = 0
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [u32CallCountArms, Nat.add_eq_zero_iff] at h
    simp [fuseArms, u32CallCountArms,
      u32CallCount_fuseExpr_eq_zero (envRemove (patBoundNames p) env) h.1,
      u32CallCount_fuseArms_eq_zero env h.2]

end

section PeepholeSound

variable {F : Type} [Field F] [DecidableEq F]

/-- Constructive shift builder for any `matchShiftConst`-matched expression `sh`:
given an evaluation `evX` of the operand `x`, proves `vx` is a checked `isU32Val nx vx`
and synthesizes an `EvalExprN` derivation of `sh` at depth `depthBump d dU32 (u32CallCount sh)`. -/
private theorem evalExprN_shift_mk {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {locals : Environment F Nat}
    {sh x : Expr} {isRight : Bool} {k : Nat} {h h1 : Heap F} {vx : SourceValue F}
    (hms : matchShiftConst env sh = some (isRight, x, k))
    (hlb : literalsBounded sh = true)
    (hsafe : U32ExprSafe world sh locals h)
    (hce : ConstEnvOk env locals)
    (evX : EvalExprN world d [] locals (qualifyExprF F x) h vx h1) :
    ∃ nx vr, isU32Val nx vx ∧
      EvalExprN world (depthBump d dU32 (u32CallCount sh)) [] locals (qualifyExprF F sh) h vr h1 ∧
      isU32Val (if isRight then nx >>> k else (nx <<< k) % U32.base) vr := by
  obtain ⟨nm, c, kv, rfl, hc, rfl, hnm⟩ := matchShiftConst_inv hms
  have hlbArgs := literalsBounded_call_args hlb
  simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
  have hsafeC : U32ExprSafe world c locals h1 := (hsafe.1.2 d vx h1 evX).1
  obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk d C h1 hc hlbArgs.2.1 hsafeC hce
  set dSh := depthBump d dU32 (u32CallCount (.call nm (some []) [x, c]))
  have hleX : d ≤ dSh := le_depthBump _ _ _
  have hleC : depthBump d dU32 (u32CallCount c) ≤ dSh :=
    depthBump_mono_k (by simp [u32CallCount, u32CallCountList]; omega)
  have evArgs : EvalArgsN world dSh [] locals ([x, c].map (qualifyExprF F)) h [vx, vc] h1 :=
    .cons (evX.mono hleX) (.cons (evC.mono hleC) .nil)
  have htakes : takesU32Args nm = true := by
    cases isRight with
    | true =>
      simp only [↓reduceIte, isShrName, Bool.or_eq_true, beq_iff_eq] at hnm
      rcases hnm with rfl | rfl <;> decide
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, isShlName, Bool.or_eq_true, beq_iff_eq] at hnm
      rcases hnm with rfl | rfl <;> decide
  have hallW := hsafe.2 htakes dSh [vx, vc] h1 evArgs
  obtain ⟨nx, hnx⟩ := hallW vx List.mem_cons_self
  have hvcU : isU32Val kv vc := by
    rcases hvc with h1' | ⟨_, rfl, _⟩
    · exact h1'
    · obtain ⟨_, hbad⟩ := hallW _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact False.elim (isU32Val_ne_field hbad)
  have hpos : 0 < u32CallCount (.call nm (some []) [x, c]) := u32CallCount_of_matchShiftConst hms
  cases isRight with
  | true =>
    simp only [↓reduceIte] at hnm ⊢
    let vr := u32ValOfNat F (nx >>> (kv % 32))
    have hvrLt : nx >>> (kv % 32) < U32.base := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (isU32Val_lt hnx)
    have hvr : isU32Val (nx >>> (kv % 32)) vr := isU32Val_u32ValOfNat hvrLt
    obtain ⟨d0, hd0, hmk⟩ := C.shr_mk nx kv vx vc vr h1 hnx hvcU hvr
    have hlt : d0 < dSh := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
    refine ⟨nx, vr, hnx, ?_, hvr⟩
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, qualifyName_of_isShrName hnm]
    exact .call hlt (.cons (evX.mono hleX) (.cons (evC.mono hleC) .nil))
      (by simpa [instanceName, Instance.symbol] using hmk)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hnm ⊢
    let vr := u32ValOfNat F ((nx <<< (kv % 32)) % U32.base)
    have hvr : isU32Val ((nx <<< (kv % 32)) % U32.base) vr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    obtain ⟨d0, hd0, hmk⟩ := C.shl_mk nx kv vx vc vr h1 hnx hvcU hvr
    have hlt : d0 < dSh := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
    refine ⟨nx, vr, hnx, ?_, hvr⟩
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, qualifyName_of_isShlName hnm]
    exact .call hlt (.cons (evX.mono hleX) (.cons (evC.mono hleC) .nil))
      (by simpa [instanceName, Instance.symbol] using hmk)

/-- Local backward simulation + `U32ExprSafe` preservation for `tryFuseCall`. -/
private theorem tryFuseCall_backward_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    {locals : Environment F Nat} {h : Heap F}
    (htr : tryFuseCall env nm ts xs = some e')
    (hlb : literalsBoundedList xs = true)
    (hsafe : U32ExprSafe world (.call nm ts xs) locals h)
    (hce : ConstEnvOk env locals) :
    (∀ d r h', EvalExprN world d [] locals (qualifyExprF F e') h r h' →
      EvalExprN world (depthBump d dU32 (u32CallCount (.call nm ts xs))) [] locals
        (qualifyExprF F (.call nm ts xs)) h r h') ∧
    U32ExprSafe world e' locals h := by
  unfold tryFuseCall at htr
  split at htr
  · next a b =>
    simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hlb
    split at htr
    · next hnmAdd =>
      have hnmEq : nm = "UInt32::add" := beq_iff_eq.mp hnmAdd; subst hnmEq
      have hpos : 0 < u32CallCount (.call "UInt32::add" (some []) [a, b]) := by
        simp [u32CallCount, isPeepholeU32Op, takesU32Args]
      cases ha : matchAdd a with
      | some pxy =>
        rcases pxy with ⟨x, y⟩; rw [ha] at htr; simp only [Option.some.injEq] at htr; subst htr
        have haEq := matchAdd_inv ha; subst haEq
        have hsafeA : U32ExprSafe world (.call "UInt32::add" (some []) [x, y]) locals h := hsafe.1.1
        have buildAdd : ∀ {d vx vy h1 h2},
            EvalExprN world d [] locals (qualifyExprF F x) h vx h1 →
            EvalExprN world d [] locals (qualifyExprF F y) h1 vy h2 →
            ∃ nx ny vxy, isU32Val nx vx ∧ isU32Val ny vy ∧
              isU32Val ((nx + ny) % U32.base) vxy ∧
              EvalExprN world (max d dU32) [] locals
                (qualifyExprF F (.call "UInt32::add" (some []) [x, y])) h vxy h2 := by
          intro d vx vy h1 h2 evX evY
          have hallXY := hsafeA.2 (by decide) d [vx, vy] h2 (.cons evX (.cons evY .nil))
          obtain ⟨nx, hnx⟩ := hallXY vx List.mem_cons_self
          obtain ⟨ny, hny⟩ := hallXY vy (List.mem_cons_of_mem _ List.mem_cons_self)
          let vxy := u32ValOfNat F ((nx + ny) % U32.base)
          have hvxy : isU32Val ((nx + ny) % U32.base) vxy :=
            isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
          obtain ⟨d0, hd0, hmk⟩ := C.add_mk nx ny vx vy vxy h2 hnx hny hvxy
          have hlt : d0 < max d dU32 := lt_of_lt_of_le hd0 (Nat.le_max_right _ _)
          refine ⟨nx, ny, vxy, hnx, hny, hvxy, ?_⟩
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hlt (.cons (evX.mono (Nat.le_max_left _ _))
            (.cons (evY.mono (Nat.le_max_left _ _)) .nil))
            (by simpa [instanceName, Instance.symbol] using hmk)
        constructor
        · intro d r h' ev
          simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
          obtain ⟨_, vx, vy, vb, h1, h2, hm, _, evX, evY, evB, hcal⟩ := evalExprN_call3_inv ev
          obtain ⟨nx, ny, vxy, hnx, hny, hvxy, evAdd1⟩ := buildAdd evX evY
          set dOut := depthBump d dU32 (u32CallCount (.call "UInt32::add" (some []) [.call "UInt32::add" (some []) [x, y], b]))
          have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
          have hallAB := hsafe.2 (by decide) dOut [vxy, vb] hm
            (.cons (evAdd1.mono hmaxLe) (.cons (evB.mono (le_depthBump _ _ _)) .nil))
          obtain ⟨nb, hnb⟩ := hallAB vb (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨hr, rfl⟩ := C.u32.add3 nx ny nb vx vy vb hm r h' hnx hny hnb hcal.toEvalFn
          have hr' : isU32Val (((nx + ny) % U32.base + nb) % U32.base) r := by
            rwa [add3_left_nat]
          obtain ⟨d0, hd0, hmk2⟩ := C.add_mk _ nb vxy vb r h' hvxy hnb hr'
          have hlt : d0 < dOut := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hlt
            (.cons (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                List.map_cons, Aiur.Generic.Expr.map,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl] using evAdd1.mono hmaxLe)
              (.cons (evB.mono (le_depthBump _ _ _)) .nil))
            (by simpa [instanceName, Instance.symbol] using hmk2)
        · refine ⟨⟨hsafeA.1.1, fun d1 vx h1 evX => ⟨(hsafeA.1.2 d1 vx h1 evX).1,
            fun d2 vy h2 evY => ?_⟩⟩, ?_⟩
          · obtain ⟨_, _, vxy, _, _, _, evAdd1⟩ := buildAdd (evX.mono (Nat.le_max_left d1 d2))
              (evY.mono (Nat.le_max_right d1 d2))
            exact ⟨(hsafe.1.2 _ vxy h2 evAdd1).1, fun _ _ _ _ => trivial⟩
          · intro _ d vs h' evArgs
            cases evArgs with | cons evX t1 =>
            cases t1 with | cons evY t2 =>
            cases t2 with | cons evB t3 =>
            cases t3
            obtain ⟨nx, ny, vxy, hnx, hny, _, evAdd1⟩ := buildAdd evX evY
            have hallAB := hsafe.2 (by decide) (max d dU32) [vxy, _] h'
              (.cons evAdd1 (.cons (evB.mono (Nat.le_max_left _ _)) .nil))
            obtain ⟨nb, hnb⟩ := hallAB _ (List.mem_cons_of_mem _ List.mem_cons_self)
            intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨nx, hnx⟩
            · exact ⟨ny, hny⟩
            · exact ⟨nb, hnb⟩
      | none =>
        rw [ha] at htr; dsimp only at htr
        cases hb : matchAdd b with
        | none => simp [hb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hb] at htr; simp only [Option.some.injEq] at htr; subst htr
          have hbEq := matchAdd_inv hb; subst hbEq
          constructor
          · intro d r h' ev
            simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
              Aiur.Generic.Expr.map, show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
            obtain ⟨_, va, vy, vz, h1, h2, hm, _, evA, evY, evZ, hcal⟩ := evalExprN_call3_inv ev
            have hsafeB : U32ExprSafe world (.call "UInt32::add" (some []) [y, z]) locals h1 :=
              (hsafe.1.2 d va h1 evA).1
            have hallYZ := hsafeB.2 (by decide) d [vy, vz] hm (.cons evY (.cons evZ .nil))
            obtain ⟨ny, hny⟩ := hallYZ vy List.mem_cons_self
            obtain ⟨nz, hnz⟩ := hallYZ vz (List.mem_cons_of_mem _ List.mem_cons_self)
            let vyz := u32ValOfNat F ((ny + nz) % U32.base)
            have hvyz : isU32Val ((ny + nz) % U32.base) vyz :=
              isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
            set dOut := depthBump d dU32 (u32CallCount (.call "UInt32::add" (some []) [a, .call "UInt32::add" (some []) [y, z]]))
            obtain ⟨d1, hd1, hmk1⟩ := C.add_mk ny nz vy vz vyz hm hny hnz hvyz
            have hlt1 : d1 < dOut := lt_of_lt_of_le hd1 (dU32_le_depthBump hpos)
            have evAdd1 : EvalExprN world dOut [] locals
                (qualifyExprF F (.call "UInt32::add" (some []) [y, z])) h1 vyz hm := by
              simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              exact .call hlt1 (.cons (evY.mono (le_depthBump _ _ _))
                (.cons (evZ.mono (le_depthBump _ _ _)) .nil))
                (by simpa [instanceName, Instance.symbol] using hmk1)
            have hallAB := hsafe.2 (by decide) dOut [va, vyz] hm
              (.cons (evA.mono (le_depthBump _ _ _)) (.cons evAdd1 .nil))
            obtain ⟨na, hna⟩ := hallAB va List.mem_cons_self
            obtain ⟨hr, rfl⟩ := C.u32.add3 na ny nz va vy vz hm r h' hna hny hnz hcal.toEvalFn
            have hr' : isU32Val ((na + (ny + nz) % U32.base) % U32.base) r := by
              rwa [add3_right_nat]
            obtain ⟨d2, hd2, hmk2⟩ := C.add_mk na _ va vyz r h' hna hvyz hr'
            have hlt2 : d2 < dOut := lt_of_lt_of_le hd2 (dU32_le_depthBump hpos)
            simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
              Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
            exact .call hlt2
              (.cons (evA.mono (le_depthBump _ _ _))
                (.cons (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                  List.map_cons, Aiur.Generic.Expr.map,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl] using evAdd1) .nil))
              (by simpa [instanceName, Instance.symbol] using hmk2)
          · refine ⟨⟨hsafe.1.1, fun d1 va h1 evA => ?_⟩, ?_⟩
            · have hsafeB := (hsafe.1.2 d1 va h1 evA).1
              exact ⟨hsafeB.1.1, fun d2 vy h2 evY => ⟨(hsafeB.1.2 d2 vy h2 evY).1, fun _ _ _ _ => trivial⟩⟩
            · intro _ d vs h' evArgs
              cases evArgs with | cons evA t1 =>
              cases t1 with | cons evY t2 =>
              cases t2 with | cons evZ t3 =>
              cases t3
              rename_i va h1 vy h2 vz
              have hsafeB := (hsafe.1.2 d va h1 evA).1
              have hallYZ := hsafeB.2 (by decide) d [vy, vz] h' (.cons evY (.cons evZ .nil))
              obtain ⟨ny, hny⟩ := hallYZ vy List.mem_cons_self
              obtain ⟨nz, hnz⟩ := hallYZ vz (List.mem_cons_of_mem _ List.mem_cons_self)
              let vyz := u32ValOfNat F ((ny + nz) % U32.base)
              have hvyz : isU32Val ((ny + nz) % U32.base) vyz :=
                isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              obtain ⟨d1, hd1, hmk1⟩ := C.add_mk ny nz vy vz vyz h' hny hnz hvyz
              have hlt1 : d1 < max d dU32 := lt_of_lt_of_le hd1 (Nat.le_max_right _ _)
              have evAdd1 : EvalExprN world (max d dU32) [] locals
                  (qualifyExprF F (.call "UInt32::add" (some []) [y, z])) h1 vyz h' := by
                simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                  Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                exact .call hlt1 (.cons (evY.mono (Nat.le_max_left _ _))
                  (.cons (evZ.mono (Nat.le_max_left _ _)) .nil))
                  (by simpa [instanceName, Instance.symbol] using hmk1)
              have hallAB := hsafe.2 (by decide) (max d dU32) [_, vyz] h'
                (.cons (evA.mono (Nat.le_max_left _ _)) (.cons evAdd1 .nil))
              obtain ⟨na, hna⟩ := hallAB _ List.mem_cons_self
              intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨na, hna⟩
              · exact ⟨ny, hny⟩
              · exact ⟨nz, hnz⟩
    · split at htr
      · next hnmOr =>
        have hnmEq : nm = "UInt32::or" := beq_iff_eq.mp hnmOr; subst hnmEq
        have hpos : 0 < u32CallCount (.call "UInt32::or" (some []) [a, b]) := by
          simp [u32CallCount, isPeepholeU32Op, takesU32Args]
        cases hr : matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, kShr, kShl⟩; rw [hr] at htr; dsimp only at htr
          have hrInv :
              isHeapPure x = true ∧
              ((matchShiftConst env a = some (true, x, kShr) ∧
                matchShiftConst env b = some (false, x, kShl)) ∨
               (matchShiftConst env a = some (false, x, kShl) ∧
                matchShiftConst env b = some (true, x, kShr))) := by
            unfold matchRotPair at hr
            split at hr
            · next x1 _ x2 _ h1 h2 =>
              split at hr
              · next hcond =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hr
                obtain ⟨rfl, rfl, rfl⟩ := hr
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                exact ⟨hcond.2, Or.inl ⟨h1, hcond.1 ▸ h2⟩⟩
              · cases hr
            · next x1 _ x2 _ h1 h2 =>
              split at hr
              · next hcond =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hr
                obtain ⟨rfl, rfl, rfl⟩ := hr
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                exact ⟨hcond.2, Or.inr ⟨h1, hcond.1 ▸ h2⟩⟩
              · cases hr
            · cases hr
          obtain ⟨hpX, hPair⟩ := hrInv
          have buildOrFromX : ∀ {d vx r},
              EvalExprN world d [] locals (qualifyExprF F x) h vx h →
              (∀ nx, isU32Val nx vx →
                isU32Val ((nx >>> kShr) ||| ((nx <<< kShl) % U32.base)) r) →
              EvalExprN world (depthBump d dU32 (u32CallCount (.call "UInt32::or" (some []) [a, b])))
                [] locals (qualifyExprF F (.call "UInt32::or" (some []) [a, b])) h r h := by
            intro d vx r evX hRes
            set dOut := depthBump d dU32 (u32CallCount (.call "UInt32::or" (some []) [a, b]))
            have hleA : depthBump d dU32 (u32CallCount a) ≤ dOut :=
              depthBump_mono_k (by simp [u32CallCount, u32CallCountList]; omega)
            have hleB : depthBump d dU32 (u32CallCount b) ≤ dOut :=
              depthBump_mono_k (by simp [u32CallCount, u32CallCountList]; omega)
            rcases hPair with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
            · obtain ⟨nx, va, hnx, evA, hva⟩ := evalExprN_shift_mk C haS hlb.1 hsafe.1.1 hce evX
              have hsafeB : U32ExprSafe world b locals h := (hsafe.1.2 _ va h evA).1
              obtain ⟨nx2, vb, hnx2, evB, hvb⟩ := evalExprN_shift_mk C hbS hlb.2 hsafeB hce evX
              have hnxEq : nx = nx2 := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hnx hnx2
              subst hnxEq
              simp only [↓reduceIte, Bool.false_eq_true] at hva hvb
              obtain ⟨d0, hd0, hmk⟩ := C.or_mk _ _ va vb r h hva hvb (hRes nx hnx)
              have hlt : d0 < dOut := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
              simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
              exact .call hlt (.cons (evA.mono hleA) (.cons (evB.mono hleB) .nil))
                (by simpa [instanceName, Instance.symbol] using hmk)
            · obtain ⟨nx, va, hnx, evA, hva⟩ := evalExprN_shift_mk C haS hlb.1 hsafe.1.1 hce evX
              have hsafeB : U32ExprSafe world b locals h := (hsafe.1.2 _ va h evA).1
              obtain ⟨nx2, vb, hnx2, evB, hvb⟩ := evalExprN_shift_mk C hbS hlb.2 hsafeB hce evX
              have hnxEq : nx = nx2 := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hnx hnx2
              subst hnxEq
              simp only [↓reduceIte, Bool.false_eq_true] at hva hvb
              have hresC : isU32Val (((nx <<< kShl) % U32.base) ||| (nx >>> kShr)) r := by
                rw [nat_lor_comm]; exact hRes nx hnx
              obtain ⟨d0, hd0, hmk⟩ := C.or_mk _ _ va vb r h hva hvb hresC
              have hlt : d0 < dOut := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
              simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
              exact .call hlt (.cons (evA.mono hleA) (.cons (evB.mono hleB) .nil))
                (by simpa [instanceName, Instance.symbol] using hmk)
          have hsafeX : U32ExprSafe world x locals h := by
            rcases hPair with ⟨haS, _⟩ | ⟨haS, _⟩ <;>
              · obtain ⟨_, _, _, heq, _, _, _⟩ := matchShiftConst_inv haS
                have hA := hsafe.1.1; rw [heq] at hA; exact hA.1.1
          have hwordX : ∀ d vx h1, EvalExprN world d [] locals (qualifyExprF F x) h vx h1 →
              ∃ nx, isU32Val nx vx := by
            intro d vx h1 evX
            rcases hPair with ⟨haS, _⟩ | ⟨haS, _⟩
            · obtain ⟨nx, _, hnx, _, _⟩ := evalExprN_shift_mk C haS hlb.1 hsafe.1.1 hce evX
              exact ⟨nx, hnx⟩
            · obtain ⟨nx, _, hnx, _, _⟩ := evalExprN_shift_mk C haS hlb.1 hsafe.1.1 hce evX
              exact ⟨nx, hnx⟩
          cases hrot : rotrFnOf? kShr kShl with
          | some rotName =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            constructor
            · intro d r h' ev
              rcases rotrFnOf?_inv hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                  Aiur.Generic.Expr.map, show qualifyName "UInt32::rotr16" = "UInt32::rotr16" from rfl] at ev
                obtain ⟨_, vx, hm, _, evX, hcal⟩ := evalExprN_call1_inv ev
                have hhm := evalExprN_isHeapPure C hpX evX; subst hm
                obtain ⟨nx, hnx⟩ := hwordX d vx h evX
                obtain ⟨hr16, rfl⟩ := C.u32.rotr16 nx vx h r h' hnx hcal.toEvalFn
                exact buildOrFromX evX (fun nx' hnx' => by
                  have := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hnx hnx'
                  subst this; exact hr16)
              · simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                  Aiur.Generic.Expr.map, show qualifyName "UInt32::rotr8" = "UInt32::rotr8" from rfl] at ev
                obtain ⟨_, vx, hm, _, evX, hcal⟩ := evalExprN_call1_inv ev
                have hhm := evalExprN_isHeapPure C hpX evX; subst hm
                obtain ⟨nx, hnx⟩ := hwordX d vx h evX
                obtain ⟨hr8, rfl⟩ := C.u32.rotr8 nx vx h r h' hnx hcal.toEvalFn
                exact buildOrFromX evX (fun nx' hnx' => by
                  have := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hnx hnx'
                  subst this; exact hr8)
            · refine ⟨⟨hsafeX, fun _ _ _ _ => trivial⟩, fun _ d vs h' evArgs => ?_⟩
              cases evArgs with
              | cons evX t1 =>
                cases t1 with
                | nil =>
                  intro v hv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
                  exact hwordX d v h' evX
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, v⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                have hxEq := matchXor_inv hxor; subst hxEq
                simp only [isHeapPure, isHeapPureList, Bool.and_eq_true, Bool.and_true] at hpX
                have hsafeXor : U32ExprSafe world (.call "UInt32::xor" (some []) [u, v]) locals h := hsafeX
                constructor
                · intro d r h' ev
                  rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                      Aiur.Generic.Expr.map, show qualifyName "UInt32::xor_rotr12" = "UInt32::xor_rotr12" from rfl] at ev
                    obtain ⟨_, vu, vv, h1, h2, _, evU, evV, hcal⟩ := evalExprN_call2_inv ev
                    have hh1 := evalExprN_isHeapPure C hpX.2.1 evU; subst h1
                    have hh2 := evalExprN_isHeapPure C hpX.2.2 evV; subst h2
                    have hallUV := hsafeXor.2 (by decide) d [vu, vv] h (.cons evU (.cons evV .nil))
                    obtain ⟨nu, hnu⟩ := hallUV vu List.mem_cons_self
                    obtain ⟨nv, hnv⟩ := hallUV vv (List.mem_cons_of_mem _ List.mem_cons_self)
                    obtain ⟨hres, hh'⟩ := C.u32.xor_rotr12 nu nv vu vv h r h' hnu hnv hcal.toEvalFn; subst h'
                    let vxor := u32ValOfNat F (Nat.xor nu nv)
                    have hvxor : isU32Val (Nat.xor nu nv) vxor :=
                      isU32Val_u32ValOfNat (show Nat.xor nu nv < U32.base from
                        Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hnu) (isU32Val_lt hnv))
                    obtain ⟨d0, hd0, hmkXor⟩ := C.xor_mk nu nv vu vv vxor h hnu hnv hvxor
                    have hltX : d0 < max d dU32 := lt_of_lt_of_le hd0 (Nat.le_max_right _ _)
                    have evXor : EvalExprN world (max d dU32) [] locals
                        (qualifyExprF F (.call "UInt32::xor" (some []) [u, v])) h vxor h := by
                      simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                        Aiur.Generic.Expr.map, show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                      exact .call hltX (.cons (evU.mono (Nat.le_max_left _ _))
                        (.cons (evV.mono (Nat.le_max_left _ _)) .nil))
                        (by simpa [instanceName, Instance.symbol] using hmkXor)
                    have evOr := buildOrFromX evXor (fun nx' hnx' => by
                      have := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx'
                      subst this; exact hres)
                    have hdbEq : depthBump (max d dU32) dU32 (u32CallCount (.call "UInt32::or" (some []) [a, b])) =
                        depthBump d dU32 (u32CallCount (.call "UInt32::or" (some []) [a, b])) := by
                      have hne : (u32CallCount (.call "UInt32::or" (some []) [a, b]) == 0) = false :=
                        beq_false_of_ne (by omega)
                      simp [depthBump, hne]
                    rwa [hdbEq] at evOr
                  · simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                      Aiur.Generic.Expr.map, show qualifyName "UInt32::xor_rotr7" = "UInt32::xor_rotr7" from rfl] at ev
                    obtain ⟨_, vu, vv, h1, h2, _, evU, evV, hcal⟩ := evalExprN_call2_inv ev
                    have hh1 := evalExprN_isHeapPure C hpX.2.1 evU; subst h1
                    have hh2 := evalExprN_isHeapPure C hpX.2.2 evV; subst h2
                    have hallUV := hsafeXor.2 (by decide) d [vu, vv] h (.cons evU (.cons evV .nil))
                    obtain ⟨nu, hnu⟩ := hallUV vu List.mem_cons_self
                    obtain ⟨nv, hnv⟩ := hallUV vv (List.mem_cons_of_mem _ List.mem_cons_self)
                    obtain ⟨hres, hh'⟩ := C.u32.xor_rotr7 nu nv vu vv h r h' hnu hnv hcal.toEvalFn; subst h'
                    let vxor := u32ValOfNat F (Nat.xor nu nv)
                    have hvxor : isU32Val (Nat.xor nu nv) vxor :=
                      isU32Val_u32ValOfNat (show Nat.xor nu nv < U32.base from
                        Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hnu) (isU32Val_lt hnv))
                    obtain ⟨d0, hd0, hmkXor⟩ := C.xor_mk nu nv vu vv vxor h hnu hnv hvxor
                    have hltX : d0 < max d dU32 := lt_of_lt_of_le hd0 (Nat.le_max_right _ _)
                    have evXor : EvalExprN world (max d dU32) [] locals
                        (qualifyExprF F (.call "UInt32::xor" (some []) [u, v])) h vxor h := by
                      simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                        Aiur.Generic.Expr.map, show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                      exact .call hltX (.cons (evU.mono (Nat.le_max_left _ _))
                        (.cons (evV.mono (Nat.le_max_left _ _)) .nil))
                        (by simpa [instanceName, Instance.symbol] using hmkXor)
                    have evOr := buildOrFromX evXor (fun nx' hnx' => by
                      have := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx'
                      subst this; exact hres)
                    have hdbEq : depthBump (max d dU32) dU32 (u32CallCount (.call "UInt32::or" (some []) [a, b])) =
                        depthBump d dU32 (u32CallCount (.call "UInt32::or" (some []) [a, b])) := by
                      have hne : (u32CallCount (.call "UInt32::or" (some []) [a, b]) == 0) = false :=
                        beq_false_of_ne (by omega)
                      simp [depthBump, hne]
                    rwa [hdbEq] at evOr
                · exact ⟨hsafeXor.1, fun _ => hsafeXor.2 (by decide)⟩
      · split at htr
        · next hshift =>
          cases b with
          | var vnm =>
            dsimp only at htr
            cases hlu : env.lookup vnm with
            | none => simp [hlu] at htr
            | some k =>
              rw [hlu] at htr; simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vb, hfoundB, hvbVal⟩ := hce vnm k hlu
              have htakes : takesU32Args nm = true := by
                simp only [Bool.or_eq_true, isShrName, isShlName, beq_iff_eq] at hshift
                rcases hshift with (rfl | rfl) | (rfl | rfl) <;> decide
              have hpos : 0 < u32CallCount (.call nm (some []) [a, .var vnm]) := by
                simp [u32CallCount, isPeepholeU32Op, htakes]
              have hqOf : qualifyName "u32_of_field" = qualified "u32_of_field" := rfl
              constructor
              · intro d r h' ev
                simp only [callE, litE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                  List.map_cons, Aiur.Generic.Expr.map, hqOf] at ev
                obtain ⟨_, va, vc, h1, h2, _, evA, evC, hcal⟩ := evalExprN_call2_inv ev
                obtain ⟨_, vl, h1', _, evL, hcalOf⟩ := evalExprN_call1_inv evC
                obtain ⟨rfl, hh1'⟩ := evalExprN_literal_inv evL; subst h1'
                obtain ⟨k', hk', hfeq, hvc, hh2⟩ := C.u32_of_field _ _ _ _ hcalOf.toEvalFn; subst h2
                have hkEq : k % 32 = k' := C.fc.natCast_inj56 (by unfold natLimit; omega) hk' (Value.field.inj hfeq)
                subst hkEq
                have hvc' : isU32Val (k % 32) vc := by
                  rw [Nat.mod_eq_of_lt (by unfold U32.base; omega)] at hvc; exact hvc
                have evVar : EvalExprN world d [] locals (qualifyExprF F (.var vnm)) h1 vb h1 := by
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hfoundB
                have hall := hsafe.2 htakes d [va, vb] h1 (.cons evA (.cons evVar .nil))
                obtain ⟨na, hna⟩ := hall va List.mem_cons_self
                have hvbU : isU32Val k vb := by
                  rcases hvbVal with h1' | ⟨_, rfl, _⟩
                  · exact h1'
                  · obtain ⟨_, hbad⟩ := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    exact False.elim (isU32Val_ne_field hbad)
                set dOut := depthBump d dU32 (u32CallCount (.call nm (some []) [a, .var vnm]))
                simp only [Bool.or_eq_true] at hshift
                rcases hshift with hshr | hshl
                · rw [qualifyName_of_isShrName hshr] at hcal
                  obtain ⟨hr, hh'⟩ := C.u32.shr na (k % 32) va vc h1 r h' hna hvc' hcal.toEvalFn; subst h'
                  have hr' : isU32Val (na >>> (k % 32)) r := by simpa [Nat.mod_mod] using hr
                  obtain ⟨d0, hd0, hmk⟩ := C.shr_mk na k va vb r h1 hna hvbU hr'
                  have hlt : d0 < dOut := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
                  simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map, qualifyName_of_isShrName hshr]
                  exact .call hlt (.cons (evA.mono (le_depthBump _ _ _)) (.cons (.var hfoundB) .nil))
                    (by simpa [instanceName, Instance.symbol] using hmk)
                · rw [qualifyName_of_isShlName hshl] at hcal
                  obtain ⟨hr, hh'⟩ := C.u32.shl na (k % 32) va vc h1 r h' hna hvc' hcal.toEvalFn; subst h'
                  have hr' : isU32Val ((na <<< (k % 32)) % U32.base) r := by simpa [Nat.mod_mod] using hr
                  obtain ⟨d0, hd0, hmk⟩ := C.shl_mk na k va vb r h1 hna hvbU hr'
                  have hlt : d0 < dOut := lt_of_lt_of_le hd0 (dU32_le_depthBump hpos)
                  simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map, qualifyName_of_isShlName hshl]
                  exact .call hlt (.cons (evA.mono (le_depthBump _ _ _)) (.cons (.var hfoundB) .nil))
                    (by simpa [instanceName, Instance.symbol] using hmk)
              · refine ⟨⟨hsafe.1.1, fun _ _ _ _ => ⟨⟨⟨trivial, fun _ _ _ _ => trivial⟩, fun hbad => by cases hbad⟩,
                  fun _ _ _ _ => trivial⟩⟩, fun _ d vs h' evArgs => ?_⟩
                cases evArgs with | cons evA t1 =>
                cases t1 with | cons evC t2 =>
                cases t2
                rename_i va h1 vc
                have evVar : EvalExprN world d [] locals (qualifyExprF F (.var vnm)) h1 vb h1 := by
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hfoundB
                have hall := hsafe.2 htakes d [va, vb] h1 (.cons evA (.cons evVar .nil))
                obtain ⟨na, hna⟩ := hall va List.mem_cons_self
                simp only [callE, litE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                  List.map_cons, Aiur.Generic.Expr.map, hqOf] at evC
                obtain ⟨_, vl, _, _, evL, hcalOf⟩ := evalExprN_call1_inv evC
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
                obtain ⟨k', _, _, hvc, _⟩ := C.u32_of_field _ _ _ _ hcalOf.toEvalFn
                intro v hv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨na, hna⟩
                · exact ⟨k' % U32.base, hvc⟩
          | _ => cases htr
        · cases htr
  · cases htr

/-- Local backward simulation + `U32ExprSafe` preservation for `tryFuseLet`. -/
private theorem tryFuseLet_backward_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {nm : String} {val body e' : Expr}
    {locals : Environment F Nat} {h : Heap F}
    (htr : tryFuseLet env nm val body = some e')
    (hsV : isSimpleExpr val = true) (hsB : isSimpleExpr body = true)
    (hlV : literalsBounded val = true) (hlB : literalsBounded body = true)
    (hnotNm : nm ∉ env.map Prod.fst)
    (hnotS1 : ∀ s1 v1 s2 v2 b2,
      body = .letValue (.bind s1) v1 (.letValue (.bind s2) v2 b2) → s1 ∉ env.map Prod.fst)
    (hsafe : U32ExprSafe world (.letValue (.bind nm) val body) locals h)
    (hce : ConstEnvOk env locals) :
    (∀ d r h', EvalExprN world d [] locals (qualifyExprF F e') h r h' →
      EvalExprN world (depthBump d dU32 (u32CallCount (.letValue (.bind nm) val body))) [] locals
        (qualifyExprF F (.letValue (.bind nm) val body)) h r h') ∧
    U32ExprSafe world e' locals h := by
  have hmatchBind : ∀ (x : String) (v : SourceValue F) (hh : Heap F),
      world.matchPattern [] hh (qualifyPatF F (.bind x)) v = .ok (some [(x, v)]) := by
    intro x v hh; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
  unfold tryFuseLet at htr
  cases h1 : tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    have htr1 := h1
    unfold tryDropDeadConst at h1
    cases hex : extractU32Const? env val with
    | none => simp [hex] at h1
    | some k =>
      rw [hex] at h1; dsimp only at h1
      split at h1
      · next hnf =>
        simp only [Option.some.injEq] at h1; subst h1
        have hnf' : occursFree nm body = false := by cases h0 : occursFree nm body <;> simp_all
        constructor
        · intro d r h' ev
          exact (evalExprN_of_tryDropDeadConst_exact C htr1 hsB hlV hsafe.1 hce ev).mono
            (depthBump_mono_k (by simp [u32CallCount]))
        · obtain ⟨vv, evV, _⟩ := evalExprN_extractU32Const?_mk 0 C h hex hlV hsafe.1 hce
          have hsafeB := hsafe.2 _ vv h [(nm, vv)] evV (hmatchBind nm vv h)
          apply u32ExprSafe_localsAgree hsB _ hsafeB
          intro x hx
          have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnf'; cases hnf'
          simp [beq_false_of_ne hne]
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold tryFuseLetAdd3 at h2
      cases ha : matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hvEq := matchAdd_inv ha; subst hvEq
        have hpos : 0 < u32CallCount (.letValue (.bind nm) (.call "UInt32::add" (some []) [a, b]) body) := by
          simp [u32CallCount, isPeepholeU32Op, takesU32Args]
        have hsafeV : U32ExprSafe world (.call "UInt32::add" (some []) [a, b]) locals h := hsafe.1
        have mkVal : ∀ {d va vb h1 h2},
            EvalExprN world d [] locals (qualifyExprF F a) h va h1 →
            EvalExprN world d [] locals (qualifyExprF F b) h1 vb h2 →
            ∃ na nb vnm, isU32Val na va ∧ isU32Val nb vb ∧
              isU32Val ((na + nb) % U32.base) vnm ∧
              EvalExprN world (max d dU32) [] locals
                (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 := by
          intro d va vb h1 h2 evA evB
          have hall := hsafeV.2 (by decide) d [va, vb] h2 (.cons evA (.cons evB .nil))
          obtain ⟨na, hna⟩ := hall va List.mem_cons_self
          obtain ⟨nb, hnb⟩ := hall vb (List.mem_cons_of_mem _ List.mem_cons_self)
          let vnm := u32ValOfNat F ((na + nb) % U32.base)
          have hvnm : isU32Val ((na + nb) % U32.base) vnm :=
            isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
          obtain ⟨d0, hd0, hmk⟩ := C.add_mk na nb va vb vnm h2 hna hnb hvnm
          have hlt : d0 < max d dU32 := lt_of_lt_of_le hd0 (Nat.le_max_right _ _)
          refine ⟨na, nb, vnm, hna, hnb, hvnm, ?_⟩
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hlt (.cons (evA.mono (Nat.le_max_left _ _))
            (.cons (evB.mono (Nat.le_max_left _ _)) .nil))
            (by simpa [instanceName, Instance.symbol] using hmk)
        -- Shared helper for left-nested (`add(nm, q)`) and right-nested (`add(p, nm)`):
        have handleLeft : ∀ {q : Expr} {hsQ : isSimpleExpr q = true} {hnfQ : occursFree nm q = false}
            {d r h'}
            (hbodyAdd : ∀ vnm h2,
              EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 →
              U32ExprSafe world (.call "UInt32::add" (some []) [vE nm, q]) ((nm, vnm) :: locals) h2)
            (ev : EvalExprN world d [] locals (qualifyExprF F (callE "UInt32::add3" [a, b, q])) h r h'),
            ∃ vnm h2,
              EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 ∧
              EvalExprN world (max d dU32) [] ((nm, vnm) :: locals)
                (qualifyExprF F (.call "UInt32::add" (some []) [vE nm, q])) h2 r h' := by
          intro q hsQ hnfQ d r h' hbodyAdd ev
          simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
          obtain ⟨_, va, vb, vq, h1, h2, hm, _, evA, evB, evQ, hcal⟩ := evalExprN_call3_inv ev
          obtain ⟨na, nb, vnm, hna, hnb, hvnm, evAdd1⟩ := mkVal evA evB
          have hsafeRhs := hbodyAdd vnm h2 evAdd1
          have evQ' : EvalExprN world d [] ((nm, vnm) :: locals) (qualifyExprF F q) h2 vq hm := by
            apply evalExprN_localsAgree hsQ _ evQ
            intro x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfQ; cases hnfQ
            simp [beq_false_of_ne hne]
          have evNm : EvalExprN world d [] ((nm, vnm) :: locals) (qualifyExprF F (vE nm)) h2 vnm h2 := by
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
          have hall2 := hsafeRhs.2 (by decide) d [vnm, vq] hm (.cons evNm (.cons evQ' .nil))
          obtain ⟨nq, hnq⟩ := hall2 vq (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨hr, rfl⟩ := C.u32.add3 na nb nq va vb vq hm r h' hna hnb hnq hcal.toEvalFn
          have hr' : isU32Val (((na + nb) % U32.base + nq) % U32.base) r := by rwa [add3_left_nat]
          obtain ⟨d0, hd0, hmk2⟩ := C.add_mk _ nq vnm vq r h' hvnm hnq hr'
          have hlt : d0 < max d dU32 := lt_of_lt_of_le hd0 (Nat.le_max_right _ _)
          refine ⟨vnm, h2, evAdd1, ?_⟩
          simp only [vE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hlt (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evNm.mono (Nat.le_max_left _ _))
              (.cons (evQ'.mono (Nat.le_max_left _ _)) .nil))
            (by simpa [instanceName, Instance.symbol] using hmk2)
        have handleRight : ∀ {p : Expr} {hsP : isSimpleExpr p = true} {hlP : literalsBounded p = true}
            {hnfP : occursFree nm p = false} {hatP : isPureU32Atom p = true} {d r h'}
            (hbodyAdd : ∀ vnm h2,
              EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 →
              U32ExprSafe world (.call "UInt32::add" (some []) [p, vE nm]) ((nm, vnm) :: locals) h2)
            (ev : EvalExprN world d [] locals (qualifyExprF F (callE "UInt32::add3" [p, a, b])) h r h'),
            ∃ vnm h2,
              EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 ∧
              EvalExprN world (max d dU32) [] ((nm, vnm) :: locals)
                (qualifyExprF F (.call "UInt32::add" (some []) [p, vE nm])) h2 r h' := by
          intro p hsP hlP hnfP hatP d r h' hbodyAdd ev
          simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
          obtain ⟨_, vp, va, vb, h0, h1, hm, _, evP, evA, evB, hcal⟩ := evalExprN_call3_inv ev
          obtain ⟨rfl, evP2⟩ := evalExprN_isPureU32Atom_heapIndep C (h2 := hm) hatP hlP evP
          obtain ⟨na, nb, vnm, hna, hnb, hvnm, evAdd1⟩ := mkVal evA evB
          have hsafeRhs := hbodyAdd vnm hm evAdd1
          have hleP : depthBump d dU32 (u32CallCount p) ≤ max d dU32 := by
            unfold depthBump; split <;> omega
          have evP' : EvalExprN world (max d dU32) [] ((nm, vnm) :: locals) (qualifyExprF F p) hm vp hm := by
            apply (evalExprN_localsAgree hsP _ evP2).mono hleP
            intro x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfP; cases hnfP
            simp [beq_false_of_ne hne]
          have evNm : EvalExprN world (max d dU32) [] ((nm, vnm) :: locals) (qualifyExprF F (vE nm)) hm vnm hm := by
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
          have hall2 := hsafeRhs.2 (by decide) (max d dU32) [vp, vnm] hm (.cons evP' (.cons evNm .nil))
          obtain ⟨np, hnp⟩ := hall2 vp List.mem_cons_self
          obtain ⟨hr, rfl⟩ := C.u32.add3 np na nb vp va vb hm r h' hnp hna hnb hcal.toEvalFn
          have hr' : isU32Val ((np + (na + nb) % U32.base) % U32.base) r := by rwa [add3_right_nat]
          obtain ⟨d0, hd0, hmk2⟩ := C.add_mk np _ vp vnm r h' hnp hvnm hr'
          have hlt : d0 < max d dU32 := lt_of_lt_of_le hd0 (Nat.le_max_right _ _)
          refine ⟨vnm, h', evAdd1, ?_⟩
          simp only [vE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hlt (.cons evP'
              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evNm) .nil))
            (by simpa [instanceName, Instance.symbol] using hmk2)
        have hsafeLeft : ∀ {q : Expr} (hsQ : isSimpleExpr q = true) (hnfQ : occursFree nm q = false)
            (hbodyAdd : ∀ d vnm h2,
              EvalExprN world d [] locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 →
              U32ExprSafe world (.call "UInt32::add" (some []) [vE nm, q]) ((nm, vnm) :: locals) h2),
            U32ExprSafe world (callE "UInt32::add3" [a, b, q]) locals h := by
          intro q hsQ hnfQ hbodyAdd
          refine ⟨⟨hsafeV.1.1, fun d1 va h1 evA => ⟨(hsafeV.1.2 d1 va h1 evA).1, fun d2 vb h2 evB => ?_⟩⟩, ?_⟩
          · obtain ⟨_, _, vnm, _, _, _, evAdd1⟩ := mkVal (evA.mono (Nat.le_max_left d1 d2)) (evB.mono (Nat.le_max_right d1 d2))
            have hqSafe := ((hbodyAdd _ vnm h2 evAdd1).1.2 0 vnm h2
              (by simp [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp))).1
            refine ⟨u32ExprSafe_localsAgree hsQ (fun x hx => ?_) hqSafe, fun _ _ _ _ => trivial⟩
            have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfQ; cases hnfQ
            simp [beq_false_of_ne hne]
          · intro _ d vs h' evArgs
            cases evArgs with | cons evA t1 =>
            cases t1 with | cons evB t2 =>
            cases t2 with | cons evQ t3 =>
            cases t3
            rename_i va h1 vb h2 vq
            obtain ⟨na, nb, vnm, hna, hnb, _, evAdd1⟩ := mkVal evA evB
            have hsr := hbodyAdd _ vnm h2 evAdd1
            have evQ' : EvalExprN world d [] ((nm, vnm) :: locals) (qualifyExprF F q) h2 vq h' := by
              apply evalExprN_localsAgree hsQ _ evQ
              intro x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfQ; cases hnfQ
              simp [beq_false_of_ne hne]
            have evNm : EvalExprN world d [] ((nm, vnm) :: locals) (qualifyExprF F (vE nm)) h2 vnm h2 := by
              simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
            have hall2 := hsr.2 (by decide) d [vnm, vq] h' (.cons evNm (.cons evQ' .nil))
            obtain ⟨nq, hnq⟩ := hall2 vq (List.mem_cons_of_mem _ List.mem_cons_self)
            intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨na, hna⟩
            · exact ⟨nb, hnb⟩
            · exact ⟨nq, hnq⟩
        have hsafeRight : ∀ {p : Expr} (hsP : isSimpleExpr p = true) (hlP : literalsBounded p = true)
            (hnfP : occursFree nm p = false) (hatP : isPureU32Atom p = true)
            (hbodyAdd : ∀ d vnm h2,
              EvalExprN world d [] locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h vnm h2 →
              U32ExprSafe world (.call "UInt32::add" (some []) [p, vE nm]) ((nm, vnm) :: locals) h2),
            U32ExprSafe world (callE "UInt32::add3" [p, a, b]) locals h := by
          intro p hsP hlP hnfP hatP hbodyAdd
          have hpSafe : U32ExprSafe world p locals h := by
            unfold isPureU32Atom at hatP; split at hatP
            · trivial
            · trivial
            · next nm0 n0 =>
              have hnt : takesU32Args nm0 = false := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hatP
                rcases hatP with (rfl | rfl) | rfl <;> decide
              exact ⟨⟨trivial, fun _ _ _ _ => trivial⟩, fun h => by rw [hnt] at h; cases h⟩
            · cases hatP
          refine ⟨⟨hpSafe, fun d1 vp h0 evP => ?_⟩, ?_⟩
          · obtain ⟨rfl, _⟩ := evalExprN_isPureU32Atom_heapIndep C (h2 := h) hatP hlP evP
            exact ⟨hsafeV.1.1, fun d2 va h1 evA => ⟨(hsafeV.1.2 d2 va h1 evA).1, fun _ _ _ _ => trivial⟩⟩
          · intro _ d vs h' evArgs
            cases evArgs with | cons evP t1 =>
            cases t1 with | cons evA t2 =>
            cases t2 with | cons evB t3 =>
            cases t3
            rename_i vp h0 va h1 vb
            obtain ⟨rfl, evP2⟩ := evalExprN_isPureU32Atom_heapIndep C (h2 := h') hatP hlP evP
            obtain ⟨na, nb, vnm, hna, hnb, _, evAdd1⟩ := mkVal evA evB
            have hsr := hbodyAdd _ vnm h' evAdd1
            have hleP : depthBump d dU32 (u32CallCount p) ≤ max d dU32 := by
              unfold depthBump; split <;> omega
            have evP' : EvalExprN world (max d dU32) [] ((nm, vnm) :: locals) (qualifyExprF F p) h' vp h' := by
              apply (evalExprN_localsAgree hsP _ evP2).mono hleP
              intro x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfP; cases hnfP
              simp [beq_false_of_ne hne]
            have evNm : EvalExprN world (max d dU32) [] ((nm, vnm) :: locals) (qualifyExprF F (vE nm)) h' vnm h' := by
              simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
            have hall2 := hsr.2 (by decide) (max d dU32) [vp, vnm] h' (.cons evP' (.cons evNm .nil))
            obtain ⟨np, hnp⟩ := hall2 vp List.mem_cons_self
            intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨np, hnp⟩
            · exact ⟨na, hna⟩
            · exact ⟨nb, hnb⟩
        split at h2
        · next y rhs rest =>
          simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hsB hlB
          cases hr : matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrEq := matchAdd_inv hr; subst hrEq
            obtain ⟨hsP, hsQ⟩ := isSimpleExpr_matchAdd hr hsB.1.2
            obtain ⟨hlP, _hlQ⟩ := literalsBounded_matchAdd hr hlB.1
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨⟨rfl, hnfQ⟩, hrestOk⟩ := hcond
              have hRestAgree : ∀ (vy vnm : SourceValue F) x, occursFree x rest = true →
                  ((y, vy) :: (nm, vnm) :: locals).find? (·.1 == x) = ((y, vy) :: locals).find? (·.1 == x) := by
                intro vy vnm x hx
                by_cases hxy : y = x
                · subst hxy; simp
                · rcases hrestOk with rfl | hnfR
                  · simp [beq_false_of_ne hxy]
                  · have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfR; cases hnfR
                    simp [beq_false_of_ne hxy, beq_false_of_ne hne]
              constructor
              · intro d r h' ev
                simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map] at ev ⊢
                obtain ⟨vy, hm, evAdd3, evRest⟩ := evalExprN_let_bind_inv ev
                obtain ⟨vnm, h2, evAdd1, evAdd2⟩ := handleLeft (hsQ := hsQ) (hnfQ := hnfQ)
                  (fun vnm h2 ev1 => (hsafe.2 _ vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)).1) evAdd3
                set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm)
                  (.call "UInt32::add" (some []) [a, b])
                  (.letValue (.bind y) (.call "UInt32::add" (some []) [vE nm, q]) rest)))
                have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                have evRest' : EvalExprN world dOut [] ((y, vy) :: (nm, vnm) :: locals)
                    (qualifyExprF F rest) hm r h' :=
                  (evalExprN_localsAgree hsB.2 (fun x hx => (hRestAgree vy vnm x hx).symm) evRest).mono (le_depthBump _ _ _)
                exact .letValue (bindings := [(nm, vnm)])
                  (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map] using evAdd1.mono hmaxLe)
                  (by simp [World.matchPattern, matchPatternWith])
                  (.letValue (bindings := [(y, vy)])
                    (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                      Aiur.Generic.Expr.map, List.singleton_append] using evAdd2.mono hmaxLe)
                    (by simp [World.matchPattern, matchPatternWith]) evRest')
              · refine ⟨hsafeLeft hsQ hnfQ (fun d vnm h2 ev1 =>
                  (hsafe.2 d vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)).1), ?_⟩
                intro d1 vy hm bs evAdd3 hmBind
                simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
                subst hmBind
                obtain ⟨vnm, h2, evAdd1, evAdd2⟩ := handleLeft (hsQ := hsQ) (hnfQ := hnfQ)
                  (fun vnm h2 ev1 => (hsafe.2 _ vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)).1) evAdd3
                have hsafeRest := (hsafe.2 _ vnm h2 [(nm, vnm)] evAdd1 (hmatchBind nm vnm h2)).2
                  _ vy hm [(y, vy)] evAdd2 (hmatchBind y vy hm)
                exact u32ExprSafe_localsAgree hsB.2 (hRestAgree vy vnm) hsafeRest
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨⟨rfl, hnfP⟩, hatP⟩, hrestOk⟩ := hcond
                have hRestAgree : ∀ (vy vnm : SourceValue F) x, occursFree x rest = true →
                    ((y, vy) :: (nm, vnm) :: locals).find? (·.1 == x) = ((y, vy) :: locals).find? (·.1 == x) := by
                  intro vy vnm x hx
                  by_cases hxy : y = x
                  · subst hxy; simp
                  · rcases hrestOk with rfl | hnfR
                    · simp [beq_false_of_ne hxy]
                    · have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfR; cases hnfR
                      simp [beq_false_of_ne hxy, beq_false_of_ne hne]
                constructor
                · intro d r h' ev
                  simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                    Aiur.Generic.Pattern.map] at ev ⊢
                  obtain ⟨vy, hm, evAdd3, evRest⟩ := evalExprN_let_bind_inv ev
                  obtain ⟨vnm, h2, evAdd1, evAdd2⟩ := handleRight (hsP := hsP) (hlP := hlP)
                    (hnfP := hnfP) (hatP := hatP)
                    (fun vnm h2 ev1 => (hsafe.2 _ vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)).1) evAdd3
                  set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm)
                    (.call "UInt32::add" (some []) [a, b])
                    (.letValue (.bind y) (.call "UInt32::add" (some []) [p, vE nm]) rest)))
                  have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                  have evRest' : EvalExprN world dOut [] ((y, vy) :: (nm, vnm) :: locals)
                      (qualifyExprF F rest) hm r h' :=
                    (evalExprN_localsAgree hsB.2 (fun x hx => (hRestAgree vy vnm x hx).symm) evRest).mono (le_depthBump _ _ _)
                  exact .letValue (bindings := [(nm, vnm)])
                    (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                      Aiur.Generic.Expr.map] using evAdd1.mono hmaxLe)
                    (by simp [World.matchPattern, matchPatternWith])
                    (.letValue (bindings := [(y, vy)])
                      (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                        Aiur.Generic.Expr.map, List.singleton_append] using evAdd2.mono hmaxLe)
                      (by simp [World.matchPattern, matchPatternWith]) evRest')
                · refine ⟨hsafeRight hsP hlP hnfP hatP (fun d vnm h2 ev1 =>
                    (hsafe.2 d vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)).1), ?_⟩
                  intro d1 vy hm bs evAdd3 hmBind
                  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
                  subst hmBind
                  obtain ⟨vnm, h2, evAdd1, evAdd2⟩ := handleRight (hsP := hsP) (hlP := hlP)
                    (hnfP := hnfP) (hatP := hatP)
                    (fun vnm h2 ev1 => (hsafe.2 _ vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)).1) evAdd3
                  have hsafeRest := (hsafe.2 _ vnm h2 [(nm, vnm)] evAdd1 (hmatchBind nm vnm h2)).2
                    _ vy hm [(y, vy)] evAdd2 (hmatchBind y vy hm)
                  exact u32ExprSafe_localsAgree hsB.2 (hRestAgree vy vnm) hsafeRest
              · cases h2
        · cases hr : matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrEq := matchAdd_inv hr; subst hrEq
            obtain ⟨hsP, hsQ⟩ := isSimpleExpr_matchAdd hr hsB
            obtain ⟨hlP, _hlQ⟩ := literalsBounded_matchAdd hr hlB
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, hnfQ⟩ := hcond
              constructor
              · intro d r h' ev
                obtain ⟨vnm, h2, evAdd1, evAdd2⟩ := handleLeft (hsQ := hsQ) (hnfQ := hnfQ)
                  (fun vnm h2 ev1 => hsafe.2 _ vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)) ev
                set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm)
                  (.call "UInt32::add" (some []) [a, b]) (.call "UInt32::add" (some []) [vE nm, q])))
                have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map]
                exact .letValue (bindings := [(nm, vnm)])
                  (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map] using evAdd1.mono hmaxLe)
                  (by simp [World.matchPattern, matchPatternWith])
                  (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map, List.singleton_append] using evAdd2.mono hmaxLe)
              · exact hsafeLeft hsQ hnfQ (fun d vnm h2 ev1 =>
                  hsafe.2 d vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2))
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨rfl, hnfP⟩, hatP⟩ := hcond
                constructor
                · intro d r h' ev
                  obtain ⟨vnm, h2, evAdd1, evAdd2⟩ := handleRight (hsP := hsP) (hlP := hlP)
                    (hnfP := hnfP) (hatP := hatP)
                    (fun vnm h2 ev1 => hsafe.2 _ vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2)) ev
                  set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm)
                    (.call "UInt32::add" (some []) [a, b]) (.call "UInt32::add" (some []) [p, vE nm])))
                  have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                    Aiur.Generic.Pattern.map]
                  exact .letValue (bindings := [(nm, vnm)])
                    (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                      Aiur.Generic.Expr.map] using evAdd1.mono hmaxLe)
                    (by simp [World.matchPattern, matchPatternWith])
                    (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                      Aiur.Generic.Expr.map, List.singleton_append] using evAdd2.mono hmaxLe)
                · exact hsafeRight hsP hlP hnfP hatP (fun d vnm h2 ev1 =>
                    hsafe.2 d vnm h2 [(nm, vnm)] ev1 (hmatchBind nm vnm h2))
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold tryFuseLetRotr at h3
        cases hs1 : matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          have hsx1 := isSimpleExpr_matchShiftConst hs1 hsV
          have hpos : 0 < u32CallCount (.letValue (.bind nm) val body) := by
            have := u32CallCount_of_matchShiftConst hs1; simp [u32CallCount]; omega
          have hsafeX1 : U32ExprSafe world x1 locals h := by
            obtain ⟨_, _, _, heq, _, _, _⟩ := matchShiftConst_inv hs1
            have hV := hsafe.1; rw [heq] at hV; exact hV.1.1
          have hwordX1 : ∀ d vx h1, EvalExprN world d [] locals (qualifyExprF F x1) h vx h1 →
              ∃ nx, isU32Val nx vx := by
            intro d vx h1 evX
            obtain ⟨nx, _, hnx, _, _⟩ := evalExprN_shift_mk C hs1 hlV hsafe.1 hce evX
            exact ⟨nx, hnx⟩
          split at h3
          · cases h3
          · next hpX1 =>
            have hpX1' : isHeapPure x1 = true := by cases h0 : isHeapPure x1 <;> simp_all
            split at h3
            · next s2 val2 body2 =>
              simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hsB hlB
              split at h3
              · cases h3
              · next hs2Ne =>
                have hs2Ne' : s2 ≠ nm := fun heq => hs2Ne (by simp [heq])
                cases hs2 : matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · next hchk =>
                    have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                    have hxEq : x1 = x2 := by
                      by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    have hnfX2 : occursFree nm x2 = false := by
                      cases h0 : occursFree nm x2 <;> simp_all
                    subst hxEq
                    cases hrot : rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have buildRotOr : ∀ {d o1 o2 vy h'},
                          isVarPair nm s2 o1 o2 = true →
                          EvalExprN world d [] locals (qualifyExprF F (callE rnm [x1])) h vy h' →
                          h' = h ∧ ∃ v1 v2,
                            EvalExprN world (max d dU32) [] locals (qualifyExprF F val) h v1 h ∧
                            EvalExprN world (max d dU32) [] ((nm, v1) :: locals) (qualifyExprF F val2) h v2 h ∧
                            EvalExprN world (max d dU32) [] ((s2, v2) :: (nm, v1) :: locals)
                              (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) h vy h := by
                        intro d o1 o2 vy h' hvp evRot
                        have hqRot : qualifyName rnm = rnm := by
                          rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                        simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                          List.map_cons, Aiur.Generic.Expr.map, hqRot] at evRot
                        obtain ⟨_, vx, hm, _, evX, hcal⟩ := evalExprN_call1_inv evRot
                        have hhm := evalExprN_isHeapPure C hpX1' evX; subst hm
                        obtain ⟨nx, v1, hnx, ev1, hv1⟩ := evalExprN_shift_mk C hs1 hlV hsafe.1 hce evX
                        have hvyRot : isU32Val ((nx >>> (if d1 = true then k1 else k2)) |||
                            ((nx <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ h' = h := by
                          rcases rotrFnOf?_inv hrot with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                          · obtain ⟨hru, rfl⟩ := C.u32.rotr16 nx vx h vy h' hnx hcal.toEvalFn
                            exact ⟨by rwa [hk1, hk2], rfl⟩
                          · obtain ⟨hru, rfl⟩ := C.u32.rotr8 nx vx h vy h' hnx hcal.toEvalFn
                            exact ⟨by rwa [hk1, hk2], rfl⟩
                        obtain ⟨hvyU, hh'⟩ := hvyRot; subst h'
                        have hsafeV2 : U32ExprSafe world val2 ((nm, v1) :: locals) h :=
                          (hsafe.2 _ v1 h [(nm, v1)] ev1 (hmatchBind nm v1 h)).1
                        have evX' : EvalExprN world d [] ((nm, v1) :: locals) (qualifyExprF F x1) h vx h := by
                          apply evalExprN_localsAgree hsx1 _ evX
                          intro x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfX2; cases hnfX2
                          simp [beq_false_of_ne hne]
                        have hce1 := constEnvOk_cons_not_mem (v := v1) hce hnotNm
                        obtain ⟨nx2, v2, hnx2, ev2, hv2⟩ := evalExprN_shift_mk C hs2 hlB.1 hsafeV2 hce1 evX'
                        have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hnx hnx2
                        subst hnxEq
                        have hle1 : depthBump d dU32 (u32CallCount val) ≤ max d dU32 := by
                          unfold depthBump; split <;> omega
                        have hle2 : depthBump d dU32 (u32CallCount val2) ≤ max d dU32 := by
                          unfold depthBump; split <;> omega
                        refine ⟨rfl, v1, v2, ev1.mono hle1, ev2.mono hle2, ?_⟩
                        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                          List.map_cons, Aiur.Generic.Expr.map,
                          show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                        have hvar1 : EvalExprN world (max d dU32) [] ((s2, v2) :: (nm, v1) :: locals)
                            (qualifyExprF F (vE nm)) h v1 h := by
                          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                          exact .var (by simp [beq_false_of_ne hs2Ne'])
                        have hvar2 : EvalExprN world (max d dU32) [] ((s2, v2) :: (nm, v1) :: locals)
                            (qualifyExprF F (vE s2)) h v2 h := by
                          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                          exact .var (by simp)
                        cases d1 <;> cases d2
                        · exact absurd rfl hdNe
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyU
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · obtain ⟨d0, hd0, hmk⟩ := C.or_mk _ _ v1 v2 vy h hv1 hv2 (by rwa [nat_lor_comm])
                            exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1)
                                (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk)
                          · obtain ⟨d0, hd0, hmk⟩ := C.or_mk _ _ v2 v1 vy h hv2 hv1 hvyU
                            exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2)
                                (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk)
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyU
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · obtain ⟨d0, hd0, hmk⟩ := C.or_mk _ _ v1 v2 vy h hv1 hv2 hvyU
                            exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1)
                                (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk)
                          · obtain ⟨d0, hd0, hmk⟩ := C.or_mk _ _ v2 v1 vy h hv2 hv1 (by rwa [nat_lor_comm])
                            exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2)
                                (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk)
                        · exact absurd rfl hdNe
                      have hsafeRot : U32ExprSafe world (callE rnm [x1]) locals h := by
                        refine ⟨⟨hsafeX1, fun _ _ _ _ => trivial⟩, fun _ d vs h' evArgs => ?_⟩
                        cases evArgs with
                        | cons evX t1 =>
                          cases t1 with
                          | nil =>
                            intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
                            exact hwordX1 d v h' evX
                      split at h3
                      · next y rhs rest =>
                        simp only [isSimpleExpr, Bool.and_eq_true] at hsB
                        cases hor : matchOr rhs with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have horEq := matchOr_inv hor; subst horEq
                          split at h3
                          · next hcond =>
                            simp only [Option.some.injEq] at h3; subst h3
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                            obtain ⟨⟨hvp, hnmOk⟩, hs2Ok⟩ := hcond
                            have hRestAgree : ∀ (vy v2 v1 : SourceValue F) x, occursFree x rest = true →
                                ((y, vy) :: (s2, v2) :: (nm, v1) :: locals).find? (·.1 == x) =
                                ((y, vy) :: locals).find? (·.1 == x) := by
                              intro vy v2 v1 x hx
                              by_cases hxy : y = x
                              · subst hxy; simp
                              · have hneS2 : s2 ≠ x := by
                                  rcases hs2Ok with rfl | hnf
                                  · exact hxy
                                  · intro heq; subst heq; rw [hx] at hnf; cases hnf
                                have hneNm : nm ≠ x := by
                                  rcases hnmOk with rfl | hnf
                                  · exact hxy
                                  · intro heq; subst heq; rw [hx] at hnf; cases hnf
                                simp [beq_false_of_ne hxy, beq_false_of_ne hneS2, beq_false_of_ne hneNm]
                            constructor
                            · intro d r h' ev
                              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                                Aiur.Generic.Pattern.map] at ev ⊢
                              obtain ⟨vy, hm, evRot, evRest⟩ := evalExprN_let_bind_inv ev
                              obtain ⟨rfl, v1, v2, ev1, ev2, evOr⟩ := buildRotOr hvp evRot
                              set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm) val
                                (.letValue (.bind s2) val2 (.letValue (.bind y) (.call "UInt32::or" (some []) [o1, o2]) rest))))
                              have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                              have evRest' : EvalExprN world dOut [] ((y, vy) :: (s2, v2) :: (nm, v1) :: locals)
                                  (qualifyExprF F rest) hm r h' :=
                                (evalExprN_localsAgree hsB.2.2 (fun x hx => (hRestAgree vy v2 v1 x hx).symm) evRest).mono (le_depthBump _ _ _)
                              exact .letValue (bindings := [(nm, v1)]) (ev1.mono hmaxLe)
                                (by simp [World.matchPattern, matchPatternWith])
                                (.letValue (bindings := [(s2, v2)]) (ev2.mono hmaxLe)
                                  (by simp [World.matchPattern, matchPatternWith])
                                  (.letValue (bindings := [(y, vy)])
                                    (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                                      Aiur.Generic.Expr.map, List.singleton_append] using evOr.mono hmaxLe)
                                    (by simp [World.matchPattern, matchPatternWith])
                                    (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.singleton_append] using evRest')))
                            · refine ⟨hsafeRot, ?_⟩
                              intro d1 vy hm bs evRot hmBind
                              simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                                matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
                              subst hmBind
                              obtain ⟨hhm, v1, v2, ev1, ev2, evOr⟩ := buildRotOr hvp evRot; subst hm
                              have hsafeR := ((hsafe.2 _ v1 h [(nm, v1)] ev1 (hmatchBind nm v1 h)).2
                                _ v2 h [(s2, v2)] ev2 (hmatchBind s2 v2 h)).2
                                _ vy h [(y, vy)] evOr (hmatchBind y vy h)
                              exact u32ExprSafe_localsAgree hsB.2.2 (hRestAgree vy v2 v1) hsafeR
                          · cases h3
                      · cases hor : matchOr body2 with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have horEq := matchOr_inv hor; subst horEq
                          split at h3
                          · next hvp =>
                            simp only [Option.some.injEq] at h3; subst h3
                            constructor
                            · intro d r h' ev
                              obtain ⟨rfl, v1, v2, ev1, ev2, evOr⟩ := buildRotOr hvp ev
                              set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm) val
                                (.letValue (.bind s2) val2 (.call "UInt32::or" (some []) [o1, o2]))))
                              have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                              simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                                Aiur.Generic.Pattern.map]
                              exact .letValue (bindings := [(nm, v1)]) (ev1.mono hmaxLe)
                                (by simp [World.matchPattern, matchPatternWith])
                                (.letValue (bindings := [(s2, v2)]) (ev2.mono hmaxLe)
                                  (by simp [World.matchPattern, matchPatternWith])
                                  (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                                    Aiur.Generic.Expr.map, List.singleton_append] using evOr.mono hmaxLe))
                            · exact hsafeRot
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold tryFuseLetXorRotr4 at h4
          split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hvEq := matchXor_inv hx; subst hvEq
            have hnotS1' : s1 ∉ env.map Prod.fst := hnotS1 s1 val1 s2 val2 body2 rfl
            simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hsB hlB
            have hpos : 0 < u32CallCount (.letValue (.bind nm) (.call "UInt32::xor" (some []) [a, b])
                (.letValue (.bind s1) val1 (.letValue (.bind s2) val2 body2))) := by
              simp [u32CallCount, isPeepholeU32Op, takesU32Args]
            split at h4
            · cases h4
            · next hneVars =>
              have hs1NeNm : s1 ≠ nm := fun heq => hneVars (by simp [heq])
              have hs2NeNm : s2 ≠ nm := fun heq => hneVars (by simp [heq])
              have hs1NeS2 : s1 ≠ s2 := fun heq => hneVars (by simp [heq])
              split at h4
              · next d1 x1 k1 d2 x2 k2 hs1 hs2 =>
                split at h4
                · cases h4
                · next hchk =>
                  have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                  have hx1 : x1 = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                  have hx2 : x2 = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                  subst hx1; subst hx2
                  dsimp only at h4
                  cases hxr : xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    have hsafeXor : U32ExprSafe world (.call "UInt32::xor" (some []) [a, b]) locals h := hsafe.1
                    have buildXorOr : ∀ {d o1 o2 vy h'},
                        isVarPair s1 s2 o1 o2 = true →
                        EvalExprN world d [] locals (qualifyExprF F (callE xfn [a, b])) h vy h' →
                        ∃ vxor v1 v2,
                          EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h' ∧
                          EvalExprN world (max d dU32) [] ((nm, vxor) :: locals) (qualifyExprF F val1) h' v1 h' ∧
                          EvalExprN world (max d dU32) [] ((s1, v1) :: (nm, vxor) :: locals) (qualifyExprF F val2) h' v2 h' ∧
                          EvalExprN world (max d dU32) [] ((s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                            (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) h' vy h' := by
                      intro d o1 o2 vy h' hvp evXR
                      have hqXfn : qualifyName xfn = xfn := by
                        rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                        List.map_cons, Aiur.Generic.Expr.map, hqXfn] at evXR
                      obtain ⟨_, va, vb, h1, h2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evXR
                      have hallAB := hsafeXor.2 (by decide) d [va, vb] h2 (.cons evA (.cons evB .nil))
                      obtain ⟨na, hna⟩ := hallAB va List.mem_cons_self
                      obtain ⟨nb, hnb⟩ := hallAB vb (List.mem_cons_of_mem _ List.mem_cons_self)
                      have hvyXR : isU32Val ((Nat.xor na nb >>> (if d1 = true then k1 else k2)) |||
                          ((Nat.xor na nb <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ h' = h2 := by
                        rcases xorRotrFnOf?_inv hxr with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                        · obtain ⟨hru, rfl⟩ := C.u32.xor_rotr12 na nb va vb h2 vy h' hna hnb hcal.toEvalFn
                          exact ⟨by rwa [hk1, hk2], rfl⟩
                        · obtain ⟨hru, rfl⟩ := C.u32.xor_rotr7 na nb va vb h2 vy h' hna hnb hcal.toEvalFn
                          exact ⟨by rwa [hk1, hk2], rfl⟩
                      obtain ⟨hvyU, hh'⟩ := hvyXR; subst h'
                      let vxor := u32ValOfNat F (Nat.xor na nb)
                      have hvxor : isU32Val (Nat.xor na nb) vxor :=
                        isU32Val_u32ValOfNat (show Nat.xor na nb < U32.base from
                          Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
                      obtain ⟨d0, hd0, hmkXor⟩ := C.xor_mk na nb va vb vxor h2 hna hnb hvxor
                      have evXor : EvalExprN world (max d dU32) [] locals
                          (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h2 := by
                        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                          Aiur.Generic.Expr.map, show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                        exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
                          (.cons (evA.mono (Nat.le_max_left _ _)) (.cons (evB.mono (Nat.le_max_left _ _)) .nil))
                          (by simpa [instanceName, Instance.symbol] using hmkXor)
                      have hsafeB1 := hsafe.2 _ vxor h2 [(nm, vxor)] evXor (hmatchBind nm vxor h2)
                      have evNm1 : EvalExprN world d [] ((nm, vxor) :: locals) (qualifyExprF F (vE nm)) h2 vxor h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
                      have hce1 := constEnvOk_cons_not_mem (v := vxor) hce hnotNm
                      obtain ⟨nx1, v1, hnx1, ev1, hv1⟩ := evalExprN_shift_mk C hs1 hlB.1 hsafeB1.1 hce1 evNm1
                      have hnx1Eq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx1
                      subst hnx1Eq
                      have hsafeB2 := hsafeB1.2 _ v1 h2 [(s1, v1)] ev1 (hmatchBind s1 v1 h2)
                      have evNm2 : EvalExprN world d [] ((s1, v1) :: (nm, vxor) :: locals) (qualifyExprF F (vE nm)) h2 vxor h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        exact .var (by simp [beq_false_of_ne hs1NeNm])
                      have hce2 := constEnvOk_cons_not_mem (v := v1) hce1 hnotS1'
                      obtain ⟨nx2, v2, hnx2, ev2, hv2⟩ := evalExprN_shift_mk C hs2 hlB.2.1 hsafeB2.1 hce2 evNm2
                      have hnx2Eq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx2
                      subst hnx2Eq
                      have hle1 : depthBump d dU32 (u32CallCount val1) ≤ max d dU32 := by
                        unfold depthBump; split <;> omega
                      have hle2 : depthBump d dU32 (u32CallCount val2) ≤ max d dU32 := by
                        unfold depthBump; split <;> omega
                      refine ⟨vxor, v1, v2, evXor, ev1.mono hle1, ev2.mono hle2, ?_⟩
                      simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                        Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                      have hvar1 : EvalExprN world (max d dU32) [] ((s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                          (qualifyExprF F (vE s1)) h2 v1 h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        exact .var (by simp [beq_false_of_ne hs1NeS2.symm])
                      have hvar2 : EvalExprN world (max d dU32) [] ((s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                          (qualifyExprF F (vE s2)) h2 v2 h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        exact .var (by simp)
                      cases d1 <;> cases d2
                      · exact absurd rfl hdNe
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyU
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · obtain ⟨d1', hd1', hmk⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 (by rwa [nat_lor_comm])
                          exact .call (lt_of_lt_of_le hd1' (Nat.le_max_right _ _))
                            (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1)
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk)
                        · obtain ⟨d1', hd1', hmk⟩ := C.or_mk _ _ v2 v1 vy h2 hv2 hv1 hvyU
                          exact .call (lt_of_lt_of_le hd1' (Nat.le_max_right _ _))
                            (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2)
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk)
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyU
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · obtain ⟨d1', hd1', hmk⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 hvyU
                          exact .call (lt_of_lt_of_le hd1' (Nat.le_max_right _ _))
                            (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1)
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk)
                        · obtain ⟨d1', hd1', hmk⟩ := C.or_mk _ _ v2 v1 vy h2 hv2 hv1 (by rwa [nat_lor_comm])
                          exact .call (lt_of_lt_of_le hd1' (Nat.le_max_right _ _))
                            (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar2)
                              (.cons (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk)
                      · exact absurd rfl hdNe
                    have hsafeXR : U32ExprSafe world (callE xfn [a, b]) locals h :=
                      ⟨hsafeXor.1, fun _ => hsafeXor.2 (by decide)⟩
                    split at h4
                    · next y rhs rest =>
                      simp only [isSimpleExpr, Bool.and_eq_true] at hsB
                      cases hor : matchOr rhs with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have horEq := matchOr_inv hor; subst horEq
                        split at h4
                        · next hcond =>
                          simp only [Option.some.injEq] at h4; subst h4
                          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                          obtain ⟨⟨⟨hvp, hnmOk⟩, hs1Ok⟩, hs2Ok⟩ := hcond
                          have hRestAgree : ∀ (vy v2 v1 vxor : SourceValue F) x, occursFree x rest = true →
                              ((y, vy) :: (s2, v2) :: (s1, v1) :: (nm, vxor) :: locals).find? (·.1 == x) =
                              ((y, vy) :: locals).find? (·.1 == x) := by
                            intro vy v2 v1 vxor x hx
                            by_cases hxy : y = x
                            · subst hxy; simp
                            · have hneS2 : s2 ≠ x := by
                                rcases hs2Ok with rfl | hnf; exact hxy
                                intro heq; subst heq; rw [hx] at hnf; cases hnf
                              have hneS1 : s1 ≠ x := by
                                rcases hs1Ok with rfl | hnf; exact hxy
                                intro heq; subst heq; rw [hx] at hnf; cases hnf
                              have hneNm : nm ≠ x := by
                                rcases hnmOk with rfl | hnf; exact hxy
                                intro heq; subst heq; rw [hx] at hnf; cases hnf
                              simp [beq_false_of_ne hxy, beq_false_of_ne hneS2,
                                beq_false_of_ne hneS1, beq_false_of_ne hneNm]
                          constructor
                          · intro d r h' ev
                            simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                              Aiur.Generic.Pattern.map] at ev ⊢
                            obtain ⟨vy, hm, evXR, evRest⟩ := evalExprN_let_bind_inv ev
                            obtain ⟨vxor, v1, v2, evXor, ev1, ev2, evOr⟩ := buildXorOr hvp evXR
                            set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm) (.call "UInt32::xor" (some []) [a, b])
                              (.letValue (.bind s1) val1 (.letValue (.bind s2) val2
                                (.letValue (.bind y) (.call "UInt32::or" (some []) [o1, o2]) rest)))))
                            have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                            have evRest' : EvalExprN world dOut [] ((y, vy) :: (s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                                (qualifyExprF F rest) hm r h' :=
                              (evalExprN_localsAgree hsB.2.2.2 (fun x hx => (hRestAgree vy v2 v1 vxor x hx).symm) evRest).mono (le_depthBump _ _ _)
                            exact .letValue (bindings := [(nm, vxor)])
                              (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                                Aiur.Generic.Expr.map] using evXor.mono hmaxLe)
                              (by simp [World.matchPattern, matchPatternWith])
                              (.letValue (bindings := [(s1, v1)]) (ev1.mono hmaxLe)
                                (by simp [World.matchPattern, matchPatternWith])
                                (.letValue (bindings := [(s2, v2)]) (ev2.mono hmaxLe)
                                  (by simp [World.matchPattern, matchPatternWith])
                                  (.letValue (bindings := [(y, vy)])
                                    (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                                      Aiur.Generic.Expr.map, List.singleton_append] using evOr.mono hmaxLe)
                                    (by simp [World.matchPattern, matchPatternWith])
                                    (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.singleton_append] using evRest'))))
                          · refine ⟨hsafeXR, ?_⟩
                            intro d1 vy hm bs evXR hmBind
                            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
                            subst hmBind
                            obtain ⟨vxor, v1, v2, evXor, ev1, ev2, evOr⟩ := buildXorOr hvp evXR
                            have hsafeR := (((hsafe.2 _ vxor hm [(nm, vxor)] evXor (hmatchBind nm vxor hm)).2
                              _ v1 hm [(s1, v1)] ev1 (hmatchBind s1 v1 hm)).2
                              _ v2 hm [(s2, v2)] ev2 (hmatchBind s2 v2 hm)).2
                              _ vy hm [(y, vy)] evOr (hmatchBind y vy hm)
                            exact u32ExprSafe_localsAgree hsB.2.2.2 (hRestAgree vy v2 v1 vxor) hsafeR
                        · cases h4
                    · cases hor : matchOr body2 with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have horEq := matchOr_inv hor; subst horEq
                        split at h4
                        · next hvp =>
                          simp only [Option.some.injEq] at h4; subst h4
                          constructor
                          · intro d r h' ev
                            obtain ⟨vxor, v1, v2, evXor, ev1, ev2, evOr⟩ := buildXorOr hvp ev
                            set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm) (.call "UInt32::xor" (some []) [a, b])
                              (.letValue (.bind s1) val1 (.letValue (.bind s2) val2
                                (.call "UInt32::or" (some []) [o1, o2])))))
                            have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                            simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                              Aiur.Generic.Pattern.map]
                            exact .letValue (bindings := [(nm, vxor)])
                              (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                                Aiur.Generic.Expr.map] using evXor.mono hmaxLe)
                              (by simp [World.matchPattern, matchPatternWith])
                              (.letValue (bindings := [(s1, v1)]) (ev1.mono hmaxLe)
                                (by simp [World.matchPattern, matchPatternWith])
                                (.letValue (bindings := [(s2, v2)]) (ev2.mono hmaxLe)
                                  (by simp [World.matchPattern, matchPatternWith])
                                  (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                                    Aiur.Generic.Expr.map, List.singleton_append] using evOr.mono hmaxLe)))
                          · exact hsafeXR
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold tryFuseLetXorRotrHalf at htr
          cases hx : matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            have hvEq := matchXor_inv hx; subst hvEq
            have hpos : 0 < u32CallCount (.letValue (.bind nm) (.call "UInt32::xor" (some []) [a, b]) body) := by
              simp [u32CallCount, isPeepholeU32Op, takesU32Args]
            have hsafeXor : U32ExprSafe world (.call "UInt32::xor" (some []) [a, b]) locals h := hsafe.1
            have buildHalf : ∀ {e1 e2 kShr kShl xfn : _} {d vy h'},
                matchRotPair env e1 e2 = some (vE nm, kShr, kShl) →
                xorRotrFnOf? kShr kShl = some xfn →
                literalsBounded e1 = true → literalsBounded e2 = true →
                (∀ vxor h2,
                  EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h2 →
                  U32ExprSafe world (.call "UInt32::or" (some []) [e1, e2]) ((nm, vxor) :: locals) h2) →
                EvalExprN world d [] locals (qualifyExprF F (callE xfn [a, b])) h vy h' →
                ∃ vxor,
                  EvalExprN world (max d dU32) [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h' ∧
                  EvalExprN world (max d dU32) [] ((nm, vxor) :: locals)
                    (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h' vy h' := by
              intro e1 e2 kShr kShl xfn d vy h' hrp hxr hl1 hl2 hsafeOr evXR
              have hqXfn : qualifyName xfn = xfn := by
                rcases xorRotrFnOf?_inv hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
              simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                List.map_cons, Aiur.Generic.Expr.map, hqXfn] at evXR
              obtain ⟨_, va, vb, h1, h2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evXR
              have hallAB := hsafeXor.2 (by decide) d [va, vb] h2 (.cons evA (.cons evB .nil))
              obtain ⟨na, hna⟩ := hallAB va List.mem_cons_self
              obtain ⟨nb, hnb⟩ := hallAB vb (List.mem_cons_of_mem _ List.mem_cons_self)
              have hvyXR : isU32Val ((Nat.xor na nb >>> kShr) ||| ((Nat.xor na nb <<< kShl) % U32.base)) vy ∧ h' = h2 := by
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact C.u32.xor_rotr12 na nb va vb h2 vy h' hna hnb hcal.toEvalFn
                · exact C.u32.xor_rotr7 na nb va vb h2 vy h' hna hnb hcal.toEvalFn
              obtain ⟨hvyU, hh'⟩ := hvyXR; subst h'
              let vxor := u32ValOfNat F (Nat.xor na nb)
              have hvxor : isU32Val (Nat.xor na nb) vxor :=
                isU32Val_u32ValOfNat (show Nat.xor na nb < U32.base from
                  Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
              obtain ⟨d0, hd0, hmkXor⟩ := C.xor_mk na nb va vb vxor h2 hna hnb hvxor
              have evXor : EvalExprN world (max d dU32) [] locals
                  (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h2 := by
                simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                  Aiur.Generic.Expr.map, show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
                  (.cons (evA.mono (Nat.le_max_left _ _)) (.cons (evB.mono (Nat.le_max_left _ _)) .nil))
                  (by simpa [instanceName, Instance.symbol] using hmkXor)
              have hso := hsafeOr vxor h2 evXor
              have hce1 := constEnvOk_cons_not_mem (v := vxor) hce hnotNm
              have evNm : EvalExprN world d [] ((nm, vxor) :: locals) (qualifyExprF F (vE nm)) h2 vxor h2 := by
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
              have hPair :
                  (matchShiftConst env e1 = some (true, vE nm, kShr) ∧
                   matchShiftConst env e2 = some (false, vE nm, kShl)) ∨
                  (matchShiftConst env e1 = some (false, vE nm, kShl) ∧
                   matchShiftConst env e2 = some (true, vE nm, kShr)) := by
                unfold matchRotPair at hrp
                split at hrp
                · next x1 _ x2 _ h1 h2 =>
                  split at hrp
                  · next hcond =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hrp
                    obtain ⟨rfl, rfl, rfl⟩ := hrp
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    exact Or.inl ⟨h1, hcond.1 ▸ h2⟩
                  · cases hrp
                · next x1 _ x2 _ h1 h2 =>
                  split at hrp
                  · next hcond =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hrp
                    obtain ⟨rfl, rfl, rfl⟩ := hrp
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    exact Or.inr ⟨h1, hcond.1 ▸ h2⟩
                  · cases hrp
                · cases hrp
              have hle1 : depthBump d dU32 (u32CallCount e1) ≤ max d dU32 := by
                unfold depthBump; split <;> omega
              have hle2 : depthBump d dU32 (u32CallCount e2) ≤ max d dU32 := by
                unfold depthBump; split <;> omega
              refine ⟨vxor, evXor, ?_⟩
              simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
              rcases hPair with ⟨h1s, h2s⟩ | ⟨h1s, h2s⟩
              · obtain ⟨nx1, v1, hnx1, ev1, hv1⟩ := evalExprN_shift_mk C h1s hl1 hso.1.1 hce1 evNm
                have hnx1Eq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx1
                subst hnx1Eq
                have hso2 := (hso.1.2 _ v1 h2 ev1).1
                obtain ⟨nx2, v2, hnx2, ev2, hv2⟩ := evalExprN_shift_mk C h2s hl2 hso2 hce1 evNm
                have hnx2Eq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx2
                subst hnx2Eq
                simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2
                obtain ⟨d1', hd1', hmk⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 hvyU
                exact .call (lt_of_lt_of_le hd1' (Nat.le_max_right _ _))
                  (.cons (ev1.mono hle1) (.cons (ev2.mono hle2) .nil))
                  (by simpa [instanceName, Instance.symbol] using hmk)
              · obtain ⟨nx1, v1, hnx1, ev1, hv1⟩ := evalExprN_shift_mk C h1s hl1 hso.1.1 hce1 evNm
                have hnx1Eq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx1
                subst hnx1Eq
                have hso2 := (hso.1.2 _ v1 h2 ev1).1
                obtain ⟨nx2, v2, hnx2, ev2, hv2⟩ := evalExprN_shift_mk C h2s hl2 hso2 hce1 evNm
                have hnx2Eq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvxor hnx2
                subst hnx2Eq
                simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2
                obtain ⟨d1', hd1', hmk⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 (by rwa [nat_lor_comm])
                exact .call (lt_of_lt_of_le hd1' (Nat.le_max_right _ _))
                  (.cons (ev1.mono hle1) (.cons (ev2.mono hle2) .nil))
                  (by simpa [instanceName, Instance.symbol] using hmk)
            split at htr
            · next y rhs rest =>
              simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hsB hlB
              cases hor : matchOr rhs with
              | none => simp [hor] at htr
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have horEq := matchOr_inv hor; subst horEq
                have hlbE := literalsBounded_call_args hlB.1
                simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hlbE
                cases hrp : matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hchk =>
                    have hxv : x = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    subst hxv
                    have hrestOk : nm = y ∨ occursFree nm rest = false := by
                      by_cases hy : nm = y
                      · exact Or.inl hy
                      · right
                        cases hnf : occursFree nm rest
                        · rfl
                        · exfalso; apply hchk; simp [beq_false_of_ne hy, hnf]
                    cases hxr : xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      have hRestAgree : ∀ (vy vxor : SourceValue F) z, occursFree z rest = true →
                          ((y, vy) :: (nm, vxor) :: locals).find? (·.1 == z) =
                          ((y, vy) :: locals).find? (·.1 == z) := by
                        intro vy vxor z hz
                        by_cases hzy : y = z
                        · subst hzy; simp
                        · rcases hrestOk with rfl | hnfR
                          · simp [beq_false_of_ne hzy]
                          · have hne : nm ≠ z := fun heq => by subst heq; rw [hz] at hnfR; cases hnfR
                            simp [beq_false_of_ne hzy, beq_false_of_ne hne]
                      constructor
                      · intro d r h' ev
                        simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                          Aiur.Generic.Pattern.map] at ev ⊢
                        obtain ⟨vy, hm, evXR, evRest⟩ := evalExprN_let_bind_inv ev
                        obtain ⟨vxor, evXor, evOr⟩ := buildHalf hrp hxr hlbE.1 hlbE.2
                          (fun vxor h2 ev1 => (hsafe.2 _ vxor h2 [(nm, vxor)] ev1 (hmatchBind nm vxor h2)).1) evXR
                        set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm) (.call "UInt32::xor" (some []) [a, b])
                          (.letValue (.bind y) (.call "UInt32::or" (some []) [e1, e2]) rest)))
                        have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                        have evRest' : EvalExprN world dOut [] ((y, vy) :: (nm, vxor) :: locals)
                            (qualifyExprF F rest) hm r h' :=
                          (evalExprN_localsAgree hsB.2 (fun z hz => (hRestAgree vy vxor z hz).symm) evRest).mono (le_depthBump _ _ _)
                        exact .letValue (bindings := [(nm, vxor)])
                          (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                            Aiur.Generic.Expr.map] using evXor.mono hmaxLe)
                          (by simp [World.matchPattern, matchPatternWith])
                          (.letValue (bindings := [(y, vy)])
                            (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                              Aiur.Generic.Expr.map, List.singleton_append] using evOr.mono hmaxLe)
                            (by simp [World.matchPattern, matchPatternWith])
                            (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.singleton_append] using evRest'))
                      · refine ⟨⟨hsafeXor.1, fun _ => hsafeXor.2 (by decide)⟩, ?_⟩
                        intro d1 vy hm bs evXR hmBind
                        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
                        subst hmBind
                        obtain ⟨vxor, evXor, evOr⟩ := buildHalf hrp hxr hlbE.1 hlbE.2
                          (fun vxor h2 ev1 => (hsafe.2 _ vxor h2 [(nm, vxor)] ev1 (hmatchBind nm vxor h2)).1) evXR
                        have hsafeR := (hsafe.2 _ vxor hm [(nm, vxor)] evXor (hmatchBind nm vxor hm)).2
                          _ vy hm [(y, vy)] evOr (hmatchBind y vy hm)
                        exact u32ExprSafe_localsAgree hsB.2 (hRestAgree vy vxor) hsafeR
            · cases hor : matchOr body with
              | none => simp [hor] at htr
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have horEq := matchOr_inv hor; subst horEq
                have hlbE := literalsBounded_call_args hlB
                simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hlbE
                cases hrp : matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hchk =>
                    have hxv : x = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    subst hxv
                    cases hxr : xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      constructor
                      · intro d r h' ev
                        obtain ⟨vxor, evXor, evOr⟩ := buildHalf hrp hxr hlbE.1 hlbE.2
                          (fun vxor h2 ev1 => hsafe.2 _ vxor h2 [(nm, vxor)] ev1 (hmatchBind nm vxor h2)) ev
                        set dOut := depthBump d dU32 (u32CallCount (.letValue (.bind nm) (.call "UInt32::xor" (some []) [a, b])
                          (.call "UInt32::or" (some []) [e1, e2])))
                        have hmaxLe : max d dU32 ≤ dOut := Nat.max_le.mpr ⟨le_depthBump _ _ _, dU32_le_depthBump hpos⟩
                        simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                          Aiur.Generic.Pattern.map]
                        exact .letValue (bindings := [(nm, vxor)])
                          (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                            Aiur.Generic.Expr.map] using evXor.mono hmaxLe)
                          (by simp [World.matchPattern, matchPatternWith])
                          (by simpa only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                            Aiur.Generic.Expr.map, List.singleton_append] using evOr.mono hmaxLe)
                      · exact ⟨hsafeXor.1, fun _ => hsafeXor.2 (by decide)⟩

/-! ### Phase 1 Whole-Expression Backward Simulation (`fuseExpr`) -/

mutual

/-- Simultaneous depth-tracked backward simulation and `U32ExprSafe` preservation for `fuseExpr`. -/
private theorem fuseExpr_sound_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) :
    ∀ {env : ConstEnv} {bound : List String} {e : Expr} {locals : Environment F Nat} {h : Heap F},
      isSimpleExpr e = true →
      literalsBounded e = true →
      noLetShadow bound e = true →
      (∀ x, x ∈ env.map Prod.fst → x ∈ bound) →
      ConstEnvOk env locals →
      U32ExprSafe world e locals h →
      (∀ d r h', EvalExprN world d [] locals (qualifyExprF F (fuseExpr env e)) h r h' →
        EvalExprN world (depthBump d dU32 (u32CallCount e)) [] locals (qualifyExprF F e) h r h') ∧
      U32ExprSafe world (fuseExpr env e) locals h
  | _, _, .control .., _, _, hs, _, _, _, _, _ | _, _, .global .., _, _, hs, _, _, _, _, _ => by
    simp [isSimpleExpr] at hs
  | _, _, .literal _, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ ev => ev, trivial⟩
  | _, _, .var _, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ ev => ev, trivial⟩
  | env, bound, .tuple xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (ihE d _ h' items)
  | env, bound, .array xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (ihE d _ h' items)
  | env, bound, .construct n ts c xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (ihE d _ h' items)
  | env, bound, .constructAs ps t c xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (ihE d _ h' items)
  | env, bound, .record hd xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (ihE d _ h' items)
  | env, bound, .update ps xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (ihE d _ h' items) ha
  | env, bound, .builtin op xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseList_sound_and_safe C hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (ihE d _ h' items) ha
  | env, bound, .repeat x n, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (ihE d _ h' item)
  | env, bound, .index x i, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (ihE d _ h' item) hp
  | env, bound, .slice x s t, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs' => exact .slice (ihE d _ h' item) hs'
  | env, bound, .member x f, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (ihE d _ h' item) hp
  | env, bound, .project x i, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (ihE d _ h' item) hp
  | env, bound, .store x, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (ihE d _ _ item)
  | env, bound, .load x, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl' => exact .load (ihE d _ h' item) hl'
  | env, bound, .hint t x ch, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (ihE d _ h' item) ht
  | env, bound, .neg x, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExpr_sound_and_safe C (e := x) hs hl hn hsub hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (ihE d _ h' item) hop
  | env, bound, .binary op l r, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    simp only [isSimpleExpr, literalsBounded, noLetShadow, Bool.and_eq_true] at hs hl hn
    obtain ⟨ihLE, ihLS⟩ := fuseExpr_sound_and_safe C hs.1 hl.1 hn.1 hsub hce hsafe.1
    refine ⟨fun d res h' ev => ?_, ⟨ihLS, fun d1 vl h1 evL' => ?_⟩⟩
    · simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | binary el er hop =>
        have evL := ihLE d _ _ el
        obtain ⟨ihRE, _⟩ := fuseExpr_sound_and_safe C hs.2 hl.2 hn.2 hsub hce (hsafe.2 _ _ _ evL)
        have evR := ihRE d _ h' er
        exact .binary (evL.mono (depthBump_mono_k (by simp [u32CallCount])))
          (evR.mono (depthBump_mono_k (by simp [u32CallCount]))) hop
    · have evL := ihLE d1 vl h1 evL'
      exact (fuseExpr_sound_and_safe C hs.2 hl.2 hn.2 hsub hce (hsafe.2 _ vl h1 evL)).2
  | env, bound, .call nm ts xs, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    obtain ⟨ihXsE, ihXsS⟩ := fuseList_sound_and_safe C hs (literalsBounded_call_args hl) hn hsub hce hsafe.1
    have hsafeCall' : U32ExprSafe world (.call nm ts (fuseList env xs)) locals h :=
      ⟨ihXsS, fun ht d vs h' evArgs => hsafe.2 ht _ vs h' (ihXsE d vs h' evArgs)⟩
    have hpres := fuseList_preserves env bound hs (literalsBounded_call_args hl) hn
    simp only [fuseExpr]
    cases htr : tryFuseCall env nm ts (fuseList env xs) with
    | none =>
      simp only [Option.getD_none]
      refine ⟨fun d r h' ev => ?_, hsafeCall'⟩
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with
      | call hlt items hcal =>
        have items' := (ihXsE d _ _ items).mono (depthBump_mono_k (k2 := u32CallCount (.call nm ts xs)) (by unfold u32CallCount; omega))
        exact .call (lt_of_lt_of_le hlt (le_depthBump _ _ _)) items' hcal
    | some e' =>
      simp only [Option.getD_some]
      obtain ⟨hTrE, hTrS⟩ := tryFuseCall_backward_and_safe C htr hpres.2.1 hsafeCall' hce
      refine ⟨fun d r h' ev => ?_, hTrS⟩
      have ev1 := hTrE d r h' ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1 ⊢
      rw [map_qualifyExprF] at ev1 ⊢
      cases ev1 with
      | call hlt items hcal =>
        have items' := ihXsE _ _ _ items
        have hzero : u32CallCount (.call nm ts xs) = 0 →
            u32CallCount (.call nm ts (fuseList env xs)) = 0 := by
          intro h0; simp only [u32CallCount, Nat.add_eq_zero_iff] at h0 ⊢
          exact ⟨h0.1, u32CallCount_fuseList_eq_zero env h0.2⟩
        have hdb1 : depthBump d dU32 (u32CallCount (.call nm ts (fuseList env xs))) ≤
            depthBump d dU32 (u32CallCount (.call nm ts xs)) := depthBump_le_of_zero_imp hzero
        have hdb2 : depthBump (depthBump d dU32 (u32CallCount (.call nm ts (fuseList env xs)))) dU32 (u32CallCountList xs) ≤
            depthBump d dU32 (u32CallCount (.call nm ts xs)) := by
          rw [depthBump_depthBump]
          apply depthBump_le_of_zero_imp
          intro h0; simp only [Nat.add_eq_zero_iff]
          exact ⟨hzero h0, (Nat.add_eq_zero_iff.mp (by unfold u32CallCount at h0; exact h0)).2⟩
        exact .call (lt_of_lt_of_le hlt hdb1) (items'.mono hdb2) hcal
  | env, bound, .letValue p v b, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    simp only [isSimpleExpr, literalsBounded, noLetShadow, Bool.and_eq_true] at hs hl hn
    obtain ⟨ihVE, ihVS⟩ := fuseExpr_sound_and_safe C hs.1.2 hl.1 hn.1.2 hsub hce hsafe.1
    have hpresV := fuseExpr_preserves env bound hs.1.2 hl.1 hn.1.2
    cases p with
    | bind nm =>
      simp only [fuseExpr]
      set v' := fuseExpr env v
      set env' : ConstEnv :=
        match extractU32Const? env v' with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      set b' := fuseExpr env' b
      have hsub' : ∀ x, x ∈ env'.map Prod.fst → x ∈ nm :: bound := by
        intro x hx
        unfold env' at hx
        cases hex : extractU32Const? env v' with
        | none =>
          rw [hex] at hx; exact List.mem_cons_of_mem _ (hsub x (envRemove_mem_sub hx))
        | some k =>
          rw [hex] at hx; simp only [List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub x (envRemove_mem_sub htl))
      have hce' : ∀ d1 vv h1, EvalExprN world d1 [] locals (qualifyExprF F v') h vv h1 →
          ConstEnvOk env' ((nm, vv) :: locals) := by
        intro d1 vv h1 evV'
        unfold env'
        cases hex : extractU32Const? env v' with
        | none => exact constEnvOk_append_remove (bs := [(nm, vv)]) hce rfl
        | some k =>
          obtain ⟨hval, _⟩ := evalExprN_extractU32Const?_sound C hex hpresV.2.1 hce evV'
          exact constEnvOk_cons_some hce hval
      have hpresB := fuseExpr_preserves env' (nm :: bound) hs.2 hl.2 hn.2
      have hsafeLet' : U32ExprSafe world (.letValue (.bind nm) v' b') locals h := by
        refine ⟨ihVS, fun d1 vv h1 bs evV' hmBind => ?_⟩
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
        subst hmBind
        have evV := ihVE d1 vv h1 evV'
        have hsafeB := hsafe.2 _ vv h1 [(nm, vv)] evV
          (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
        exact (fuseExpr_sound_and_safe C hs.2 hl.2 hn.2 hsub' (hce' d1 vv h1 evV') hsafeB).2
      have hnotNm : nm ∉ env.map Prod.fst := by
        intro hm
        have hbm := hsub nm hm
        have h0 := hn.1.1
        simp [patBoundNames] at h0
        exact h0 hbm
      have hnotS1 : ∀ s1 v1 s2 v2 b2,
          b' = .letValue (.bind s1) v1 (.letValue (.bind s2) v2 b2) → s1 ∉ env.map Prod.fst := by
        intro s1 v1 s2 v2 b2 hbEq hm
        have hbm := hsub s1 hm
        have hnb' : noLetShadow (nm :: bound) b' = true := hpresB.2.2
        rw [hbEq] at hnb'
        simp only [noLetShadow, patBoundNames, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, Bool.not_eq_true'] at hnb'
        have hct : (nm :: bound).contains s1 = true := List.contains_iff_mem.mpr (List.mem_cons_of_mem _ hbm)
        rw [hct] at hnb'
        cases hnb'.1.1
      have liftLet' : ∀ {d r h'},
          EvalExprN world d [] locals (qualifyExprF F (.letValue (.bind nm) v' b')) h r h' →
          EvalExprN world (depthBump d dU32 (u32CallCount (.letValue (.bind nm) v b))) [] locals
            (qualifyExprF F (.letValue (.bind nm) v b)) h r h' := by
        intro d r h' ev
        simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at ev ⊢
        obtain ⟨vv, hm, evV', evB'⟩ := evalExprN_let_bind_inv ev
        have evV := ihVE d vv hm evV'
        have hsafeB := hsafe.2 _ vv hm [(nm, vv)] evV
          (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
        obtain ⟨ihBE, _⟩ := fuseExpr_sound_and_safe C hs.2 hl.2 hn.2 hsub' (hce' d vv hm evV') hsafeB
        have evB := ihBE d r h' evB'
        exact .letValue (bindings := [(nm, vv)])
          (evV.mono (depthBump_mono_k (by simp [u32CallCount])))
          (by simp [World.matchPattern, matchPatternWith])
          (evB.mono (depthBump_mono_k (by simp [u32CallCount])))
      cases htr : tryFuseLet env nm v' b' with
      | none =>
        simp only [Option.getD_none]
        exact ⟨fun _ _ _ ev => liftLet' ev, hsafeLet'⟩
      | some e' =>
        simp only [Option.getD_some]
        obtain ⟨hTrE, hTrS⟩ := tryFuseLet_backward_and_safe C htr hpresV.1 hpresB.1
          hpresV.2.1 hpresB.2.1 hnotNm hnotS1 hsafeLet' hce
        refine ⟨fun d r h' ev => ?_, hTrS⟩
        have ev1 := liftLet' (hTrE d r h' ev)
        have hzero : u32CallCount (.letValue (.bind nm) v b) = 0 →
            u32CallCount (.letValue (.bind nm) v' b') = 0 := by
          intro h0; simp only [u32CallCount, Nat.add_eq_zero_iff] at h0 ⊢
          exact ⟨u32CallCount_fuseExpr_eq_zero env h0.1, u32CallCount_fuseExpr_eq_zero env' h0.2⟩
        have hdb : depthBump (depthBump d dU32 (u32CallCount (.letValue (.bind nm) v' b'))) dU32
            (u32CallCount (.letValue (.bind nm) v b)) ≤
            depthBump d dU32 (u32CallCount (.letValue (.bind nm) v b)) := by
          rw [depthBump_depthBump]
          apply depthBump_le_of_zero_imp
          intro h0; simp [hzero h0, h0]
        exact ev1.mono hdb
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _ =>
      have hsub' : ∀ (names : List String) x, x ∈ (envRemove names env).map Prod.fst →
          x ∈ names ++ bound :=
        fun _ x hx => List.mem_append_right _ (hsub x (envRemove_mem_sub hx))
      refine ⟨fun d r h' ev => ?_, ⟨ihVS, fun d1 vv h1 bs evV' hm => ?_⟩⟩
      · simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        cases ev with
        | letValue evV' hm evB' =>
          have evV := ihVE d _ _ evV'
          have hnames := matchPattern_names_of_simple hs.1.1 hm
          have hce' := constEnvOk_append_remove hce hnames
          have hsafeB := hsafe.2 _ _ _ _ evV hm
          obtain ⟨ihBE, _⟩ := fuseExpr_sound_and_safe C hs.2 hl.2 hn.2 (hsub' _) hce' hsafeB
          have evB := ihBE d r h' evB'
          exact .letValue (evV.mono (depthBump_mono_k (by simp [u32CallCount]))) hm
            (evB.mono (depthBump_mono_k (by simp [u32CallCount])))
      · have evV := ihVE d1 vv h1 evV'
        have hnames := matchPattern_names_of_simple hs.1.1 hm
        have hce' := constEnvOk_append_remove hce hnames
        have hsafeB := hsafe.2 _ vv h1 bs evV hm
        exact (fuseExpr_sound_and_safe C hs.2 hl.2 hn.2 (hsub' _) hce' hsafeB).2
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isSimplePat] at hs
  | env, bound, .matchValue s arms, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    simp only [isSimpleExpr, literalsBounded, noLetShadow, Bool.and_eq_true] at hs hl hn
    obtain ⟨ihSE, ihSS⟩ := fuseExpr_sound_and_safe C hs.1 hl.1 hn.1 hsub hce hsafe.1
    refine ⟨fun d r h' ev => ?_, ⟨ihSS, fun d1 vs h1 evS' => ?_⟩⟩
    · simp only [fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | matchValue evS' hsel evB' =>
        have evS := ihSE d _ _ evS'
        have hselMap :
            ∀ (as : List (Pat × Expr)) (v : SourceValue F) (hm : Heap F)
              (bs : Environment F Nat) (bodyF : Aiur.Generic.Expr F),
              SourceSemantics.selectArm world [] hm v
                ((fuseArms env as).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                .ok (some (bs, bodyF)) →
              ∃ p b, (p, b) ∈ as ∧
                bodyF = qualifyExprF F (fuseExpr (envRemove (patBoundNames p) env) b) ∧
                world.matchPattern [] hm (qualifyPatF F p) v = .ok (some bs) ∧
                SourceSemantics.selectArm world [] hm v
                  (as.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                  .ok (some (bs, qualifyExprF F b)) := by
          intro as v hm bs bodyF hsel0
          induction as with
          | nil => simp [fuseArms, SourceSemantics.selectArm, pure, Except.pure] at hsel0
          | cons hd tl ih =>
            rcases hd with ⟨p, b⟩
            simp only [fuseArms, List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel0 ⊢
            cases hmp : world.matchPattern [] hm (qualifyPatF F p) v with
            | error _ => simp [hmp] at hsel0
            | ok o =>
              cases o with
              | some bs' =>
                simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel0 ⊢
                obtain ⟨rfl, rfl⟩ := hsel0
                exact ⟨p, b, List.mem_cons_self, rfl, hmp, rfl, rfl⟩
              | none =>
                simp only [hmp] at hsel0 ⊢
                obtain ⟨p', b', hm', hbf, hmp', hs'⟩ := ih hsel0
                exact ⟨p', b', List.mem_cons_of_mem _ hm', hbf, hmp', hs'⟩
        have hsel0 := hsel; rw [map_qualifyArmsF] at hsel0
        obtain ⟨p, b, hmem, rfl, hmp, hselOrig⟩ := hselMap arms _ _ _ _ hsel0
        have hpa := (isSimpleExprArms_iff.mp hs.2) (p, b) hmem
        have hlbA := (literalsBoundedArms_iff.mp hl.2) (p, b) hmem
        have hnA : noLetShadow (patBoundNames p ++ bound) b = true := by
          have hnArms := hn.2
          clear hsel hsel0 evS evS' evB' hmp hselOrig hs hl hn hsafe
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [noLetShadowArms, Bool.and_eq_true] at hnArms
            rcases List.mem_cons.mp hmem with heq | htl
            · cases heq; exact hnArms.1
            · exact ih htl hnArms.2
        have hsub' : ∀ x, x ∈ (envRemove (patBoundNames p) env).map Prod.fst →
            x ∈ patBoundNames p ++ bound :=
          fun x hx => List.mem_append_right _ (hsub x (envRemove_mem_sub hx))
        have hnames := matchPattern_names_of_simple hpa.1 hmp
        have hsafeB := u32ArmsSafe_mem (hsafe.2 _ _ _ evS) hmem hmp
        obtain ⟨ihBE, _⟩ := fuseExpr_sound_and_safe C hpa.2 hlbA hnA hsub'
          (constEnvOk_append_remove hce hnames) hsafeB
        have evB := ihBE d r h' evB'
        have hleArm : u32CallCount b ≤ u32CallCountArms arms := by
          clear hsel hsel0 evS evS' evB' evB hmp hselOrig hs hl hn hsafe hsafeB hpa hlbA hnA hsub' hnames ihBE
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [u32CallCountArms]
            rcases List.mem_cons.mp hmem with heq | htl
            · cases heq; omega
            · have := ih htl; omega
        refine .matchValue (evS.mono (depthBump_mono_k (by simp [u32CallCount]))) ?_
          (evB.mono (depthBump_mono_k (by simp [u32CallCount]; omega)))
        rw [map_qualifyArmsF]; exact hselOrig
    · have evS := ihSE d1 vs h1 evS'
      have hsafeArms := hsafe.2 _ vs h1 evS
      have hsz : ∀ a ∈ arms, sizeOf a.2 < sizeOf (Expr.matchValue s arms) := by
        intro ⟨p0, b0⟩ ha
        have hlt := List.sizeOf_lt_of_mem ha
        simp only [Prod.mk.sizeOf_spec, Generic.Expr.matchValue.sizeOf_spec] at hlt ⊢
        omega
      suffices ∀ (as : List (Pat × Expr)),
          (∀ a ∈ as, sizeOf a.2 < sizeOf (Expr.matchValue s arms)) →
          isSimpleExprArms as = true →
          literalsBoundedArms as = true →
          noLetShadowArms bound as = true →
          U32ArmsSafe world as locals h1 vs →
          U32ArmsSafe world (fuseArms env as) locals h1 vs from
        this arms hsz hs.2 hl.2 hn.2 hsafeArms
      intro as
      induction as with
      | nil => intro _ _ _ _ _; trivial
      | cons hd tl ih =>
        intro hsz' hs' hl' hn' hsafe'
        rcases hd with ⟨p, b⟩
        simp only [isSimpleExprArms, literalsBoundedArms, noLetShadowArms, Bool.and_eq_true] at hs' hl' hn'
        have hmemB : sizeOf b < sizeOf (Expr.matchValue s arms) := hsz' (p, b) List.mem_cons_self
        refine ⟨fun bs hm => ?_, ih (fun a ha => hsz' a (List.mem_cons_of_mem _ ha)) hs'.2 hl'.2 hn'.2 hsafe'.2⟩
        have hsub' : ∀ x, x ∈ (envRemove (patBoundNames p) env).map Prod.fst →
            x ∈ patBoundNames p ++ bound :=
          fun x hx => List.mem_append_right _ (hsub x (envRemove_mem_sub hx))
        have hnames := matchPattern_names_of_simple hs'.1.1 hm
        exact (fuseExpr_sound_and_safe C hs'.1.2 hl'.1 hn'.1 hsub'
          (constEnvOk_append_remove hce hnames) (hsafe'.1 bs hm)).2
termination_by _ _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp only [Generic.Expr.matchValue.sizeOf_spec] at hmemB; omega)
    | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem fuseList_sound_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) :
    ∀ {env : ConstEnv} {bound : List String} {xs : List Expr} {locals : Environment F Nat} {h : Heap F},
      isSimpleExprList xs = true →
      literalsBoundedList xs = true →
      noLetShadowList bound xs = true →
      (∀ x, x ∈ env.map Prod.fst → x ∈ bound) →
      ConstEnvOk env locals →
      U32ArgsSafe world xs locals h →
      (∀ d ws h', EvalArgsN world d [] locals ((fuseList env xs).map (qualifyExprF F)) h ws h' →
        EvalArgsN world (depthBump d dU32 (u32CallCountList xs)) [] locals (xs.map (qualifyExprF F)) h ws h') ∧
      U32ArgsSafe world (fuseList env xs) locals h
  | _, _, [], _, _, _, _, _, _, _, _ => ⟨fun _ _ _ ev => by cases ev; exact .nil, trivial⟩
  | env, bound, a :: tl, locals, h, hs, hl, hn, hsub, hce, hsafe => by
    simp only [isSimpleExprList, literalsBoundedList, noLetShadowList, Bool.and_eq_true] at hs hl hn
    obtain ⟨ihAE, ihAS⟩ := fuseExpr_sound_and_safe C hs.1 hl.1 hn.1 hsub hce hsafe.1
    refine ⟨fun d ws h' ev => ?_, ⟨ihAS, fun d1 va h1 evA' => ?_⟩⟩
    · simp only [fuseList, List.map_cons] at ev
      cases ev with
      | cons hd rest =>
        have evA := ihAE d _ _ hd
        obtain ⟨ihTE, _⟩ := fuseList_sound_and_safe C hs.2 hl.2 hn.2 hsub hce (hsafe.2 _ _ _ evA)
        have evT := ihTE d _ h' rest
        exact .cons (evA.mono (depthBump_mono_k (by simp [u32CallCountList])))
          (evT.mono (depthBump_mono_k (by simp [u32CallCountList])))
    · have evA := ihAE d1 va h1 evA'
      exact (fuseList_sound_and_safe C hs.2 hl.2 hn.2 hsub hce (hsafe.2 _ va h1 evA)).2
termination_by _ _ xs => sizeOf xs

end

/-- **Phase 1 Whole-Expression Depth-Tracked Backward Simulation (`fuseExpr`)**:
for ANY simple, literal-bounded, non-shadowing, U32-safe expression `e`, an `EvalExprN`
derivation of `fuseExpr env e` lifts to `EvalExprN` of `e` with explicit linear depth bound
`d' ≤ d + fuseOverhead e * dU32`. -/
theorem evalExprN_of_fuseExpr {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {bound : List String} {e : Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hs : isSimpleExpr e = true) (hl : literalsBounded e = true)
    (hn : noLetShadow bound e = true)
    (hsub : ∀ x, x ∈ env.map Prod.fst → x ∈ bound)
    (hce : ConstEnvOk env locals)
    (hsafe : U32ExprSafe world e locals h)
    (ev : EvalExprN world d [] locals (qualifyExprF F (fuseExpr env e)) h r h') :
    ∃ d', d' ≤ d + fuseOverhead e * dU32 ∧
      EvalExprN world d' [] locals (qualifyExprF F e) h r h' :=
  ⟨depthBump d dU32 (u32CallCount e), depthBump_le_add_mul d dU32 (u32CallCount e),
    (fuseExpr_sound_and_safe C hs hl hn hsub hce hsafe).1 d r h' ev⟩

theorem u32ExprSafe_fuseExpr {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {bound : List String} {e : Expr}
    {locals : Environment F Nat} {h : Heap F}
    (hs : isSimpleExpr e = true) (hl : literalsBounded e = true)
    (hn : noLetShadow bound e = true)
    (hsub : ∀ x, x ∈ env.map Prod.fst → x ∈ bound)
    (hce : ConstEnvOk env locals)
    (hsafe : U32ExprSafe world e locals h) :
    U32ExprSafe world (fuseExpr env e) locals h :=
  (fuseExpr_sound_and_safe C hs hl hn hsub hce hsafe).2

/-! ### Phase 2 Whole-Expression Backward Simulation (`lowerByteShifts`) -/

private theorem allLitsLt_byteShuffleE {bnd : Nat} (hbnd : 1 ≤ bnd) {x : Expr}
    {slots : List (Option Nat)} (hx : allLitsLt bnd x = true) :
    allLitsLt bnd (byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat),
      allLitsLtList bnd (l.map fun
        | some idx => .index (vE "__peep_b") idx
        | none => vE "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp only [List.map_cons, allLitsLtList, allLitsLt, ih, Bool.and_true] <;> rfl
  have h0 : (0 < bnd) := by omega
  simp [byteShuffleE, letE, callE, litE, allLitsLt, allLitsLtList, hx, h0, hslots]

private theorem literalsBounded_byteShuffleE {x : Expr} {slots : List (Option Nat)}
    (hx : literalsBounded x = true) :
    literalsBounded (byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat),
      literalsBoundedList (l.map fun
        | some idx => .index (vE "__peep_b") idx
        | none => vE "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp only [List.map_cons, literalsBoundedList, literalsBounded, ih, Bool.and_true] <;> rfl
  simp [byteShuffleE, letE, callE, litE, literalsBounded, literalsBoundedList, hx, hslots]

private theorem literalsBounded_tryLowerByteShift
    {env : ConstEnv} {nm : String} {ts : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (h : tryLowerByteShift env nm ts xs = some e') (hl : literalsBoundedList xs = true) :
    literalsBounded e' = true := by
  unfold tryLowerByteShift at h; split at h
  · next x c =>
    simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hl
    split at h
    · cases hc : extractU32Const? env c with
      | none => simp [hc] at h
      | some k =>
        rw [hc] at h; simp only [Option.bind_some, byteShrE] at h
        split at h <;> simp at h <;> subst h
        · exact hl.1
        · exact literalsBounded_byteShuffleE hl.1
        · exact literalsBounded_byteShuffleE hl.1
        · exact literalsBounded_byteShuffleE hl.1
    · split at h
      · cases hc : extractU32Const? env c with
        | none => simp [hc] at h
        | some k =>
          rw [hc] at h; simp only [Option.bind_some, byteShlE] at h
          split at h <;> simp at h <;> subst h
          · exact hl.1
          · exact literalsBounded_byteShuffleE hl.1
          · exact literalsBounded_byteShuffleE hl.1
          · exact literalsBounded_byteShuffleE hl.1
      · cases h
  · cases h

private theorem allLitsLt_tryLowerByteShift {bnd : Nat} (hbnd : 1 ≤ bnd)
    {env : ConstEnv} {nm : String} {ts : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    (h : tryLowerByteShift env nm ts xs = some e') (hl : allLitsLtList bnd xs = true) :
    allLitsLt bnd e' = true := by
  unfold tryLowerByteShift at h; split at h
  · next x c =>
    simp only [allLitsLtList, Bool.and_eq_true, Bool.and_true] at hl
    split at h
    · cases hc : extractU32Const? env c with
      | none => simp [hc] at h
      | some k =>
        rw [hc] at h; simp only [Option.bind_some, byteShrE] at h
        split at h <;> simp at h <;> subst h
        · exact hl.1
        · exact allLitsLt_byteShuffleE hbnd hl.1
        · exact allLitsLt_byteShuffleE hbnd hl.1
        · exact allLitsLt_byteShuffleE hbnd hl.1
    · split at h
      · cases hc : extractU32Const? env c with
        | none => simp [hc] at h
        | some k =>
          rw [hc] at h; simp only [Option.bind_some, byteShlE] at h
          split at h <;> simp at h <;> subst h
          · exact hl.1
          · exact allLitsLt_byteShuffleE hbnd hl.1
          · exact allLitsLt_byteShuffleE hbnd hl.1
          · exact allLitsLt_byteShuffleE hbnd hl.1
      · cases h
  · cases h

mutual

private theorem allLitsLt_lowerByteShifts {bnd : Nat} (hbnd : 1 ≤ bnd) (env : ConstEnv) :
    ∀ {e : Expr}, allLitsLt bnd e = true → allLitsLt bnd (lowerByteShifts env e) = true
  | .literal _, h | .var _, h | .global .., h => h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    allLitsLtList_lowerByteShifts hbnd env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    allLitsLt_lowerByteShifts hbnd env (e := x) h
  | .binary _ l r, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    simp [lowerByteShifts, allLitsLt,
      allLitsLt_lowerByteShifts hbnd env h.1, allLitsLt_lowerByteShifts hbnd env h.2]
  | .call nm ts xs, h => by
    simp only [lowerByteShifts]
    have hxs := allLitsLtList_lowerByteShifts hbnd env h
    cases htr : tryLowerByteShift env nm ts (lowerByteShiftsList env xs) with
    | some e' => simp only [Option.getD_some]; exact allLitsLt_tryLowerByteShift hbnd htr hxs
    | none => simp [allLitsLt, hxs]
  | .letValue p v b, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    have hv := allLitsLt_lowerByteShifts hbnd env h.1
    cases p with
    | bind nm =>
      simp [lowerByteShifts, allLitsLt, hv, allLitsLt_lowerByteShifts hbnd _ h.2]
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [lowerByteShifts, allLitsLt, hv, allLitsLt_lowerByteShifts hbnd _ h.2]
  | .matchValue s arms, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    simp [lowerByteShifts, allLitsLt,
      allLitsLt_lowerByteShifts hbnd env h.1, allLitsLtArms_lowerByteShifts hbnd env h.2]

private theorem allLitsLtList_lowerByteShifts {bnd : Nat} (hbnd : 1 ≤ bnd) (env : ConstEnv) :
    ∀ {xs : List Expr}, allLitsLtList bnd xs = true → allLitsLtList bnd (lowerByteShiftsList env xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allLitsLtList, Bool.and_eq_true] at h
    simp [lowerByteShiftsList, allLitsLtList,
      allLitsLt_lowerByteShifts hbnd env h.1, allLitsLtList_lowerByteShifts hbnd env h.2]

private theorem allLitsLtArms_lowerByteShifts {bnd : Nat} (hbnd : 1 ≤ bnd) (env : ConstEnv) :
    ∀ {arms : List (Pat × Expr)}, allLitsLtArms bnd arms = true →
      allLitsLtArms bnd (lowerByteShiftsArms env arms) = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [allLitsLtArms, Bool.and_eq_true] at h
    simp [lowerByteShiftsArms, allLitsLtArms,
      allLitsLt_lowerByteShifts hbnd (envRemove (patBoundNames p) env) h.1,
      allLitsLtArms_lowerByteShifts hbnd env h.2]

end

mutual

private theorem literalsBounded_lowerByteShifts (env : ConstEnv) :
    ∀ {e : Expr}, literalsBounded e = true → literalsBounded (lowerByteShifts env e) = true
  | .literal _, h | .var _, h | .global .., h => h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    literalsBoundedList_lowerByteShifts env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    literalsBounded_lowerByteShifts env (e := x) h
  | .binary _ l r, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    simp [lowerByteShifts, literalsBounded,
      literalsBounded_lowerByteShifts env h.1, literalsBounded_lowerByteShifts env h.2]
  | .call nm ts xs, h => by
    simp only [lowerByteShifts]
    have hxs := literalsBoundedList_lowerByteShifts env (literalsBounded_call_args h)
    cases htr : tryLowerByteShift env nm ts (lowerByteShiftsList env xs) with
    | some e' =>
      simp only [Option.getD_some]
      exact literalsBounded_tryLowerByteShift htr hxs
    | none =>
      simp only [Option.getD_none]
      cases ts with
      | none => exact hxs
      | some t =>
        cases t with
        | cons _ _ => exact hxs
        | nil =>
          cases xs with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | cons _ _ => exact hxs
            | nil =>
              simp only [lowerByteShiftsList, literalsBoundedList, Bool.and_true] at hxs
              simp only [lowerByteShiftsList, literalsBounded] at h ⊢
              cases hof : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                simp only [hof, ↓reduceIte, Bool.and_eq_true] at h ⊢
                exact ⟨allLitsLt_lowerByteShifts (by unfold natLimit; omega) env h.1, hxs⟩
              | false =>
                simp only [hof, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hff : (nm == "UInt32::from_field") with
                | true =>
                  simp only [hff, ↓reduceIte, Bool.and_eq_true] at h ⊢
                  exact ⟨allLitsLt_lowerByteShifts (by unfold U32.base; omega) env h.1, hxs⟩
                | false =>
                  simp only [hff, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact hxs
  | .letValue p v b, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    have hv := literalsBounded_lowerByteShifts env h.1
    cases p with
    | bind nm => simp [lowerByteShifts, literalsBounded, hv, literalsBounded_lowerByteShifts _ h.2]
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [lowerByteShifts, literalsBounded, hv, literalsBounded_lowerByteShifts _ h.2]
  | .matchValue s arms, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    simp [lowerByteShifts, literalsBounded,
      literalsBounded_lowerByteShifts env h.1, literalsBoundedArms_lowerByteShifts env h.2]

private theorem literalsBoundedList_lowerByteShifts (env : ConstEnv) :
    ∀ {xs : List Expr}, literalsBoundedList xs = true →
      literalsBoundedList (lowerByteShiftsList env xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [literalsBoundedList, Bool.and_eq_true] at h
    simp [lowerByteShiftsList, literalsBoundedList,
      literalsBounded_lowerByteShifts env h.1, literalsBoundedList_lowerByteShifts env h.2]

private theorem literalsBoundedArms_lowerByteShifts (env : ConstEnv) :
    ∀ {arms : List (Pat × Expr)}, literalsBoundedArms arms = true →
      literalsBoundedArms (lowerByteShiftsArms env arms) = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [literalsBoundedArms, Bool.and_eq_true] at h
    simp [lowerByteShiftsArms, literalsBoundedArms,
      literalsBounded_lowerByteShifts (envRemove (patBoundNames p) env) h.1,
      literalsBoundedArms_lowerByteShifts env h.2]

end

end PeepholeSound

mutual

private theorem u32CallCount_lowerByteShifts_eq_zero (env : ConstEnv) :
    ∀ {e : Expr}, u32CallCount e = 0 → u32CallCount (lowerByteShifts env e) = 0
  | .literal _, _ | .var _, _ | .global .., _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    u32CallCount_lowerByteShiftsList_eq_zero env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    u32CallCount_lowerByteShifts_eq_zero env (e := x) h
  | .binary _ l r, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    simp [lowerByteShifts, u32CallCount,
      u32CallCount_lowerByteShifts_eq_zero env h.1, u32CallCount_lowerByteShifts_eq_zero env h.2]
  | .call nm ts xs, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    have hnotOp : isPeepholeU32Op nm = false := by
      cases hp : isPeepholeU32Op nm
      · rfl
      · simp [hp] at h
    have hxs0 := u32CallCount_lowerByteShiftsList_eq_zero env h.2
    have htrNone : tryLowerByteShift env nm ts (lowerByteShiftsList env xs) = none := by
      unfold tryLowerByteShift; split
      · have hneShr : isShrName nm = false := by
          cases hc : isShrName nm
          · rfl
          · simp only [isShrName, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl <;> simp [isPeepholeU32Op, takesU32Args] at hnotOp
        have hneShl : isShlName nm = false := by
          cases hc : isShlName nm
          · rfl
          · simp only [isShlName, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl <;> simp [isPeepholeU32Op, takesU32Args] at hnotOp
        simp [hneShr, hneShl]
      · rfl
    simp [lowerByteShifts, htrNone, u32CallCount, hnotOp, hxs0]
  | .letValue p v b, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    have hv0 := u32CallCount_lowerByteShifts_eq_zero env h.1
    cases p with
    | bind nm =>
      simp only [lowerByteShifts, u32CallCount, Nat.add_eq_zero_iff]
      exact ⟨hv0, u32CallCount_lowerByteShifts_eq_zero _ h.2⟩
    | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp only [lowerByteShifts, u32CallCount, Nat.add_eq_zero_iff]
      exact ⟨hv0, u32CallCount_lowerByteShifts_eq_zero _ h.2⟩
  | .matchValue s arms, h => by
    simp only [u32CallCount, Nat.add_eq_zero_iff] at h
    simp [lowerByteShifts, u32CallCount,
      u32CallCount_lowerByteShifts_eq_zero env h.1, u32CallCount_lowerByteShiftsArms_eq_zero env h.2]

private theorem u32CallCount_lowerByteShiftsList_eq_zero (env : ConstEnv) :
    ∀ {xs : List Expr}, u32CallCountList xs = 0 → u32CallCountList (lowerByteShiftsList env xs) = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [u32CallCountList, Nat.add_eq_zero_iff] at h
    simp [lowerByteShiftsList, u32CallCountList,
      u32CallCount_lowerByteShifts_eq_zero env h.1, u32CallCount_lowerByteShiftsList_eq_zero env h.2]

private theorem u32CallCount_lowerByteShiftsArms_eq_zero (env : ConstEnv) :
    ∀ {arms : List (Pat × Expr)}, u32CallCountArms arms = 0 →
      u32CallCountArms (lowerByteShiftsArms env arms) = 0
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [u32CallCountArms, Nat.add_eq_zero_iff] at h
    simp [lowerByteShiftsArms, u32CallCountArms,
      u32CallCount_lowerByteShifts_eq_zero (envRemove (patBoundNames p) env) h.1,
      u32CallCount_lowerByteShiftsArms_eq_zero env h.2]

end

section PeepholeSound

variable {F : Type} [Field F] [DecidableEq F]

/-- Depth-tracked inversion of `byteShuffleE x [s0, s1, s2, s3]` supporting arbitrary
(possibly heap-allocating!) `x`. -/
private theorem evalExprN_byteShuffleE_inv {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {locals : Environment F Nat} {x : Expr}
    {s0 s1 s2 s3 : Option Nat} {h h' : Heap F} {r : SourceValue F}
    (hs0 : s0.all (· < 4) = true) (hs1 : s1.all (· < 4) = true)
    (hs2 : s2.all (· < 4) = true) (hs3 : s3.all (· < 4) = true)
    (hxWord : ∀ vx hm, EvalExprN world d [] locals (qualifyExprF F x) h vx hm → ∃ nx, isU32Val nx vx)
    (ev : EvalExprN world d [] locals (qualifyExprF F (byteShuffleE x [s0, s1, s2, s3])) h r h') :
    ∃ vx b0 b1 b2 b3,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      EvalExprN world d [] locals (qualifyExprF F x) h vx h' ∧
      isU32Val (U32.pack b0 b1 b2 b3) vx ∧
      isU32Val (U32.pack (pickByte b0 b1 b2 b3 s0) (pickByte b0 b1 b2 b3 s1)
        (pickByte b0 b1 b2 b3 s2) (pickByte b0 b1 b2 b3 s3)) r := by
  have hqTb : qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" := rfl
  have hqU8 : qualifyName "UInt8::from_fields" = "UInt8::from_fields" := rfl
  have hqFb : qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" := rfl
  unfold byteShuffleE letE callE litE vE at ev
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Option.map_some, List.map_nil, List.map_cons,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero, hqTb, hqU8, hqFb] at ev
  obtain ⟨vb, h1, evTb, evRest1⟩ := evalExprN_let_bind_inv ev
  obtain ⟨_, vx, h0', _, evX, hfnTb⟩ := evalExprN_call1_inv evTb
  obtain ⟨nx, hvx⟩ := hxWord vx h0' (by simpa only [qualifyExprF] using evX)
  obtain ⟨rfl, rfl⟩ := C.u32.to_bytes nx vx h0' vb h1 hvx hfnTb.toEvalFn
  obtain ⟨vz, vw, h2, evZ, evRest2⟩ := evalExprN_let_tuple2_wild_inv evRest1
  obtain ⟨_, v0, v1, hz1, hz2, _, evL0, evL1, hfnZ⟩ := evalExprN_call2_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL1
  obtain ⟨rfl, a0, a1, ha0, _ha1, hfa0, _hfa1, htupZ⟩ := C.u32.u8_from_fields _ _ _ _ _ hfnZ.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupZ
  obtain ⟨rfl, _⟩ := htupZ
  have ha0Zero : a0 = 0 :=
    (C.fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
      (by simpa [Value.field.injEq] using hfa0)).symm
  subst ha0Zero
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hvx
  obtain ⟨_, varr, h3, _, evArr, hfnFb⟩ := evalExprN_call1_inv evRest2
  obtain ⟨w0, w1, w2, w3, ha1, ha2, ha3, ev0, ev1, ev2, ev3, rfl⟩ := evalExprN_array4_inv evArr
  have evalSlot : ∀ (s : Option Nat) (hf : Heap F) (w : SourceValue F) (hf' : Heap F),
      EvalExprN world d []
        (("__peep_z", Value.field 0) ::
          ("__peep_b", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) ::
          locals)
        (Aiur.Generic.Expr.map Nat.cast (qualifyExpr
          (match s with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z")))
        hf w hf' →
      s.all (· < 4) = true →
      w = .field ((pickByte b0 b1 b2 b3 s : Nat) : F) ∧ hf' = hf := by
    intro s hf w hf' evs hi
    cases s with
    | none =>
      simp only [qualifyExpr, Aiur.Generic.Expr.map] at evs
      obtain ⟨hlook, rfl⟩ := evalExprN_var_inv evs
      simp at hlook
      exact ⟨by simpa [pickByte] using hlook.symm, rfl⟩
    | some idx =>
      simp only [qualifyExpr, Aiur.Generic.Expr.map] at evs
      obtain ⟨vv, evv, hproj⟩ := evalExprN_index_inv evs
      obtain ⟨hlook, rfl⟩ := evalExprN_var_inv evv
      simp at hlook; subst hlook
      simp only [Option.all_some, decide_eq_true_eq] at hi
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
        · simp [Aiur.projectValue] at hproj
          exact ⟨by simpa [pickByte] using hproj.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalSlot s0 _ w0 ha1 ev0 hs0
  obtain ⟨rfl, rfl⟩ := evalSlot s1 _ w1 ha2 ev1 hs1
  obtain ⟨rfl, rfl⟩ := evalSlot s2 _ w2 ha3 ev2 hs2
  obtain ⟨rfl, rfl⟩ := evalSlot s3 _ w3 h3 ev3 hs3
  have pickLt : ∀ s : Option Nat, pickByte b0 b1 b2 b3 s < 256 := by
    intro s; cases s with
    | none => simp [pickByte]
    | some idx => rcases idx with _ | _ | _ | _ | _ <;> simp [pickByte] <;> omega
  have hU32Arr : isU32Val
      (U32.pack (pickByte b0 b1 b2 b3 s0) (pickByte b0 b1 b2 b3 s1)
        (pickByte b0 b1 b2 b3 s2) (pickByte b0 b1 b2 b3 s3))
      (.tuple [
        .field ((pickByte b0 b1 b2 b3 s0 : Nat) : F),
        .field ((pickByte b0 b1 b2 b3 s1 : Nat) : F),
        .field ((pickByte b0 b1 b2 b3 s2 : Nat) : F),
        .field ((pickByte b0 b1 b2 b3 s3 : Nat) : F)]) :=
    ⟨_, _, _, _, pickLt s0, pickLt s1, pickLt s2, pickLt s3, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := C.u32.from_bytes _ _ _ _ _ hU32Arr hfnFb.toEvalFn
  exact ⟨_, b0, b1, b2, b3, hb0, hb1, hb2, hb3, by simpa only [qualifyExprF] using evX,
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, hU32Arr⟩

private theorem u32ExprSafe_byteShuffleE {world : World F} {x : Expr} {slots : List (Option Nat)}
    {locals : Environment F Nat} {h : Heap F} (hx : U32ExprSafe world x locals h) :
    U32ExprSafe world (byteShuffleE x slots) locals h := by
  have hslots : ∀ (l : List (Option Nat)) loc hh,
      U32ArgsSafe world (l.map fun
        | some idx => .index (vE "__peep_b") idx
        | none => vE "__peep_z") loc hh := by
    intro l loc; induction l with
    | nil => intro _; trivial
    | cons o tl ih => intro _; cases o <;> exact ⟨trivial, fun _ _ _ _ => ih _⟩
  refine ⟨⟨⟨hx, fun _ _ _ _ => trivial⟩, fun hbad => by cases hbad⟩, fun _ _ _ _ _ _ => ?_⟩
  refine ⟨⟨⟨trivial, fun _ _ _ _ => ⟨trivial, fun _ _ _ _ => trivial⟩⟩, fun hbad => by cases hbad⟩,
    fun _ _ _ _ _ _ => ?_⟩
  exact ⟨⟨hslots slots _ _, fun _ _ _ _ => trivial⟩, fun hbad => by cases hbad⟩

/-- Local backward simulation + `U32ExprSafe` preservation for `tryLowerByteShift`. -/
private theorem tryLowerByteShift_backward_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Expr} {e' : Expr}
    {locals : Environment F Nat} {h : Heap F}
    (htr : tryLowerByteShift env nm ts xs = some e')
    (hlb : literalsBoundedList xs = true)
    (hsafe : U32ExprSafe world (.call nm ts xs) locals h)
    (hce : ConstEnvOk env locals) :
    (∀ d r h', EvalExprN world d [] locals (qualifyExprF F e') h r h' →
      EvalExprN world (depthBump d dU32 (u32CallCount (.call nm ts xs))) [] locals
        (qualifyExprF F (.call nm ts xs)) h r h') ∧
    U32ExprSafe world e' locals h := by
  unfold tryLowerByteShift at htr
  split at htr
  · next x c =>
    simp only [literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hlb
    have hsafeX : U32ExprSafe world x locals h := hsafe.1.1
    split at htr
    · next hshr =>
      cases hc : extractU32Const? env c with
      | none => simp [hc] at htr
      | some k =>
        rw [hc] at htr; simp only [Option.bind_some, byteShrE] at htr
        have hms : matchShiftConst env (.call nm (some []) [x, c]) = some (true, x, k % 32) := by
          simp [matchShiftConst, hshr, hc]
        have hlbCall : literalsBounded (.call nm (some []) [x, c]) = true := by
          simp [literalsBounded, literalsBoundedList, hlb.1, hlb.2]
        have hxWord : ∀ d vx hm, EvalExprN world d [] locals (qualifyExprF F x) h vx hm →
            ∃ nx, isU32Val nx vx := fun d vx hm evX =>
          let ⟨nx, _, hnx, _, _⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX; ⟨nx, hnx⟩
        split at htr
        · next hk0 =>
          simp only [Option.some.injEq] at htr; subst htr
          refine ⟨fun d r h' ev => ?_, hsafeX⟩
          obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce ev
          simp only [↓reduceIte, hk0, Nat.shiftRight_zero] at hvr
          have heq := isU32Val_val_unique hvr hnx
          rwa [heq] at evSh
        · next hk8 =>
          simp only [Option.some.injEq] at htr; subst htr
          refine ⟨fun d r h' ev => ?_, u32ExprSafe_byteShuffleE hsafeX⟩
          obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hr⟩ :=
            evalExprN_byteShuffleE_inv C rfl rfl rfl rfl (hxWord d) ev
          obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX
          have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvx hnx; subst hnxEq
          simp only [↓reduceIte, hk8, shr8_pack hb0 hb1 hb2 hb3] at hvr
          have heq := isU32Val_val_unique hvr (by simpa [pickByte] using hr)
          rwa [heq] at evSh
        · next hk16 =>
          simp only [Option.some.injEq] at htr; subst htr
          refine ⟨fun d r h' ev => ?_, u32ExprSafe_byteShuffleE hsafeX⟩
          obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hr⟩ :=
            evalExprN_byteShuffleE_inv C rfl rfl rfl rfl (hxWord d) ev
          obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX
          have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvx hnx; subst hnxEq
          simp only [↓reduceIte, hk16, shr16_pack hb0 hb1 hb2 hb3] at hvr
          have heq := isU32Val_val_unique hvr (by simpa [pickByte] using hr)
          rwa [heq] at evSh
        · next hk24 =>
          simp only [Option.some.injEq] at htr; subst htr
          refine ⟨fun d r h' ev => ?_, u32ExprSafe_byteShuffleE hsafeX⟩
          obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hr⟩ :=
            evalExprN_byteShuffleE_inv C rfl rfl rfl rfl (hxWord d) ev
          obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX
          have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvx hnx; subst hnxEq
          simp only [↓reduceIte, hk24, shr24_pack hb0 hb1 hb2 hb3] at hvr
          have heq := isU32Val_val_unique hvr (by simpa [pickByte] using hr)
          rwa [heq] at evSh
        · cases htr
    · split at htr
      · next hnotShr hshl =>
        cases hc : extractU32Const? env c with
        | none => simp [hc] at htr
        | some k =>
          rw [hc] at htr; simp only [Option.bind_some, byteShlE] at htr
          have hms : matchShiftConst env (.call nm (some []) [x, c]) = some (false, x, k % 32) := by
            simp [matchShiftConst, hnotShr, hshl, hc]
          have hlbCall : literalsBounded (.call nm (some []) [x, c]) = true := by
            simp [literalsBounded, literalsBoundedList, hlb.1, hlb.2]
          have hxWord : ∀ d vx hm, EvalExprN world d [] locals (qualifyExprF F x) h vx hm →
              ∃ nx, isU32Val nx vx := fun d vx hm evX =>
            let ⟨nx, _, hnx, _, _⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX; ⟨nx, hnx⟩
          split at htr
          · next hk0 =>
            simp only [Option.some.injEq] at htr; subst htr
            refine ⟨fun d r h' ev => ?_, hsafeX⟩
            obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce ev
            simp only [Bool.false_eq_true, ↓reduceIte, hk0, Nat.shiftLeft_zero,
              Nat.mod_eq_of_lt (isU32Val_lt hnx)] at hvr
            have heq := isU32Val_val_unique hvr hnx
            rwa [heq] at evSh
          · next hk8 =>
            simp only [Option.some.injEq] at htr; subst htr
            refine ⟨fun d r h' ev => ?_, u32ExprSafe_byteShuffleE hsafeX⟩
            obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hr⟩ :=
              evalExprN_byteShuffleE_inv C rfl rfl rfl rfl (hxWord d) ev
            obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX
            have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvx hnx; subst hnxEq
            simp only [Bool.false_eq_true, ↓reduceIte, hk8, shl8_pack hb0 hb1 hb2 hb3] at hvr
            have heq := isU32Val_val_unique hvr (by simpa [pickByte] using hr)
            rwa [heq] at evSh
          · next hk16 =>
            simp only [Option.some.injEq] at htr; subst htr
            refine ⟨fun d r h' ev => ?_, u32ExprSafe_byteShuffleE hsafeX⟩
            obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hr⟩ :=
              evalExprN_byteShuffleE_inv C rfl rfl rfl rfl (hxWord d) ev
            obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX
            have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvx hnx; subst hnxEq
            simp only [Bool.false_eq_true, ↓reduceIte, hk16, shl16_pack hb0 hb1 hb2 hb3] at hvr
            have heq := isU32Val_val_unique hvr (by simpa [pickByte] using hr)
            rwa [heq] at evSh
          · next hk24 =>
            simp only [Option.some.injEq] at htr; subst htr
            refine ⟨fun d r h' ev => ?_, u32ExprSafe_byteShuffleE hsafeX⟩
            obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hr⟩ :=
              evalExprN_byteShuffleE_inv C rfl rfl rfl rfl (hxWord d) ev
            obtain ⟨nx, vr, hnx, evSh, hvr⟩ := evalExprN_shift_mk C hms hlbCall hsafe hce evX
            have hnxEq := isU32Val_unique (fieldCompatible_toU32Compatible C.fc) hvx hnx; subst hnxEq
            simp only [Bool.false_eq_true, ↓reduceIte, hk24, shl24_pack hb0 hb1 hb2 hb3] at hvr
            have heq := isU32Val_val_unique hvr (by simpa [pickByte] using hr)
            rwa [heq] at evSh
          · cases htr
      · cases htr
  · cases htr

mutual

/-- Simultaneous depth-tracked backward simulation and `U32ExprSafe` preservation for
`lowerByteShifts`. -/
private theorem lowerByteShifts_sound_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) :
    ∀ {env : ConstEnv} {e : Expr} {locals : Environment F Nat} {h : Heap F},
      isSimpleExpr e = true →
      literalsBounded e = true →
      ConstEnvOk env locals →
      U32ExprSafe world e locals h →
      (∀ d r h', EvalExprN world d [] locals (qualifyExprF F (lowerByteShifts env e)) h r h' →
        EvalExprN world (depthBump d dU32 (u32CallCount e)) [] locals (qualifyExprF F e) h r h') ∧
      U32ExprSafe world (lowerByteShifts env e) locals h
  | _, .control .., _, _, hs, _, _, _ | _, .global .., _, _, hs, _, _, _ => by simp [isSimpleExpr] at hs
  | _, .literal _, _, _, _, _, _, _ => ⟨fun _ _ _ ev => ev, trivial⟩
  | _, .var _, _, _, _, _, _, _ => ⟨fun _ _ _ ev => ev, trivial⟩
  | env, .tuple xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (ihE d _ h' items)
  | env, .array xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (ihE d _ h' items)
  | env, .construct n ts c xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (ihE d _ h' items)
  | env, .constructAs ps t c xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (ihE d _ h' items)
  | env, .record hd xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (ihE d _ h' items)
  | env, .update ps xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (ihE d _ h' items) ha
  | env, .builtin op xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShiftsList_sound_and_safe C hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (ihE d _ h' items) ha
  | env, .repeat x n, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (ihE d _ h' item)
  | env, .index x i, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (ihE d _ h' item) hp
  | env, .slice x s t, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs' => exact .slice (ihE d _ h' item) hs'
  | env, .member x f, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (ihE d _ h' item) hp
  | env, .project x i, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (ihE d _ h' item) hp
  | env, .store x, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (ihE d _ _ item)
  | env, .load x, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl' => exact .load (ihE d _ h' item) hl'
  | env, .hint t x ch, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (ihE d _ h' item) ht
  | env, .neg x, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := lowerByteShifts_sound_and_safe C (e := x) hs hl hce hsafe
    refine ⟨fun d r h' ev => ?_, ihS⟩
    simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (ihE d _ h' item) hop
  | env, .binary op l r, locals, h, hs, hl, hce, hsafe => by
    simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hs hl
    obtain ⟨ihLE, ihLS⟩ := lowerByteShifts_sound_and_safe C hs.1 hl.1 hce hsafe.1
    refine ⟨fun d res h' ev => ?_, ⟨ihLS, fun d1 vl h1 evL' => ?_⟩⟩
    · simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | binary el er hop =>
        have evL := ihLE d _ _ el
        obtain ⟨ihRE, _⟩ := lowerByteShifts_sound_and_safe C hs.2 hl.2 hce (hsafe.2 _ _ _ evL)
        have evR := ihRE d _ h' er
        exact .binary (evL.mono (depthBump_mono_k (by simp [u32CallCount])))
          (evR.mono (depthBump_mono_k (by simp [u32CallCount]))) hop
    · have evL := ihLE d1 vl h1 evL'
      exact (lowerByteShifts_sound_and_safe C hs.2 hl.2 hce (hsafe.2 _ vl h1 evL)).2
  | env, .call nm ts xs, locals, h, hs, hl, hce, hsafe => by
    obtain ⟨ihXsE, ihXsS⟩ := lowerByteShiftsList_sound_and_safe C hs (literalsBounded_call_args hl) hce hsafe.1
    have hsafeCall' : U32ExprSafe world (.call nm ts (lowerByteShiftsList env xs)) locals h :=
      ⟨ihXsS, fun ht d vs h' evArgs => hsafe.2 ht _ vs h' (ihXsE d vs h' evArgs)⟩
    have hlbXs' := literalsBoundedList_lowerByteShifts env (literalsBounded_call_args hl)
    simp only [lowerByteShifts]
    cases htr : tryLowerByteShift env nm ts (lowerByteShiftsList env xs) with
    | none =>
      simp only [Option.getD_none]
      refine ⟨fun d r h' ev => ?_, hsafeCall'⟩
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with
      | call hlt items hcal =>
        have items' := (ihXsE d _ _ items).mono (depthBump_mono_k (k2 := u32CallCount (.call nm ts xs)) (by unfold u32CallCount; omega))
        exact .call (lt_of_lt_of_le hlt (le_depthBump _ _ _)) items' hcal
    | some e' =>
      simp only [Option.getD_some]
      obtain ⟨hTrE, hTrS⟩ := tryLowerByteShift_backward_and_safe C htr hlbXs' hsafeCall' hce
      refine ⟨fun d r h' ev => ?_, hTrS⟩
      have ev1 := hTrE d r h' ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1 ⊢
      rw [map_qualifyExprF] at ev1 ⊢
      cases ev1 with
      | call hlt items hcal =>
        have items' := ihXsE _ _ _ items
        have hzero : u32CallCount (.call nm ts xs) = 0 →
            u32CallCount (.call nm ts (lowerByteShiftsList env xs)) = 0 := by
          intro h0; simp only [u32CallCount, Nat.add_eq_zero_iff] at h0 ⊢
          exact ⟨h0.1, u32CallCount_lowerByteShiftsList_eq_zero env h0.2⟩
        have hdb1 := depthBump_le_of_zero_imp (d := d) (dU32 := dU32) hzero
        have hdb2 : depthBump (depthBump d dU32 (u32CallCount (.call nm ts (lowerByteShiftsList env xs)))) dU32
            (u32CallCountList xs) ≤ depthBump d dU32 (u32CallCount (.call nm ts xs)) := by
          rw [depthBump_depthBump]
          apply depthBump_le_of_zero_imp
          intro h0; simp only [Nat.add_eq_zero_iff]
          exact ⟨hzero h0, (Nat.add_eq_zero_iff.mp (by unfold u32CallCount at h0; exact h0)).2⟩
        exact .call (lt_of_lt_of_le hlt hdb1) (items'.mono hdb2) hcal
  | env, .letValue p v b, locals, h, hs, hl, hce, hsafe => by
    simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hs hl
    obtain ⟨ihVE, ihVS⟩ := lowerByteShifts_sound_and_safe C hs.1.2 hl.1 hce hsafe.1
    have hlbV' := literalsBounded_lowerByteShifts env hl.1
    cases p with
    | bind nm =>
      simp only [lowerByteShifts]
      set v' := lowerByteShifts env v
      set env' : ConstEnv :=
        match extractU32Const? env v' with
        | some k => (nm, k) :: envRemove [nm] env
        | none => envRemove [nm] env
      have hce' : ∀ d1 vv h1, EvalExprN world d1 [] locals (qualifyExprF F v') h vv h1 →
          ConstEnvOk env' ((nm, vv) :: locals) := by
        intro d1 vv h1 evV'
        unfold env'
        cases hex : extractU32Const? env v' with
        | none => exact constEnvOk_append_remove (bs := [(nm, vv)]) hce rfl
        | some k =>
          obtain ⟨hval, _⟩ := evalExprN_extractU32Const?_sound C hex hlbV' hce evV'
          exact constEnvOk_cons_some hce hval
      refine ⟨fun d r h' ev => ?_, ⟨ihVS, fun d1 vv h1 bs evV' hmBind => ?_⟩⟩
      · simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at ev ⊢
        obtain ⟨vv, hm, evV', evB'⟩ := evalExprN_let_bind_inv ev
        have evV := ihVE d vv hm evV'
        have hsafeB := hsafe.2 _ vv hm [(nm, vv)] evV
          (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
        obtain ⟨ihBE, _⟩ := lowerByteShifts_sound_and_safe C hs.2 hl.2 (hce' d vv hm evV') hsafeB
        have evB := ihBE d r h' evB'
        exact .letValue (bindings := [(nm, vv)])
          (evV.mono (depthBump_mono_k (by simp [u32CallCount])))
          (by simp [World.matchPattern, matchPatternWith])
          (evB.mono (depthBump_mono_k (by simp [u32CallCount])))
      · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmBind
        subst hmBind
        have evV := ihVE d1 vv h1 evV'
        have hsafeB := hsafe.2 _ vv h1 [(nm, vv)] evV
          (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
        exact (lowerByteShifts_sound_and_safe C hs.2 hl.2 (hce' d1 vv h1 evV') hsafeB).2
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _ =>
      refine ⟨fun d r h' ev => ?_, ⟨ihVS, fun d1 vv h1 bs evV' hm => ?_⟩⟩
      · simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        cases ev with
        | letValue evV' hm evB' =>
          have evV := ihVE d _ _ evV'
          have hnames := matchPattern_names_of_simple hs.1.1 hm
          have hsafeB := hsafe.2 _ _ _ _ evV hm
          obtain ⟨ihBE, _⟩ := lowerByteShifts_sound_and_safe C hs.2 hl.2 (constEnvOk_append_remove hce hnames) hsafeB
          have evB := ihBE d r h' evB'
          exact .letValue (evV.mono (depthBump_mono_k (by simp [u32CallCount]))) hm
            (evB.mono (depthBump_mono_k (by simp [u32CallCount])))
      · have evV := ihVE d1 vv h1 evV'
        have hnames := matchPattern_names_of_simple hs.1.1 hm
        have hsafeB := hsafe.2 _ vv h1 bs evV hm
        exact (lowerByteShifts_sound_and_safe C hs.2 hl.2 (constEnvOk_append_remove hce hnames) hsafeB).2
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isSimplePat] at hs
  | env, .matchValue s arms, locals, h, hs, hl, hce, hsafe => by
    simp only [isSimpleExpr, literalsBounded, Bool.and_eq_true] at hs hl
    obtain ⟨ihSE, ihSS⟩ := lowerByteShifts_sound_and_safe C hs.1 hl.1 hce hsafe.1
    refine ⟨fun d r h' ev => ?_, ⟨ihSS, fun d1 vs h1 evS' => ?_⟩⟩
    · simp only [lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | matchValue evS' hsel evB' =>
        have evS := ihSE d _ _ evS'
        have hselMap :
            ∀ (as : List (Pat × Expr)) (v : SourceValue F) (hm : Heap F)
              (bs : Environment F Nat) (bodyF : Aiur.Generic.Expr F),
              SourceSemantics.selectArm world [] hm v
                ((lowerByteShiftsArms env as).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                .ok (some (bs, bodyF)) →
              ∃ p b, (p, b) ∈ as ∧
                bodyF = qualifyExprF F (lowerByteShifts (envRemove (patBoundNames p) env) b) ∧
                world.matchPattern [] hm (qualifyPatF F p) v = .ok (some bs) ∧
                SourceSemantics.selectArm world [] hm v
                  (as.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                  .ok (some (bs, qualifyExprF F b)) := by
          intro as v hm bs bodyF hsel0
          induction as with
          | nil => simp [lowerByteShiftsArms, SourceSemantics.selectArm, pure, Except.pure] at hsel0
          | cons hd tl ih =>
            rcases hd with ⟨p, b⟩
            simp only [lowerByteShiftsArms, List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel0 ⊢
            cases hmp : world.matchPattern [] hm (qualifyPatF F p) v with
            | error _ => simp [hmp] at hsel0
            | ok o =>
              cases o with
              | some bs' =>
                simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel0 ⊢
                obtain ⟨rfl, rfl⟩ := hsel0
                exact ⟨p, b, List.mem_cons_self, rfl, hmp, rfl, rfl⟩
              | none =>
                simp only [hmp] at hsel0 ⊢
                obtain ⟨p', b', hm', hbf, hmp', hs'⟩ := ih hsel0
                exact ⟨p', b', List.mem_cons_of_mem _ hm', hbf, hmp', hs'⟩
        have hsel0 := hsel; rw [map_qualifyArmsF] at hsel0
        obtain ⟨p, b, hmem, rfl, hmp, hselOrig⟩ := hselMap arms _ _ _ _ hsel0
        have hpa := (isSimpleExprArms_iff.mp hs.2) (p, b) hmem
        have hlbA := (literalsBoundedArms_iff.mp hl.2) (p, b) hmem
        have hnames := matchPattern_names_of_simple hpa.1 hmp
        have hsafeB := u32ArmsSafe_mem (hsafe.2 _ _ _ evS) hmem hmp
        obtain ⟨ihBE, _⟩ := lowerByteShifts_sound_and_safe C hpa.2 hlbA
          (constEnvOk_append_remove hce hnames) hsafeB
        have evB := ihBE d r h' evB'
        have hleArm : u32CallCount b ≤ u32CallCountArms arms := by
          clear hsel hsel0 evS evS' evB' evB hmp hselOrig hs hl hsafe hsafeB hpa hlbA hnames ihBE
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [u32CallCountArms]
            rcases List.mem_cons.mp hmem with heq | htl
            · cases heq; omega
            · have := ih htl; omega
        refine .matchValue (evS.mono (depthBump_mono_k (by simp [u32CallCount]))) ?_
          (evB.mono (depthBump_mono_k (by simp [u32CallCount]; omega)))
        rw [map_qualifyArmsF]; exact hselOrig
    · have evS := ihSE d1 vs h1 evS'
      have hsafeArms := hsafe.2 _ vs h1 evS
      have hsz : ∀ a ∈ arms, sizeOf a.2 < sizeOf (Expr.matchValue s arms) := by
        intro ⟨p0, b0⟩ ha
        have hlt := List.sizeOf_lt_of_mem ha
        simp only [Prod.mk.sizeOf_spec, Generic.Expr.matchValue.sizeOf_spec] at hlt ⊢
        omega
      suffices ∀ (as : List (Pat × Expr)),
          (∀ a ∈ as, sizeOf a.2 < sizeOf (Expr.matchValue s arms)) →
          isSimpleExprArms as = true →
          literalsBoundedArms as = true →
          U32ArmsSafe world as locals h1 vs →
          U32ArmsSafe world (lowerByteShiftsArms env as) locals h1 vs from
        this arms hsz hs.2 hl.2 hsafeArms
      intro as
      induction as with
      | nil => intro _ _ _ _; trivial
      | cons hd tl ih =>
        intro hsz' hs' hl' hsafe'
        rcases hd with ⟨p, b⟩
        simp only [isSimpleExprArms, literalsBoundedArms, Bool.and_eq_true] at hs' hl'
        have hmemB : sizeOf b < sizeOf (Expr.matchValue s arms) := hsz' (p, b) List.mem_cons_self
        refine ⟨fun bs hm => ?_, ih (fun a ha => hsz' a (List.mem_cons_of_mem _ ha)) hs'.2 hl'.2 hsafe'.2⟩
        have hnames := matchPattern_names_of_simple hs'.1.1 hm
        exact (lowerByteShifts_sound_and_safe C hs'.1.2 hl'.1
          (constEnvOk_append_remove hce hnames) (hsafe'.1 bs hm)).2
termination_by _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp only [Generic.Expr.matchValue.sizeOf_spec] at hmemB; omega)
    | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem lowerByteShiftsList_sound_and_safe {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) :
    ∀ {env : ConstEnv} {xs : List Expr} {locals : Environment F Nat} {h : Heap F},
      isSimpleExprList xs = true →
      literalsBoundedList xs = true →
      ConstEnvOk env locals →
      U32ArgsSafe world xs locals h →
      (∀ d ws h', EvalArgsN world d [] locals ((lowerByteShiftsList env xs).map (qualifyExprF F)) h ws h' →
        EvalArgsN world (depthBump d dU32 (u32CallCountList xs)) [] locals (xs.map (qualifyExprF F)) h ws h') ∧
      U32ArgsSafe world (lowerByteShiftsList env xs) locals h
  | _, [], _, _, _, _, _, _ => ⟨fun _ _ _ ev => by cases ev; exact .nil, trivial⟩
  | env, a :: tl, locals, h, hs, hl, hce, hsafe => by
    simp only [isSimpleExprList, literalsBoundedList, Bool.and_eq_true] at hs hl
    obtain ⟨ihAE, ihAS⟩ := lowerByteShifts_sound_and_safe C hs.1 hl.1 hce hsafe.1
    refine ⟨fun d ws h' ev => ?_, ⟨ihAS, fun d1 va h1 evA' => ?_⟩⟩
    · simp only [lowerByteShiftsList, List.map_cons] at ev
      cases ev with
      | cons hd rest =>
        have evA := ihAE d _ _ hd
        obtain ⟨ihTE, _⟩ := lowerByteShiftsList_sound_and_safe C hs.2 hl.2 hce (hsafe.2 _ _ _ evA)
        have evT := ihTE d _ h' rest
        exact .cons (evA.mono (depthBump_mono_k (by simp [u32CallCountList])))
          (evT.mono (depthBump_mono_k (by simp [u32CallCountList])))
    · have evA := ihAE d1 va h1 evA'
      exact (lowerByteShiftsList_sound_and_safe C hs.2 hl.2 hce (hsafe.2 _ va h1 evA)).2
termination_by _ xs => sizeOf xs

end

/-- **Phase 2 Whole-Expression Depth-Tracked Backward Simulation (`lowerByteShifts`)**:
for ANY simple, literal-bounded, U32-safe expression `e`, an `EvalExprN` derivation of
`lowerByteShifts env e` lifts to `EvalExprN` of `e` with explicit linear depth bound
`d' ≤ d + lowerByteShiftsOverhead e * dU32`. -/
theorem evalExprN_of_lowerByteShifts {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {env : ConstEnv} {e : Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hs : isSimpleExpr e = true) (hl : literalsBounded e = true)
    (hce : ConstEnvOk env locals)
    (hsafe : U32ExprSafe world e locals h)
    (ev : EvalExprN world d [] locals (qualifyExprF F (lowerByteShifts env e)) h r h') :
    ∃ d', d' ≤ d + lowerByteShiftsOverhead e * dU32 ∧
      EvalExprN world d' [] locals (qualifyExprF F e) h r h' :=
  ⟨depthBump d dU32 (u32CallCount e), depthBump_le_add_mul d dU32 (u32CallCount e),
    (lowerByteShifts_sound_and_safe C hs hl hce hsafe).1 d r h' ev⟩

/-! ### Combined Whole-Expression Backward Simulation (`rewriteExpr` & `rewriteFn`) -/

/-- **Complete Whole-Expression Depth-Tracked Backward Simulation (`rewriteExpr`)**:
composes `evalExprN_of_lowerByteShifts` and `evalExprN_of_fuseExpr` with ZERO `isCleanNoU32`
restriction! Any `EvalExprN` derivation of `rewriteExpr e` lifts to an `EvalExprN` derivation
of `e` at identical result `r` and final heap `h'`, with explicit linear depth bound
`d' ≤ d + rewriteOverhead e * dU32`. -/
theorem evalExprN_of_rewriteExpr {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {bound : List String} {e : Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hs : isSimpleExpr e = true) (hl : literalsBounded e = true)
    (hn : noLetShadow bound e = true)
    (hsafe : U32ExprSafe world e locals h)
    (ev : EvalExprN world d [] locals (qualifyExprF F (rewriteExpr e)) h r h') :
    ∃ d', d' ≤ d + rewriteOverhead e * dU32 ∧
      EvalExprN world d' [] locals (qualifyExprF F e) h r h' := by
  have hceNil : ConstEnvOk (F := F) [] locals := fun _ _ hlu => by cases hlu
  have hsubNil : ∀ x, x ∈ ([] : ConstEnv).map Prod.fst → x ∈ bound := fun _ hx => by cases hx
  obtain ⟨hsF, hlF, _⟩ := fuseExpr_preserves [] bound hs hl hn
  obtain ⟨ihFuseE, ihFuseS⟩ := fuseExpr_sound_and_safe C hs hl hn hsubNil hceNil hsafe
  have evFused : EvalExprN world (depthBump d dU32 (u32CallCount (fuseExpr [] e))) [] locals
      (qualifyExprF F (fuseExpr [] e)) h r h' :=
    (lowerByteShifts_sound_and_safe C hsF hlF hceNil ihFuseS).1 d r h' ev
  have evOrig := ihFuseE _ r h' evFused
  refine ⟨depthBump (depthBump d dU32 (u32CallCount (fuseExpr [] e))) dU32 (u32CallCount e), ?_, evOrig⟩
  rw [depthBump_depthBump, Nat.add_comm]
  exact depthBump_le_add_mul d dU32 (rewriteOverhead e)

/-- Depth-free `EvalExpr` corollary of `evalExprN_of_rewriteExpr`. -/
theorem evalExpr_of_rewriteExpr {world : World F} {dU32 : Nat}
    (C : PeepholeContracts world dU32) {bound : List String} {e : Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hs : isSimpleExpr e = true) (hl : literalsBounded e = true)
    (hn : noLetShadow bound e = true)
    (hsafe : U32ExprSafe world e locals h)
    (ev : EvalExpr world [] locals (qualifyExprF F (rewriteExpr e)) h r h') :
    EvalExpr world [] locals (qualifyExprF F e) h r h' := by
  obtain ⟨d, evN⟩ := EvalExprN.ofEvalExpr ev
  obtain ⟨_, _, evOrig⟩ := evalExprN_of_rewriteExpr C hs hl hn hsafe evN
  exact evOrig.toEvalExpr

/-- Function-level backward inversion for any `WorldHasFn` bound to `rewriteExpr body`. -/
theorem evalFnN_of_rewriteFn {world : World F} {dU32 d : Nat}
    (C : PeepholeContracts world dU32) {name : String} {paramNames : List String} {body : Expr}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hwf : WorldHasFn world name paramNames (qualifyExprF F (rewriteExpr body)))
    (hs : isSimpleExpr body = true) (hl : literalsBounded body = true)
    (hn : noLetShadow paramNames body = true)
    (hsafe : args.length = paramNames.length → U32ExprSafe world body (paramNames.zip args) h)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    ∃ d', d' ≤ d + rewriteOverhead body * dU32 ∧
      EvalExprN world d' [] (paramNames.zip args) (qualifyExprF F body) h r h' := by
  have hplain : isPlainExpr (qualifyExprF F (rewriteExpr body)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF, isPlainExpr_rewriteExpr]
    exact isPlainExpr_of_isSimpleExpr hs
  obtain ⟨hlen, evRew⟩ := evalFnN_plain_inv hwf hplain ev
  exact ⟨hlen, evalExprN_of_rewriteExpr C hs hl hn (hsafe hlen) evRew⟩

end PeepholeSound

end WholeExprBackward

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.Peephole.evalExprN_of_tryDropDeadConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_of_tryDropDeadConst

/-- info: 'IxCC.AiurBackend.Peephole.evalExprN_of_fuseExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_of_fuseExpr

/-- info: 'IxCC.AiurBackend.Peephole.evalExprN_of_lowerByteShifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_of_lowerByteShifts

/-- info: 'IxCC.AiurBackend.Peephole.evalExprN_of_rewriteExpr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_of_rewriteExpr

end IxCC.AiurBackend.Peephole
