import IxCCAiur.Lower
import Aiur.Generic.LawfulBEq
import Aiur.Library.U32.Correctness

/-! # `UInt32` Algebraic Peephole Fusion Definitions & Plainness (`IxCCAiur.PeepholeDefs`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Peephole

open Aiur Aiur.Generic Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn callE vE litE letE qualified isPlainExpr isPlainList isPlainArms)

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


end IxCC.AiurBackend.Peephole
