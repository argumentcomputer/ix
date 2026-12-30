import IxCC.Src.Table.Check
import IxCC.Lam.Syntax

/-! # The `Nat` library's entries, identified by their stored statements (`IxCC.Src.Table.NatEntry`)

A constant `c` is the library entry of a `Nat` primitive `op` when the program holds a safe,
level-monomorphic theorem whose statement is, term for term (`Term.eqv`), the canonical equation
of `op` at `c` (`natEntryEqnType`):

* `natAdd` … `natShr`: `∀ a b : Nat, @Eq.{1} Nat (c a b) (P a b)`, with `P` the pinned `Nat.add` …
  `Nat.shiftRight`;
* `natBeq`, `natBle`: `∀ a b : Nat, @Eq.{1} Bool (c a b) (P a b)`;
* `natBlt`: `∀ a b : Nat, @Eq.{1} Bool (c a b) (Nat.ble (Nat.succ a) b)`, the meaning
  `Lam.Prim.sem .natBlt` gives;
* `natPred`: `∀ a : Nat, @Eq.{1} Nat (c a) (Nat.pred a)`.

Names are never consulted: every constant the statement mentions other than `c` is resolved
through the program's pins, and `checkAxiomClosure` walks the theorem's proof. -/

set_option autoImplicit false

namespace IxCC.Src.Table

open IxCC.Ixon

/-- The primitives whose slow path is a library entry, each with a canonical equation. -/
def natEntryOps : List Lam.Prim :=
  [.natAdd, .natSub, .natMul, .natDiv, .natMod, .natPow, .natGcd, .natBeq, .natBle, .natLand,
   .natLor, .natXor, .natShl, .natShr, .natPred, .natBlt]

/-- The pinned primitive at the head of `op`'s canonical right side (`Nat.ble` for `natBlt`). -/
def natEntryPrimOp? : Lam.Prim → Option PrimOp
  | .natAdd => some .add | .natSub => some .sub | .natMul => some .mul | .natDiv => some .div
  | .natMod => some .mod | .natPow => some .pow | .natGcd => some .gcd | .natBeq => some .beq
  | .natBle => some .ble | .natLand => some .land | .natLor => some .lor | .natXor => some .xor
  | .natShl => some .shiftLeft | .natShr => some .shiftRight | .natPred => some .pred
  | .natBlt => some .ble
  | .word .. | .arr _ => none

/-- Whether `op`'s result is a `Bool`. -/
def natEntryBool : Lam.Prim → Bool
  | .natBeq | .natBle | .natBlt => true
  | _ => false

private def appE (f a : Term) : Term := .app f a .strict .rel
private def app2E (f a b : Term) : Term := appE (appE f a) b

/-- The type of `op`'s result: the pinned `Nat` or `Bool`. -/
def natEntryResultType (p : Program) (op : Lam.Prim) : Option Term := do
  if natEntryBool op then pure (.const (← p.known.bool) []) else pure (.const (← p.known.nat) [])

/-- The type an entry of `op` must be stored with: `Nat → Nat → R`, or `Nat → Nat` for
`natPred`. -/
def natEntryFnType (p : Program) (op : Lam.Prim) : Option Term := do
  let _ ← natEntryPrimOp? op
  let natT : Term := .const (← p.known.nat) []
  let resT ← natEntryResultType p op
  if op == .natPred then pure (.pi {} natT resT) else pure (.pi {} natT (.pi {} natT resT))

/-- **The canonical equation of `op` at the constant `c`** (module note), over the program's
pinned `Nat`, `Bool`, `Eq`, `Nat.succ` and primitive constants; `none` for an operation that has
none or a pin the program does not hold. -/
def natEntryEqnType (p : Program) (op : Lam.Prim) (c : CId) : Option Term := do
  let natT : Term := .const (← p.known.nat) []
  let eqC ← p.known.eq
  let resT ← natEntryResultType p op
  let primC ← (p.known.pins.prim? (← natEntryPrimOp? op)).bind fun n =>
    p.lookup (Pinned.addrOfNat n)
  let eqn := fun (lhs rhs : Term) => app2E (appE (.const eqC [.succ .zero]) resT) lhs rhs
  let cT : Term := .const c []
  let pT : Term := .const primC []
  match op with
  | .natPred => pure (.pi {} natT (eqn (appE cT (.var 0)) (appE pT (.var 0))))
  | .natBlt =>
    let succT : Term := .const (← p.known.natSucc) []
    pure (.pi {} natT (.pi {} natT
      (eqn (app2E cT (.var 1) (.var 0)) (app2E pT (appE succT (.var 1)) (.var 0)))))
  | _ =>
    pure (.pi {} natT (.pi {} natT
      (eqn (app2E cT (.var 1) (.var 0)) (app2E pT (.var 1) (.var 0)))))

/-- **Check that `c` is the library entry of `op`, justified by the theorem `thm`**:
`c` is a safe level-monomorphic definition (not opaque, partial or unsafe) of type
`natEntryFnType`; `thm` is a safe level-monomorphic theorem read with its proof, within the node
budget, whose statement is `natEntryEqnType p op c`; and the axiom closure of `thm` is standard
(`checkAxiomClosure`). -/
def checkNatEntry (p : Program) (op : Lam.Prim) (c thm : CId) : Except String Unit := do
  let some expected := natEntryEqnType p op c
    | throw s!"natlib: {op.name}: the program lacks a pinned constant of the canonical equation"
  let some fnTy := natEntryFnType p op
    | throw s!"natlib: {op.name}: the program lacks a pinned constant of the entry's type"
  let some (.defn .defn .safe 0 cty _) := p.decl? c
    | throw s!"natlib: {op.name}: the entry is not a safe level-monomorphic definition"
  unless cty.nodesLe maxTermNodes && cty.eqv fnTy do
    throw s!"natlib: {op.name}: the entry does not have the primitive's type"
  let some (.thm .safe 0 ty _) := p.decl? thm
    | throw s!"natlib: {op.name}: the equation is not a safe level-monomorphic theorem"
  if p.byStatement.contains thm then
    throw s!"natlib: {op.name}: the equation was read by its statement without its proof"
  unless ty.nodesLe maxTermNodes do
    throw s!"natlib: {op.name}: the equation exceeds the node budget"
  unless ty.eqv expected do
    throw s!"natlib: {op.name}: the theorem does not state the entry's canonical equation"
  checkAxiomClosure p thm

/-- `checkNatEntry` threading a per-program `RefsCache` across `checkAxiomClosureC`. -/
def checkNatEntryC (p : Program) (cache : RefsCache) (op : Lam.Prim) (c thm : CId) :
    Except String Unit × RefsCache :=
  match natEntryEqnType p op c with
  | none => (.error s!"natlib: {op.name}: the program lacks a pinned constant of the canonical equation", cache)
  | some expected =>
    match natEntryFnType p op with
    | none => (.error s!"natlib: {op.name}: the program lacks a pinned constant of the entry's type", cache)
    | some fnTy =>
      match p.decl? c with
      | some (.defn .defn .safe 0 cty _) =>
        if !(cty.nodesLe maxTermNodes && cty.eqv fnTy) then
          (.error s!"natlib: {op.name}: the entry does not have the primitive's type", cache)
        else
          match p.decl? thm with
          | some (.thm .safe 0 ty _) =>
            if p.byStatement.contains thm then
              (.error s!"natlib: {op.name}: the equation was read by its statement without its proof", cache)
            else if !ty.nodesLe maxTermNodes then
              (.error s!"natlib: {op.name}: the equation exceeds the node budget", cache)
            else if !ty.eqv expected then
              (.error s!"natlib: {op.name}: the theorem does not state the entry's canonical equation", cache)
            else
              checkAxiomClosureC p cache thm
          | _ => (.error s!"natlib: {op.name}: the equation is not a safe level-monomorphic theorem", cache)
      | _ => (.error s!"natlib: {op.name}: the entry is not a safe level-monomorphic definition", cache)

theorem checkNatEntryC_eq (p : Program) (cache : RefsCache) (op : Lam.Prim) (c thm : CId)
    (hcache : RefsCacheOk p cache) :
    (checkNatEntryC p cache op c thm).1 = checkNatEntry p op c thm ∧
      RefsCacheOk p (checkNatEntryC p cache op c thm).2 := by
  unfold checkNatEntryC checkNatEntry
  cases natEntryEqnType p op c with
  | none => exact ⟨rfl, hcache⟩
  | some expected =>
    cases natEntryFnType p op with
    | none => exact ⟨rfl, hcache⟩
    | some fnTy =>
      cases p.decl? c with
      | none => exact ⟨rfl, hcache⟩
      | some dc =>
        cases dc with
        | defn k saf lv cty _ =>
          cases k <;> cases saf <;> cases lv <;> try exact ⟨rfl, hcache⟩
          simp only
          cases (cty.nodesLe maxTermNodes && cty.eqv fnTy) with
          | false => simp [hcache, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases p.decl? thm with
            | none => exact ⟨rfl, hcache⟩
            | some dt =>
              cases dt with
              | thm saf2 lv2 ty _ =>
                cases saf2 <;> cases lv2 <;> try exact ⟨rfl, hcache⟩
                simp only
                cases p.byStatement.contains thm with
                | true => simp [hcache, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases ty.nodesLe maxTermNodes with
                  | false => simp [hcache, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases ty.eqv expected with
                    | false => simp [hcache, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact checkAxiomClosureC_eq p cache thm hcache
              | _ => exact ⟨rfl, hcache⟩
        | _ => exact ⟨rfl, hcache⟩

/-- The operation whose canonical equation at `c` the theorem `thm` states, if any (the first
in `natEntryOps`; the statements of two operations never coincide). -/
def natEntryOp? (p : Program) (c thm : CId) : Option Lam.Prim :=
  match p.decl? thm with
  | some (.thm _ _ ty _) =>
    natEntryOps.find? fun op =>
      (natEntryEqnType p op c).any fun e => ty.nodesLe maxTermNodes && ty.eqv e
  | _ => none

end IxCC.Src.Table
