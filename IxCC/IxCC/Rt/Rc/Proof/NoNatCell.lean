import IxCC.Own.Semantics
import IxCC.Own.Proof.Heap

/-! # No natural's cell in the counted heap (lane N, R-2b-1)

The big-`Nat` mode's machine never creates a natural's leaf cell until R-3: where the model
(`Own.Plain.evalPrim`, `placeNat`) places a cell for a `Nat` result at or above `Own.natCellMin`,
the lowered primitive stops with `natOverflow`, a target resource failure, which every simulation
admits (`Sem.Result.Refines.resource`: any source result is refined by a target resource failure);
and nothing else creates one (`toLimbs`/`ofLimbs` are refused by the shape check until R-3). So the
heap of every state the machine reaches holds no natural's cell. `NoNatCell` says so; in the default
mode it is trivial (`noNatCell_default`).

On such a heap every reader that the big mode changes reads as the default mode does: a value read
as a natural is a literal (`NoNatCell.natIn_lit`, `NoNatCell.asNat_val`), which is what the
runtime's untagging of an index or a count relies on. -/

set_option autoImplicit false
namespace IxCC.Own

variable {nc : Bool}

/-- **No live cell of the heap is a natural's leaf cell**, read in the heap's own mode. -/
def NoNatCell (H : Heap nc) : Prop :=
  ∀ location refs mode body, H.cell? location = some (.live refs mode body) →
    natCellAt nc mode body = none

/-- In the default mode no cell is a natural's. -/
theorem noNatCell_default (H : Heap) : NoNatCell H := fun _ _ _ _ _ => rfl

/-- The empty heap holds no natural's cell. -/
theorem noNatCell_empty : NoNatCell ({} : Heap nc) := by
  intro l rc m b h
  simp [Heap.cell?] at h

/-- On a heap with no natural's cell, a value read as a natural is a literal. -/
theorem NoNatCell.natIn_lit {H : Heap nc} (hno : NoNatCell H) {v : RVal} {n : Nat}
    (h : v.natIn H = some n) : v = .lit (.nat n) := by
  cases v with
  | lit l =>
    cases l with
    | nat m => simp only [RVal.natIn, Option.some.injEq] at h; subst h; rfl
    | str _ => simp [RVal.natIn] at h
  | loc ℓ =>
    rw [RVal.natIn_loc] at h
    cases hc : H.cell? ℓ with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | dead => simp [hc] at h
      | live r m b => simp only [hc, hno ℓ r m b hc] at h; cases h
  | ctor0 _ => simp [RVal.natIn] at h
  | erased => simp [RVal.natIn] at h

/-- On a heap with no natural's cell, a pending value read as a natural is a literal. -/
theorem NoNatCell.asNat_val {H : Heap nc} (hno : NoNatCell H) {v : RVal} {n : Nat}
    (h : PVal.asNat H (.val v) = some n) : v = .lit (.nat n) := by
  rw [PVal.asNat_val] at h
  exact hno.natIn_lit h

/-! ## The default reading of a heap with no natural's cell

`Heap.toDefault H` is `H`'s cells read in the default mode. On a heap with no natural's cell every
reader the big mode changes (`toFir`, `RVal.asCtor`, `RVal.natIn`, `RVal.asArr`) reads as the
default mode does, so a fact the default mode's lemmas give about `H.toDefault` is a fact about
`H`. -/

/-- A heap's cells, read in the default mode. -/
def Heap.toDefault (H : Heap nc) : Heap := ⟨H.cells⟩

@[simp] theorem Heap.toDefault_cell? (H : Heap nc) (ℓ : Nat) : H.toDefault.cell? ℓ = H.cell? ℓ := rfl

@[simp] theorem Heap.toDefault_size (H : Heap nc) : H.toDefault.size = H.size := rfl

/-- A heap of the default mode is its own default reading. -/
theorem Heap.toDefault_self (H : Heap) : H.toDefault = H := rfl

/-- Every heap's default reading has no natural's cell. -/
theorem noNatCell_toDefault (H : Heap nc) : NoNatCell H.toDefault := noNatCell_default _

theorem NoNatCell.toFir_toFirList {H : Heap nc} (hno : NoNatCell H) (fuel : Nat) :
    (∀ v, toFir H fuel v = toFir H.toDefault fuel v) ∧
      (∀ vs, toFirList H fuel vs = toFirList H.toDefault fuel vs) := by
  have lists : ∀ fuel, (∀ v, toFir H fuel v = toFir H.toDefault fuel v) →
      ∀ vs, toFirList H fuel vs = toFirList H.toDefault fuel vs := by
    intro fuel each vs
    induction vs with
    | nil => simp [toFirList]
    | cons v vs ih => simp only [toFirList, each v, ih]
  induction fuel with
  | zero =>
    refine ⟨fun v => ?_, lists 0 (fun v => ?_)⟩ <;>
    cases v <;> cases nc <;> simp [toFir]
  | succ fuel ih =>
    have each : ∀ v, toFir H (fuel + 1) v = toFir H.toDefault (fuel + 1) v := by
      intro v
      cases v with
      | loc ℓ =>
        rw [toFir_succ_loc, toFir_succ_loc, Heap.toDefault_cell?]
        cases hc : H.cell? ℓ with
        | none => rfl
        | some c =>
          cases c with
          | dead => rfl
          | live r m b =>
            simp only [hno ℓ r m b hc, natCellAt_false, (lists fuel ih.1) b.fields]
      | lit _ | ctor0 _ | erased => cases nc <;> simp [toFir]
    exact ⟨each, lists (fuel + 1) each⟩

/-- On a heap with no natural's cell, `toFir` is the default reading's. -/
theorem NoNatCell.toFir_eq {H : Heap nc} (hno : NoNatCell H) (fuel : Nat) (v : RVal) :
    toFir H fuel v = toFir H.toDefault fuel v :=
  (hno.toFir_toFirList fuel).1 v

/-- On a heap with no natural's cell, a denotation is the default reading's. -/
theorem NoNatCell.den_iff {H : Heap nc} (hno : NoNatCell H) {v : RVal} {w : Fir.Val} :
    Proof.Den H v w ↔ Proof.Den H.toDefault v w := by
  unfold Proof.Den Heap.value?
  rw [hno.toFir_eq, Heap.toDefault_size]

/-- On a heap with no natural's cell, a list of denotations is the default reading's. -/
theorem NoNatCell.dens_iff {H : Heap nc} (hno : NoNatCell H) {vs : List RVal} {ws : List Fir.Val} :
    Sem.Forall2 (Proof.Den H) vs ws ↔ Sem.Forall2 (Proof.Den H.toDefault) vs ws :=
  ⟨fun h => h.mono (fun _ _ d => hno.den_iff.mp d), fun h => h.mono (fun _ _ d => hno.den_iff.mpr d)⟩

/-- On a heap with no natural's cell, a value as a natural is the default reading's. -/
theorem NoNatCell.natIn_eq {H : Heap nc} (hno : NoNatCell H) (v : RVal) :
    v.natIn H = v.natIn H.toDefault := by
  cases v with
  | loc ℓ =>
    rw [RVal.natIn_loc, RVal.natIn_loc, Heap.toDefault_cell?]
    cases hc : H.cell? ℓ with
    | none => rfl
    | some c =>
      cases c with
      | dead => rfl
      | live r m b => simp only [hno ℓ r m b hc, natCellAt_false]
  | lit l => cases l <;> cases nc <;> simp [RVal.natIn]
  | ctor0 _ | erased => cases nc <;> simp [RVal.natIn]

/-- On a heap with no natural's cell, a value as a constructor is the default reading's. -/
theorem NoNatCell.asCtor_eq {H : Heap nc} (hno : NoNatCell H) (K : Lam.Known) (v : RVal) :
    RVal.asCtor K H v = RVal.asCtor K H.toDefault v := by
  cases v with
  | loc ℓ =>
    rw [RVal.asCtor_loc, RVal.asCtor_loc, Heap.toDefault_cell?]
    cases hc : H.cell? ℓ with
    | none => rfl
    | some c =>
      cases c with
      | dead => rfl
      | live r m b => simp only [hno ℓ r m b hc, natCellAt_false]
  | lit _ | ctor0 _ | erased => exact Proof.asCtor_imm K H H.toDefault (fun l h => by cases h)

/-- On a heap with no natural's cell, a value as an array is the default reading's. -/
theorem NoNatCell.asArr_eq {H : Heap nc} (hno : NoNatCell H) (v : RVal) :
    RVal.asArr H v = RVal.asArr H.toDefault v := by
  cases v with
  | loc ℓ =>
    rw [RVal.asArr_loc, RVal.asArr_loc, Heap.toDefault_cell?]
    cases hc : H.cell? ℓ with
    | none => rfl
    | some c =>
      cases c with
      | dead => rfl
      | live r m b => simp only [hno ℓ r m b hc, natCellAt_false]
  | lit _ | ctor0 _ | erased => cases nc <;> rfl

/-! ## Why a natural operand is an immediate (the hook for test elision)

In the big mode a natural operand may be a natural's cell, so the lowering at `true` will test its
tag before untagging it, unless a checked fact says it is an immediate. `ImmFact H v` is what either
gives the simulation: the operand's Own value, read as a natural, is a literal (its tagged word is
then the immediate `2n + 1`, below `2^63` by the representation relation). Its sources:
* `ImmChecked nc`, a checked reason to omit the test. Its only instance today is the default mode
  (`ImmChecked.default`: no cell is a natural's). Later: a shape bound `≤ natLt 2^63` from the
  checked shape certificate, and provenance from a tag-tested primitive, both recomputed by the
  replay.
* `NoNatCell H`, the dynamic invariant of R-2b-1 (the machine creates no natural's cell): under it
  every tag test passes. -/

/-- An operand's Own value, read as a natural, is a literal. -/
def ImmFact (H : Heap nc) (v : RVal) : Prop := ∀ n, v.natIn H = some n → v = .lit (.nat n)

/-- A checked reason that no natural operand needs a tag test. Today's only reason is the default
mode. -/
inductive ImmChecked : Bool → Prop
  | default : ImmChecked false

/-- With no natural's cell every operand is an immediate when read as a natural. -/
theorem NoNatCell.immFact {H : Heap nc} (hno : NoNatCell H) (v : RVal) : ImmFact H v :=
  fun _ h => hno.natIn_lit h

/-- A checked reason gives the fact on every heap of its mode. -/
theorem ImmChecked.immFact {H : Heap nc} (hc : ImmChecked nc) (v : RVal) : ImmFact H v := by
  cases hc
  exact (noNatCell_default H).immFact v

/-- **An operand of a natural primitive is an immediate**: either the lowering tested its tag,
which passes under the invariant, or a checked fact says so. -/
theorem immFact_of {H : Heap nc} (h : ImmChecked nc ∨ NoNatCell H) (v : RVal) : ImmFact H v :=
  h.elim (fun hc => hc.immFact v) (fun hno => hno.immFact v)

end IxCC.Own
