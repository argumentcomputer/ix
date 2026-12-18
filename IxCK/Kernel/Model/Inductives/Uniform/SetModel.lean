module

public import IxCK.Kernel.SetTheory.Derive.LfpTuple
public import IxCK.Kernel.Model.Inductives.Uniform.Access
public import IxCK.Kernel.Model.Inductives.Uniform.HoleClose
public import IxCK.Kernel.Model.Inductives.Uniform.GraphRec
public import IxCK.Kernel.Model.Inductives.Uniform.UnionRec
public import IxCK.Kernel.Model.Inductives.Uniform.NestRec
public import IxCK.Kernel.Model.Inductives.Uniform.NestRecCls
public import IxCK.Kernel.Model.Inductives.Uniform.Recursor
public import IxCK.Kernel.SetModel.TaggedSum

@[expose] public section

/-!
# Uniform inductive set model and `lfpFam` ↔ `lfpTuple` bijection

Re-exports the complete bare-`SetTheory` fixpoint, accessibility, and recursion
layer (`LfpTuple`, `Access`, `HoleClose`, `GraphRec`, `UnionRec`, `NestRec`,
`NestRecCls`, `Recursor`) and proves the **tagged-sum bijection**
`app_lfpFamSet_tagged_eq_lfpTuple`:

Every `k`-member tuple fixpoint `lfpTuple w k Is Φ` is set-theoretically
identical to a single-family fixpoint `lfpFamSet w I_joint F_joint` over the
tagged disjoint union `I_joint = sumSet u (fun m => if m < k then Is m else ∅)`.

Consequence for `IxCK`: uniform mutual/nested inductive type formers can be
spelled directly in the existing `AnnotTerm` alphabet using `BConst.lfpFam`,
`BConst.psigma`, and `caseAVAt` — requiring **zero** changes to `Term.BConst`,
`AnnotTerm`, `SetModel.Value`, or `EnvModelM`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower (natFibre natFibre_vnat natFibre_of_mem sumSet inj
  inj_mem sumSet_elim sfst_inj ssnd_inj)

universe u

variable {V : Type u} [SetTheory V]

/-! ## Tagged-sum bijection between `lfpFamSet` and `lfpTuple` -/

section TaggedBijection

variable (w k uI : Nat) (Is : Nat → V)

/-- Truncated index family: `Is m` for `m < k`, `∅` for `m ≥ k`. -/
noncomputable def truncIdx (k : Nat) (Is : Nat → V) (m : Nat) : V :=
  if m < k then Is m else empty

/-- The tagged disjoint-union index set at positive level `uI ≠ 0`:
`Σ (m : Nat), if m < k then Is m else ∅`. -/
noncomputable def jointIdxSet (uI k : Nat) (Is : Nat → V) : V :=
  sumSet uI (truncIdx k Is)

/-- Unpack a single family over `jointIdxSet` into a `k`-tuple of families. -/
noncomputable def unpackJoint (Is : Nat → V) (G : V) : Nat → V :=
  fun m => graph (fun t => app G (inj m t)) (Is m)

open Classical in
/-- Pack a `k`-tuple of families into a single family over `jointIdxSet`. -/
noncomputable def packJoint (uI k : Nat) (Is : Nat → V) (X : Nat → V) : V :=
  graph (fun p =>
    if h : ∃ m, m < k ∧ sfst p = vnat m then
      app (X (Classical.choose h)) (ssnd p)
    else empty) (jointIdxSet uI k Is)

/-- The single-family operator over `jointIdxSet` corresponding to a tuple
operator `Φ`. -/
noncomputable def jointOp (w uI k : Nat) (Is : Nat → V) (Φ : (Nat → V) → Nat → V) : V :=
  graph (fun G => packJoint uI k Is (Φ (unpackJoint Is G)))
    (famSpace w (jointIdxSet uI k Is))

variable {w k uI Is}

theorem inj_mem_jointIdxSet (hu : uI ≠ 0) {m : Nat} (hm : m < k) {t : V} (ht : t ∈ˢ Is m) :
    inj m t ∈ˢ jointIdxSet uI k Is := by
  unfold jointIdxSet
  refine inj_mem hu ?_
  unfold truncIdx
  rw [if_pos hm]
  exact ht

theorem jointIdxSet_elim (hu : uI ≠ 0) {p : V} (hp : p ∈ˢ jointIdxSet uI k Is) :
    ∃ m t, m < k ∧ t ∈ˢ Is m ∧ p = inj m t := by
  obtain ⟨m, t, ht, rfl⟩ := sumSet_elim hu hp
  unfold truncIdx at ht
  by_cases hm : m < k
  · rw [if_pos hm] at ht
    exact ⟨m, t, hm, ht, rfl⟩
  · rw [if_neg hm] at ht
    exact absurd ht (not_mem_empty _)

theorem unpackJoint_mem (hu : uI ≠ 0) {G : V} (hG : G ∈ˢ famSpace w (jointIdxSet uI k Is)) :
    InTupleSpace w k Is (unpackJoint Is G) := by
  intro m hm
  refine graph_mem_famSpace fun t ht => ?_
  exact famSpace_app hG (inj_mem_jointIdxSet hu hm ht)

theorem app_unpackJoint {G : V} {m : Nat} {t : V} (ht : t ∈ˢ Is m) :
    app (unpackJoint Is G m) t = app G (inj m t) :=
  app_graph ht

theorem app_packJoint_inj (hu : uI ≠ 0) {X : Nat → V} {m : Nat} (hm : m < k) {t : V}
    (ht : t ∈ˢ Is m) :
    app (packJoint uI k Is X) (inj m t) = app (X m) t := by
  unfold packJoint
  rw [app_graph (inj_mem_jointIdxSet hu hm ht)]
  have hex : ∃ m', m' < k ∧ sfst (inj m t) = vnat m' := ⟨m, hm, sfst_inj m t⟩
  rw [dif_pos hex]
  have hm' : Classical.choose hex = m :=
    (vnat_inj ((sfst_inj m t).symm.trans (Classical.choose_spec hex).2)).symm
  rw [hm', ssnd_inj]

theorem packJoint_mem (hu : uI ≠ 0) {X : Nat → V} (hX : InTupleSpace w k Is X) :
    packJoint uI k Is X ∈ˢ famSpace w (jointIdxSet uI k Is) := by
  refine graph_mem_famSpace fun p hp => ?_
  obtain ⟨m, t, hm, ht, rfl⟩ := jointIdxSet_elim hu hp
  have heq : app (packJoint uI k Is X) (inj m t) = app (X m) t := app_packJoint_inj hu hm ht
  unfold packJoint at heq
  rw [app_graph (inj_mem_jointIdxSet hu hm ht)] at heq
  rw [heq]
  exact famSpace_app (hX m hm) ht

theorem packJoint_unpackJoint (hu : uI ≠ 0) {G : V}
    (hG : G ∈ˢ famSpace w (jointIdxSet uI k Is)) :
    packJoint uI k Is (unpackJoint Is G) = G := by
  refine famSpace_ext (packJoint_mem hu (unpackJoint_mem hu hG)) hG fun p hp => ?_
  obtain ⟨m, t, hm, ht, rfl⟩ := jointIdxSet_elim hu hp
  rw [app_packJoint_inj hu hm ht, app_unpackJoint ht]

theorem unpackJoint_packJoint (hu : uI ≠ 0) {X : Nat → V} (hX : InTupleSpace w k Is X)
    {m : Nat} (hm : m < k) :
    unpackJoint Is (packJoint uI k Is X) m = X m := by
  refine famSpace_ext (unpackJoint_mem hu (packJoint_mem hu hX) m hm) (hX m hm) fun t ht => ?_
  rw [app_unpackJoint ht, app_packJoint_inj hu hm ht]

/-- Closedness correspondence for any joint operator `F` whose action on `G`
matches `Φ (unpackJoint Is G)` on every component `m < k`. -/
theorem isClosedFam_iff_isClosedTuple (hu : uI ≠ 0) {Φ : (Nat → V) → Nat → V} {F : V}
    (hF : ∀ G, G ∈ˢ famSpace w (jointIdxSet uI k Is) → ∀ m, m < k → ∀ t, t ∈ˢ Is m →
      app (app F G) (inj m t) = app (Φ (unpackJoint Is G) m) t)
    (hΦext : ∀ X Y, InTupleSpace w k Is X → InTupleSpace w k Is Y →
      (∀ m, m < k → X m = Y m) → ∀ m, m < k → Φ X m = Φ Y m) :
    (∀ G, IsClosedFam w (jointIdxSet uI k Is) F G →
      IsClosedTuple w k Is Φ (unpackJoint Is G)) ∧
    (∀ X, IsClosedTuple w k Is Φ X →
      IsClosedFam w (jointIdxSet uI k Is) F (packJoint uI k Is X)) := by
  constructor
  · rintro G ⟨hG, hle⟩
    refine ⟨unpackJoint_mem hu hG, fun m hm t ht x hx => ?_⟩
    rw [app_unpackJoint ht]
    refine hle (inj m t) (inj_mem_jointIdxSet hu hm ht) x ?_
    rwa [hF G hG m hm t ht]
  · rintro X ⟨hX, hle⟩
    have hP := packJoint_mem hu hX
    refine ⟨hP, fun p hp x hx => ?_⟩
    obtain ⟨m, t, hm, ht, rfl⟩ := jointIdxSet_elim hu hp
    rw [app_packJoint_inj hu hm ht]
    rw [hF _ hP m hm t ht] at hx
    have hΦeq := hΦext _ _ (unpackJoint_mem hu hP) hX (fun c hc => unpackJoint_packJoint hu hX hc) m hm
    rw [hΦeq] at hx
    exact hle m hm t ht x hx

/-- **The tagged-sum bijection theorem**: any single-family `lfpFamSet` over
`jointIdxSet` whose operator `F` agrees fibrewise with `Φ ∘ unpackJoint` has the
EXACT same fibres as `lfpTuple w k Is Φ`. -/
theorem app_lfpFamSet_tagged_eq_lfpTuple (hu : uI ≠ 0) {Φ : (Nat → V) → Nat → V} {F : V}
    (hF : ∀ G, G ∈ˢ famSpace w (jointIdxSet uI k Is) → ∀ m, m < k → ∀ t, t ∈ˢ Is m →
      app (app F G) (inj m t) = app (Φ (unpackJoint Is G) m) t)
    (hΦext : ∀ X Y, InTupleSpace w k Is X → InTupleSpace w k Is Y →
      (∀ m, m < k → X m = Y m) → ∀ m, m < k → Φ X m = Φ Y m)
    {m : Nat} (hm : m < k) {t : V} (ht : t ∈ˢ Is m) :
    app (lfpFamSet w (jointIdxSet uI k Is) F) (inj m t) = app (lfpTuple w k Is Φ m) t := by
  have ⟨hGtoX, hXtoG⟩ := isClosedFam_iff_isClosedTuple hu hF hΦext
  have hexIff : (∃ L, IsClosedFam w (jointIdxSet uI k Is) F L) ↔
      (∃ L, IsClosedTuple w k Is Φ L) :=
    ⟨fun ⟨G, hG⟩ => ⟨unpackJoint Is G, hGtoX G hG⟩,
     fun ⟨X, hX⟩ => ⟨packJoint uI k Is X, hXtoG X hX⟩⟩
  by_cases h : ∃ L, IsClosedTuple w k Is Φ L
  · have h' := hexIff.mpr h
    apply SetTheory.ext
    intro x
    rw [mem_app_lfpFamSet h' (inj_mem_jointIdxSet hu hm ht), mem_app_lfpTuple h ht]
    constructor
    · intro hx X hX
      have := hx (packJoint uI k Is X) (hXtoG X hX)
      rwa [app_packJoint_inj hu hm ht] at this
    · intro hx G hG
      have := hx (unpackJoint Is G) (hGtoX G hG)
      rwa [app_unpackJoint ht] at this
  · have h' : ¬ ∃ L, IsClosedFam w (jointIdxSet uI k Is) F L := fun h1 => h (hexIff.mp h1)
    rw [lfpFamSet_of_not h', lfpTuple_of_not h, app_graph (inj_mem_jointIdxSet hu hm ht),
      app_graph ht]

/-- Specialization to the canonical `jointOp`. -/
theorem app_lfpFamSet_jointOp_eq_lfpTuple (hu : uI ≠ 0) {Φ : (Nat → V) → Nat → V}
    (hΦext : ∀ X Y, InTupleSpace w k Is X → InTupleSpace w k Is Y →
      (∀ m, m < k → X m = Y m) → ∀ m, m < k → Φ X m = Φ Y m)
    {m : Nat} (hm : m < k) {t : V} (ht : t ∈ˢ Is m) :
    app (lfpFamSet w (jointIdxSet uI k Is) (jointOp w uI k Is Φ)) (inj m t) =
      app (lfpTuple w k Is Φ m) t := by
  refine app_lfpFamSet_tagged_eq_lfpTuple hu (fun G hG c hc i hi => ?_) hΦext hm ht
  unfold jointOp
  rw [app_graph hG, app_packJoint_inj hu hc hi]

end TaggedBijection

end Ix.Kernel.Model.Uniform
