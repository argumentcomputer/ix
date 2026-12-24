import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Cardinal
import IxCK.Kernel.SetTheory.Core
import IxCK.Kernel.SetTheory.FiniteChain

/-!
# A concrete model of the set-theory interface

A strictly increasing countable sequence of inaccessible cardinals gives
`Ix.Kernel.SetTheory ZFSet.{u}`, the interface of the certified checker's
theorems, with `univChain n := V_ (κ n).ord`.
Mathlib supplies the set operations, including images of arbitrary Lean
functions via `Classical.allZFSetDefinable`. The proof below establishes
Tarski's universe clauses for each inaccessible stage of the von Neumann
hierarchy and assembles the instance.

This separate package is the only part of the construction that imports
Mathlib. `Audit.lean` checks the model-existence theorem's full dependency
graph against Lean's `propext`, `Classical.choice`, and `Quot.sound` axioms.
The inaccessible-cardinal assumption remains a theorem hypothesis.
-/

universe u

open Cardinal Order ZFSet

namespace IxSetTheoryModel

/-- A strictly increasing countable sequence of strongly inaccessible
cardinals. This remains an explicit hypothesis; this package does not assert
the existence of inaccessible cardinals. -/
def OmegaInaccessibles : Prop :=
  ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible

/-! ### `V_ κ` is a Grothendieck universe in Tarski's form, for `κ` inaccessible -/

variable {κ : Cardinal.{u}}

/-- A subset of `V_ κ.ord` of cardinality `< κ` has rank `< κ.ord`:
regularity of `κ` bounds the least strict upper bound of `< κ` many
ordinals below `κ.ord`. -/
theorem rank_lt_ord_of_card_lt (hκ : κ.IsRegular) {y : ZFSet.{u}}
    (hy : y ⊆ V_ κ.ord) (hc : y.card < κ) : y.rank < κ.ord := by
  let e : y ≃ Shrink.{u} y := equivShrink _
  let f : Shrink.{u} y → Ordinal.{u} := fun z => rank (e.symm z).1
  have hlt : ⨆ z, f z + 1 < κ.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof (by rwa [hκ.cof_ord]) fun z =>
      mem_vonNeumann.mp (hy (e.symm z).2)
  refine lt_of_le_of_lt ?_ hlt
  rw [rank_le_iff]
  intro z hz
  have := Ordinal.lt_iSup_add_one f (e ⟨z, hz⟩)
  simpa [f, e] using this

/-- Below an inaccessible, the beth function stays below it. -/
theorem preBeth_lt_of_lt_ord (hκ : κ.IsInaccessible) :
    ∀ {a : Ordinal.{u}}, a < κ.ord → preBeth a < κ := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero => intro _; rw [preBeth_zero]; exact hκ.pos
  | add_one a ih =>
    intro h
    rw [preBeth_add_one]
    exact hκ.isStrongLimit.isStrongPrelimit (ih ((lt_add_one a).trans h))
  | limit a ha ih =>
    intro h
    rw [preBeth_limit ha.isSuccPrelimit]
    refine Cardinal.lift_iSup_lt_of_lt_cof_ord ?_ fun b => ih b b.2 (b.2.trans h)
    rw [hκ.isRegular.lift.cof_ord, mk_Iio_ordinal, lift_lift, lift_lt]
    exact lt_ord.mp h

/-- `|V_ κ| = κ` for `κ` inaccessible. -/
theorem card_vonNeumann_ord (hκ : κ.IsInaccessible) : card (V_ κ.ord) = κ := by
  rw [card_vonNeumann]
  refine le_antisymm ?_ (le_preBeth_ord κ)
  rw [preBeth_limit (isSuccLimit_ord hκ.aleph0_lt.le).isSuccPrelimit]
  exact ciSup_le' fun b => (preBeth_lt_of_lt_ord hκ b.2).le

/-- A subset of `V_ κ` that is not a member has the cardinality of
`V_ κ`. -/
theorem card_eq_of_not_rank_lt (hκ : κ.IsInaccessible) {y : ZFSet.{u}}
    (hy : y ⊆ V_ κ.ord) (hr : ¬ y.rank < κ.ord) : card y = card (V_ κ.ord) := by
  refine le_antisymm (card_mono hy) ?_
  rw [card_vonNeumann_ord hκ]
  exact not_lt.mp fun h => hr (rank_lt_ord_of_card_lt hκ.isRegular hy h)

/-- Equal cardinality gives the interface's meta-level equinumerosity: a
global function `ZFSet → ZFSet` that restricts to a bijection. -/
theorem equinumerous_of_card_eq {y s : ZFSet.{u}} (h : card y = card s) :
    Ix.Kernel.Equinumerous (· ∈ ·) y s := by
  obtain ⟨e'⟩ := Cardinal.eq.mp h
  let e : y ≃ s := (equivShrink _).trans (e'.trans (equivShrink _).symm)
  classical
  refine ⟨fun z => if hz : z ∈ y then (e ⟨z, hz⟩).1 else z, ?_, ?_, ?_⟩
  · intro z hz
    simp only [hz, ↓reduceDIte]
    exact (e ⟨z, hz⟩).2
  · intro z z' hz hz' hzz'
    simp only [hz, hz', ↓reduceDIte] at hzz'
    have := e.injective (Subtype.ext hzz')
    exact congrArg Subtype.val this
  · intro w hw
    refine ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, ?_⟩
    simp only [(e.symm ⟨w, hw⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **`V_ κ` is a Grothendieck universe in Tarski's form**
(`Ix.Kernel.IsTGUniverse`) for every inaccessible `κ`. -/
theorem isTGUniverse_vonNeumann (hκ : κ.IsInaccessible) :
    Ix.Kernel.IsTGUniverse (· ∈ ·) (V_ κ.ord) := by
  have hlim : IsSuccLimit κ.ord := isSuccLimit_ord hκ.aleph0_lt.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- transitivity
    intro y z (hy : y ∈ V_ κ.ord) (hz : z ∈ y)
    exact isTransitive_vonNeumann _ y hy hz
  · -- subsets of members are members
    intro y z (hy : y ∈ V_ κ.ord) hzy
    exact mem_vonNeumann_of_subset (fun w hw => hzy w hw) hy
  · -- power sets stay inside
    intro y (hy : y ∈ V_ κ.ord)
    refine ⟨powerset y, ?_, fun z hz => mem_powerset.mpr fun w hw => hz w hw⟩
    show powerset y ∈ V_ κ.ord
    rw [mem_vonNeumann, rank_powerset]
    exact hlim.succ_lt (mem_vonNeumann.mp hy)
  · -- Tarski's clause: a subset is a member or equinumerous
    intro y hy
    have hy' : y ⊆ V_ κ.ord := fun w hw => hy w hw
    by_cases hr : y.rank < κ.ord
    · exact Or.inr (mem_vonNeumann.mpr hr)
    · exact Or.inl (equinumerous_of_card_eq (card_eq_of_not_rank_lt hκ hy' hr))

/-! ### The `Ix.Kernel.SetTheory` instance on `ZFSet`

This is con-leche's own bridge (`bridge/lean4lean-model/ConLecheBridge/Carneiro.lean`
at `86cd20a6`, the source of this file), whose instance `setTheoryOfChain`
targets `Ix.Kernel.SetTheory` directly; here `zfSetTheoryOfChain`,
`zfSetTheoryOfCarneiro` and `carneiro_implies_setTheory`. -/

set_option warn.classDefReducibility false in
/-- The kernel's set theory on Mathlib's `ZFSet.{u}`, from any strictly
increasing sequence of inaccessibles: the ZF⁻ fields are Mathlib's
(`ZFSet.ext`, pairs, `⋃₀`, `powerset`, `mem_wf`, `image` under
`Classical.allZFSetDefinable`), and `univChain n := V_ (κ n).ord`. -/
noncomputable def zfSetTheoryOfChain (κ : ℕ → Cardinal.{u}) (hmono : StrictMono κ)
    (hinacc : ∀ n, (κ n).IsInaccessible) : Ix.Kernel.SetTheory ZFSet.{u} where
  Mem := (· ∈ ·)
  ext h := ZFSet.ext h
  upair a b := {a, b}
  mem_upair := mem_pair
  sUnion := ZFSet.sUnion
  mem_sUnion := mem_sUnion
  power := powerset
  mem_power := mem_powerset
  regularity x h := by
    obtain ⟨y, hy, hmin⟩ := mem_wf.has_min {y | y ∈ x} h
    exact ⟨y, hy, fun ⟨z, hzy, hzx⟩ => hmin z hzx hzy⟩
  image f := @ZFSet.image f (Classical.allZFSetDefinable _)
  mem_image := by
    intro f a z
    rw [@mem_image f (Classical.allZFSetDefinable _)]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  univChain n := V_ (κ n).ord
  univChain_mem n := vonNeumann_mem_of_lt (ord_lt_ord.mpr (hmono (Nat.lt_succ_self n)))
  univChain_tg n := isTGUniverse_vonNeumann (hinacc n)

set_option warn.classDefReducibility false in
/-- The kernel's set theory on `ZFSet.{u}` under Carneiro's hypothesis. -/
noncomputable def zfSetTheoryOfCarneiro (h : OmegaInaccessibles.{u}) :
    Ix.Kernel.SetTheory ZFSet.{u} :=
  zfSetTheoryOfChain (Classical.choose h) (Classical.choose_spec h).1 (Classical.choose_spec h).2

/-- **Carneiro's hypothesis implies the kernel's.** `ω` strongly inaccessible
cardinals give a model of `Ix.Kernel.SetTheory`, the interface the certified
checker's theorems are stated over, on Mathlib's `ZFSet.{u}`. -/
theorem carneiro_implies_setTheory :
    OmegaInaccessibles.{u} → Nonempty (Σ V : Type (u + 1), Ix.Kernel.SetTheory V) :=
  fun h => ⟨⟨ZFSet.{u}, zfSetTheoryOfCarneiro h⟩⟩

/-! ### Canonical `∈`-isomorphism `ZFSet.{u} ≃ Ix.Kernel.VSet.{u}` (`IX-15`) -/

/-- Translate Mathlib's `PSet.{u}` to IxCK's pure-Lean `Ix.Kernel.PSet.{u}`. -/
def psetToIx : _root_.PSet.{u} → Ix.Kernel.PSet.{u}
  | .mk α A => .mk α (fun a => psetToIx (A a))

/-- Translate IxCK's `Ix.Kernel.PSet.{u}` back to Mathlib's `PSet.{u}`. -/
def ixToPSet : Ix.Kernel.PSet.{u} → _root_.PSet.{u}
  | .mk α A => .mk α (fun a => ixToPSet (A a))

theorem ixToPSet_psetToIx : ∀ x : _root_.PSet.{u}, ixToPSet (psetToIx x) = x
  | .mk _ A => by simp [psetToIx, ixToPSet, funext (fun a => ixToPSet_psetToIx (A a))]

theorem psetToIx_ixToPSet : ∀ x : Ix.Kernel.PSet.{u}, psetToIx (ixToPSet x) = x
  | .mk _ A => by simp [psetToIx, ixToPSet, funext (fun a => psetToIx_ixToPSet (A a))]

theorem psetToIx_equiv : ∀ {x y : _root_.PSet.{u}},
    _root_.PSet.Equiv x y → Ix.Kernel.PSet.Equiv (psetToIx x) (psetToIx y)
  | .mk _ A, .mk _ B, h => by
    rw [_root_.PSet.Equiv.ext] at h
    exact ⟨fun a => let ⟨b, hb⟩ := h.1 a; ⟨b, psetToIx_equiv hb⟩,
           fun b => let ⟨a, ha⟩ := h.2 b; ⟨a, psetToIx_equiv (_root_.PSet.Equiv.symm ha)⟩⟩

theorem ixToPSet_equiv : ∀ {x y : Ix.Kernel.PSet.{u}},
    Ix.Kernel.PSet.Equiv x y → _root_.PSet.Equiv (ixToPSet x) (ixToPSet y)
  | .mk _ A, .mk _ B, ⟨h1, h2⟩ => by
    rw [_root_.PSet.Equiv.ext]
    exact ⟨fun a => let ⟨b, hb⟩ := h1 a; ⟨b, ixToPSet_equiv hb⟩,
           fun b => let ⟨a, ha⟩ := h2 b; ⟨a, _root_.PSet.Equiv.symm (ixToPSet_equiv ha)⟩⟩

/-- Canonical map `ZFSet.{u} → Ix.Kernel.VSet.{u}`. -/
def zfToVSet : ZFSet.{u} → Ix.Kernel.VSet.{u} :=
  Quotient.lift (fun x => Quotient.mk Ix.Kernel.PSet.setoid (psetToIx x))
    (fun _ _ h => Quotient.sound (psetToIx_equiv h))

/-- Canonical inverse `Ix.Kernel.VSet.{u} → ZFSet.{u}`. -/
def vsetToZF : Ix.Kernel.VSet.{u} → ZFSet.{u} :=
  Quotient.lift (fun x => Quotient.mk _root_.PSet.setoid (ixToPSet x))
    (fun _ _ h => Quotient.sound (ixToPSet_equiv h))

theorem vsetToZF_zfToVSet (x : ZFSet.{u}) : vsetToZF (zfToVSet x) = x := by
  induction x using Quotient.ind with
  | _ p => exact Quotient.sound (by rw [ixToPSet_psetToIx])

theorem zfToVSet_vsetToZF (x : Ix.Kernel.VSet.{u}) : zfToVSet (vsetToZF x) = x := by
  induction x using Quotient.ind with
  | _ p => exact Quotient.sound (by rw [psetToIx_ixToPSet])

theorem zfToVSet_mem_iff (x y : ZFSet.{u}) :
    Ix.Kernel.VSet.Mem (zfToVSet x) (zfToVSet y) ↔ x ∈ y := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      cases py with
      | mk β B =>
        constructor
        · rintro ⟨b, hb⟩
          exact ⟨b, by simpa [ixToPSet_psetToIx] using ixToPSet_equiv hb⟩
        · rintro ⟨b, hb⟩
          exact ⟨b, psetToIx_equiv hb⟩

theorem isTGUniverse_zfToVSet {U : ZFSet.{u}}
    (hU : Ix.Kernel.IsTGUniverse (· ∈ ·) U) :
    Ix.Kernel.IsTGUniverse Ix.Kernel.VSet.Mem (zfToVSet U) := by
  obtain ⟨htrans, hsub, hpow, htarski⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y z hy hz
    rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff] at hy
    rw [← zfToVSet_vsetToZF z, ← zfToVSet_vsetToZF y, zfToVSet_mem_iff] at hz
    rw [← zfToVSet_vsetToZF z, zfToVSet_mem_iff]
    exact htrans _ _ hy hz
  · intro y z hy hzy
    rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff] at hy
    rw [← zfToVSet_vsetToZF z, zfToVSet_mem_iff]
    refine hsub _ _ hy (fun w hw => ?_)
    have hw' : Ix.Kernel.VSet.Mem (zfToVSet w) z := by
      rw [← zfToVSet_vsetToZF z, zfToVSet_mem_iff]; exact hw
    have := hzy _ hw'
    rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff] at this
    exact this
  · intro y hy
    rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff] at hy
    obtain ⟨p, hpU, hpsub⟩ := hpow _ hy
    refine ⟨zfToVSet p, (zfToVSet_mem_iff p U).mpr hpU, fun z hz => ?_⟩
    rw [← zfToVSet_vsetToZF z, zfToVSet_mem_iff]
    refine hpsub _ (fun w hw => ?_)
    have hw' : Ix.Kernel.VSet.Mem (zfToVSet w) z := by
      rw [← zfToVSet_vsetToZF z, zfToVSet_mem_iff]; exact hw
    have := hz _ hw'
    rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff] at this
    exact this
  · intro y hy
    have hy' : ∀ w : ZFSet.{u}, w ∈ vsetToZF y → w ∈ U := fun w hw => by
      have hw' : Ix.Kernel.VSet.Mem (zfToVSet w) y := by
        rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff]; exact hw
      have := hy _ hw'
      exact (zfToVSet_mem_iff w U).mp this
    rcases htarski (vsetToZF y) hy' with ⟨f, hmaps, hinj, hsurj⟩ | hmem
    · refine Or.inl ⟨fun z => zfToVSet (f (vsetToZF z)), ?_, ?_, ?_⟩
      · intro z hz
        rw [← zfToVSet_vsetToZF y, ← zfToVSet_vsetToZF z, zfToVSet_mem_iff] at hz
        exact (zfToVSet_mem_iff _ _).mpr (hmaps _ hz)
      · intro z₁ z₂ hz₁ hz₂ heq
        rw [← zfToVSet_vsetToZF y, ← zfToVSet_vsetToZF z₁, zfToVSet_mem_iff] at hz₁
        rw [← zfToVSet_vsetToZF y, ← zfToVSet_vsetToZF z₂, zfToVSet_mem_iff] at hz₂
        have hf : f (vsetToZF z₁) = f (vsetToZF z₂) := by
          have := congrArg vsetToZF heq
          simpa [vsetToZF_zfToVSet] using this
        have hv : vsetToZF z₁ = vsetToZF z₂ := hinj _ _ hz₁ hz₂ hf
        have := congrArg zfToVSet hv
        simpa [zfToVSet_vsetToZF] using this
      · intro w hw
        rw [← zfToVSet_vsetToZF w, zfToVSet_mem_iff] at hw
        obtain ⟨z, hz, hfz⟩ := hsurj _ hw
        refine ⟨zfToVSet z, ?_, ?_⟩
        · rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff]; exact hz
        · dsimp only; rw [vsetToZF_zfToVSet, hfz, zfToVSet_vsetToZF]
    · exact Or.inr (by rw [← zfToVSet_vsetToZF y, zfToVSet_mem_iff]; exact hmem)

/-- **Bridge from Carneiro's `OmegaInaccessibles` to IxCK's pure-Lean `VSet.OmegaUniverses`** (`IX-15`):
every strictly increasing `ω`-chain of strongly inaccessible cardinals in Mathlib yields an
`ω`-chain of Grothendieck universes directly in `Ix.Kernel.VSet.{u}`. -/
theorem carneiro_implies_vset_omegaUniverses :
    OmegaInaccessibles.{u} → Ix.Kernel.VSet.OmegaUniverses.{u} := by
  rintro ⟨κ, hmono, hinacc⟩
  refine ⟨fun n => zfToVSet (V_ (κ n).ord), ?_, ?_⟩
  · intro n
    exact (zfToVSet_mem_iff _ _).mpr
      (vonNeumann_mem_of_lt (ord_lt_ord.mpr (hmono (Nat.lt_succ_self n))))
  · intro n
    exact isTGUniverse_zfToVSet (isTGUniverse_vonNeumann (hinacc n))

end IxSetTheoryModel
