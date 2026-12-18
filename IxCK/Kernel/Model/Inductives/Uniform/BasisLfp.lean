module

public import IxCK.Kernel.Model.Inductives.Uniform.LfpClause
public import IxCK.Kernel.Model.FoldJ
import IxCK.Kernel.SetTheory.Derive.Universe
import all IxCK.Kernel.PropWhen

@[expose] public section

/-!
# Pinned basis blocks' LFP clauses and `basisStepExtU`

Ports `7efab4142:ConLeche/Model/BasisLfp.lean` to IxCK's `Mode`-indexed keys
(`Key md`), `LevelParam → Nat` level assignments, and additive `EnvModelU` —
covering all 5 container-capable pinned basis inductives (`Empty`, `False`,
`PUnit`, `Nat`, `Eq`) plus `Quot` (excluded as a container by `C ≠ quotName`) —
and proves `basisStepExtU`:

```lean
theorem basisStepExtU {env env₂ : Env md} (u : EnvModelU V μ env)
    {kind : Ix.Kernel.BasisKind} (h : DeclBasisRun env kind env₂) :
    ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp
```
extending `u.lfpBlocks` and preserving `u.lfpCover` across all 6 `BasisKind`s.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory.Tower (towerSet_nil projS mkTower)
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal IndCaps
  BasisKind uN u1N vN
  emptyName emptyRecName emptyA emptyRecA
  falseName falseRecName falseA falseRecA
  punitName punitUnitName punitRecName punitA punitUnitA punitRecA
  natName natZeroName natSuccName natRecName natA natZeroA natSuccA natRecA
  eqName eqReflName eqRecName eqA eqReflA eqRecA
  quotName quotMkName quotLiftName quotIndName quotSoundName
  quotA quotMkA quotLiftA quotIndA quotSoundA)

universe w

variable {V : Type w} [SetTheory V]

/-! ## One component, no parameters, no indices (`lfp0`) -/

/-- The index set of an unindexed component: the unit set. -/
theorem idxSet_nil (u : Nat) (ρp : Nat → V) : idxSet u ρp [] = (unitSet : V) := towerSet_nil

/-- **The datum of an unparameterized, unindexed one-member block**:
its operator's only fibre (at the point) is `F` of the family's own fibre. -/
noncomputable def lfp0 (nm : Key md) (w : (LevelParam → Nat) → Nat) (F : V → V)
    (inj : Nat → List V → V) (n : Nat) (cn : Nat → Key md)
    (flds : Nat → List AnnotTerm) : LfpDatum V md where
  names := [nm]
  k := 1
  N := 1
  w := w
  params := fun _ => []
  pars := fun _ _ => []
  ids := fun _ _ => []
  u := fun _ _ => 0
  Φ := fun _ _ X _ => graph (fun _ => F (app (X 0) pt)) unitSet
  inj := fun _ _ j fs => inj j fs
  nctors := fun _ => n
  ctorName := fun _ j => cn j
  fields := fun _ _ j => flds j
  resIdx := fun _ _ _ => []

section Lfp0

variable {nm : Key md} {w : (LevelParam → Nat) → Nat} {F : V → V} {fits : V → Nat → List V → Prop}
  {inj : Nat → List V → V} {n : Nat} {cn : Nat → Key md} {flds : Nat → List AnnotTerm}

theorem lfp0_idx (ψ : LevelParam → Nat) (ρp : Nat → V) (c : Nat) :
    (lfp0 nm w F inj n cn flds).idx ψ ρp c = (unitSet : V) := idxSet_nil 0 ρp

theorem app_lfp0_Φ (ψ : LevelParam → Nat) (ρp X : Nat → V) (c : Nat) :
    app ((lfp0 nm w F inj n cn flds).Φ ψ ρp X c) pt = F (app (X 0) pt) :=
  app_graph pt_mem_unitSet

/-- The hole frame of a one-member unparameterized unindexed block. -/
theorem lfp0_frame (ψ : LevelParam → Nat) (ρp X : Nat → V) :
    (lfp0 nm w F inj n cn flds).frame ψ ρp X = cons (app (X 0) pt) ρp := by
  show consList [holeFam ρp [] fun vs => app (X 0) (tupW 0 vs)] ρp = cons (app (X 0) pt) ρp
  rw [consList_cons, consList_nil]
  show cons (app (X 0) (tupW 0 [])) ρp = _
  rw [tupW_zero]

/-- The carrier's only fibre is `C`, when `C` is the least `F`-closed set in `univ (w ψ)`. -/
theorem lfp0_carrier {ψ : LevelParam → Nat} {ρp : Nat → V} {C : V}
    (hmono : ∀ S S', S ⊆ˢ S' → F S ⊆ˢ F S')
    (hCu : C ∈ˢ (univ (w ψ) : V)) (hC : F C ⊆ˢ C)
    (hleast : ∀ S, S ∈ˢ (univ (w ψ) : V) → F S ⊆ˢ S → C ⊆ˢ S) :
    app ((lfp0 nm w F inj n cn flds).carrier ψ ρp 0) pt = C := by
  let D := lfp0 nm w F inj n cn flds
  have hI : D.idx ψ ρp = fun _ => (unitSet : V) := funext (lfp0_idx ψ ρp)
  have hclC : IsClosedTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp)
      (fun _ => graph (fun _ => C) unitSet) := by
    rw [hI]
    refine ⟨fun _ _ => graph_mem_famSpace fun _ _ => hCu, fun m _ i hi x hx => ?_⟩
    obtain rfl := mem_unitSet_iff.mp hi
    rw [app_lfp0_Φ, app_graph pt_mem_unitSet] at hx
    rw [app_graph pt_mem_unitSet]
    exact hC x hx
  have hmonoT : MonoTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) := by
    rw [hI]
    intro X Y _ _ hle m _ i hi x hx
    obtain rfl := mem_unitSet_iff.mp hi
    rw [app_lfp0_Φ] at hx ⊢
    exact hmono _ _ (hle 0 Nat.one_pos pt pt_mem_unitSet) x hx
  refine Subset.antisymm ?_ ?_
  · have h := lfpTuple_le hclC 0 Nat.one_pos pt (by rw [hI]; exact pt_mem_unitSet)
    rwa [app_graph pt_mem_unitSet] at h
  · have hpt : pt ∈ˢ D.idx ψ ρp 0 := by rw [hI]; exact pt_mem_unitSet
    refine hleast _ (famSpace_app (lfpTuple_mem _ _ _ _ 0 Nat.one_pos) hpt) fun x hx => ?_
    refine lfpTuple_closed ⟨_, hclC⟩ hmonoT 0 Nat.one_pos pt hpt x ?_
    show x ∈ˢ app (D.Φ ψ ρp (D.carrier ψ ρp) 0) pt
    rw [app_lfp0_Φ]
    exact hx

/-- The lfp clause of an unparameterized, unindexed one-member block. -/
theorem lfp0_clause {acval : Key md → (LevelParam → Nat) → AnnotTerm} {C : (LevelParam → Nat) → V}
    (hmono : ∀ S S', S ⊆ˢ S' → F S ⊆ˢ F S')
    (hmaps : ∀ (ψ : LevelParam → Nat) S, S ∈ˢ (univ (w ψ) : V) → F S ∈ˢ (univ (w ψ) : V))
    (hfib : ∀ S x, x ∈ˢ F S ↔ ∃ j fs, fits S j fs ∧ x = inj j fs)
    (hCu : ∀ ψ, C ψ ∈ˢ (univ (w ψ) : V)) (hC : ∀ ψ, F (C ψ) ⊆ˢ C ψ)
    (hleast : ∀ ψ S, S ∈ˢ (univ (w ψ) : V) → F S ⊆ˢ S → C ψ ⊆ˢ S)
    (hleaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval nm ψ) = C ψ)
    (hholes : ∀ (ρp : Nat → V) S j fs, fits S j fs ↔ j < n ∧ SpineFit (cons S ρp) (flds j) fs)
    (hzero : ∀ ψ, w ψ = 0 → ∀ j fs, inj j fs = pt)
    (hinjI : ∀ ψ, w ψ ≠ 0 → ∀ j fs j' fs', j < n → j' < n →
      fs.length = (flds j).length → fs'.length = (flds j').length →
      inj j fs = inj j' fs' → j = j' ∧ fs = fs')
    (hctor : ∀ j, j < n → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (fs : List V),
      SpineFit (cons (C ψ) ρ) (flds j) fs → fs.foldl app (interp V ρ (acval (cn j) ψ)) = inj j fs)
    (hfok : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V) (S : V), w ψ ≠ 0 → S ∈ˢ (univ (w ψ) : V) →
      ∀ j, j < n → FieldsOkB (w ψ) (cons S ρp) (flds j))
    (hFacc : ∀ ψ, ∃ A, (w ψ ≠ 0 → A ∈ˢ (univ (w ψ) : V)) ∧ ∀ S j fs, fits S j fs →
      ∃ (B : V) (g : V → V), B ⊆ˢ A ∧ (∀ b, b ∈ˢ B → g b ∈ˢ S) ∧
        ∀ S', (∀ b, b ∈ˢ B → g b ∈ˢ S') → fits S' j fs) :
    LfpClause acval (lfp0 nm w F inj n cn flds) where
  kN := Nat.le_refl 1
  idxOk := fun _ _ _ _ _ => ⟨trivial, trivial⟩
  maps := fun ψ ρp _ => by
    have hI : (lfp0 nm w F inj n cn flds).idx ψ ρp = fun _ => (unitSet : V) :=
      funext (lfp0_idx ψ ρp)
    rw [hI]
    intro X hX m _
    exact graph_mem_famSpace fun _ _ =>
      hmaps ψ _ (famSpace_app (hX 0 Nat.one_pos) pt_mem_unitSet)
  fitAcc := fun ψ ρp _ => by
    obtain ⟨A, hA, hF⟩ := hFacc ψ
    have hpt : (pt : V) ∈ˢ (lfp0 nm w F inj n cn flds).idx ψ ρp 0 := by
      rw [lfp0_idx]; exact pt_mem_unitSet
    refine ⟨A, hA, fun X _ c _ t j fs hf => ?_⟩
    obtain ⟨hj, hsp, -⟩ := hf
    rw [lfp0_frame] at hsp
    obtain ⟨B, g, hB, hg, hs⟩ := hF _ j fs ((hholes ρp (app (X 0) pt) j fs).mpr ⟨hj, hsp⟩)
    refine ⟨B, fun b => (0, pt, g b), hB, fun b hb => ⟨Nat.one_pos, hpt, hg b hb⟩,
      fun X' _ h' => ?_⟩
    obtain ⟨hj', hsp'⟩ := (hholes ρp (app (X' 0) pt) j fs).mp (hs _ fun b hb => (h' b hb).2.2)
    refine ⟨hj', ?_, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    rw [lfp0_frame]
    exact hsp'
  fibre := fun ψ ρp _ X _ c _ t ht x => by
    rw [lfp0_idx] at ht
    obtain rfl := mem_unitSet_iff.mp ht
    rw [app_lfp0_Φ, hfib _ x]
    refine exists_congr fun j => exists_congr fun fs => and_congr_left fun _ => ?_
    show fits (app (X 0) pt) j fs ↔ (j < n ∧ SpineFit (LfpDatum.frame _ ψ ρp X) (flds j) fs ∧
      ∀ l, l < 0 → _)
    rw [lfp0_frame, hholes ρp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun l hl => absurd hl (Nat.not_lt_zero l)⟩,
      fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  leaf := fun mm hmm ψ ρ as is hsa hsi => by
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    obtain rfl : as = [] := List.eq_nil_of_length_eq_zero hsa.length_eq
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero hsi.length_eq
    show interp V ρ (acval nm ψ) = app ((lfp0 nm w F inj n cn flds).carrier ψ (consList [] ρ) 0) pt
    rw [hleaf ψ ρ, lfp0_carrier hmono (hCu ψ) (hC ψ) (hleast ψ)]
  mkZero := fun ψ hw _ j fs => hzero ψ hw j fs
  mkInj := fun ψ hw _ _ j fs j' fs' hj hj' hl hl' h => hinjI ψ hw j fs j' fs' hj hj' hl hl' h
  ctor := fun c _ j ψ ρ as fs t hsa _ hf => by
    obtain rfl : as = [] := List.eq_nil_of_length_eq_zero hsa.length_eq
    obtain ⟨hj, hsp, -⟩ := hf
    have hsp' : SpineFit (cons (C ψ) ρ) (flds j) fs := by
      have := hsp
      rw [lfp0_frame, consList_nil, lfp0_carrier hmono (hCu ψ) (hC ψ) (hleast ψ)] at this
      exact this
    exact hctor j hj ψ ρ fs hsp'
  parsLen := fun _ _ _ => rfl
  parsSat := fun _ _ _ ρ _ => Sat_nil V ρ
  parsSatInv := fun _ _ _ ρ _ => Sat_nil V ρ
  resIdxFit := fun _ _ _ _ _ _ _ _ _ => trivial
  injNePt := fun _ _ h => absurd rfl h
  fieldsOk := fun ψ ρp _ hw X hX _ _ j hj => by
    show FieldsOkB (w ψ) ((lfp0 nm w F inj n cn flds).frame ψ ρp X) (flds j)
    rw [lfp0_frame]
    exact hfok ψ ρp _ hw (famSpace_app (hX 0 Nat.one_pos)
      (by rw [lfp0_idx]; exact pt_mem_unitSet)) j hj

theorem lfp0_reads {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hf : env.find? nm = some (.indInfo cv caps))
    (hty : ∀ ψ, denoteMeta acval env ψ 0 cv.type = some (.sort (w ψ))) :
    LfpReads acval env (lfp0 nm w F inj n cn flds) :=
  LfpReads.of_eq fun mm hmm => by
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cv, caps, hf, fun ψ => ⟨[], hty ψ, rfl, fun _ h => nomatch h⟩⟩

theorem lfp0_stored {env : Env md}
    (hT : ∃ cv caps, env.find? nm = some (.indInfo cv caps))
    (hC : ∀ j, j < n → ∃ cv nP nF, env.find? (cn j) = some (.ctorInfo cv nP nF)) :
    LfpStored env (lfp0 nm w F inj n cn flds) := by
  refine ⟨rfl, fun mm hmm => ?_, fun _ _ j hj => hC j hj⟩
  obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
  exact hT

theorem lfp0_ctorReads {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {cvT : ConstantVal md} {capsT : IndCaps md}
    (hfT : env.find? nm = some (.indInfo cvT capsT))
    (htyT : ∀ ψ, denoteMeta acval env ψ 0 cvT.type = some (.sort (w ψ)))
    (h : ∀ j, j < n → ∃ cv nF, env.find? (cn j) = some (.ctorInfo cv 0 nF) ∧
      cv.type.hasFvar = false ∧
      cvT.levelParams = cv.levelParams ∧
      ∃ A, uNestCanonCrest [nm] (cv.levelParams.map .param) 0 cv.type = some A ∧
      uNestOcc [nm] 0 0 A = false ∧
      ∀ ψ : LevelParam → Nat, (flds j).length = nF ∧ ∃ ab : List (Nat × Nat × AnnotTerm),
        denoteMeta acval env ψ 1 A = some (mkPisAV ab (.bvar nF)) ∧ ab.map (·.2.2) = flds j) :
    LfpCtorReads acval env (lfp0 nm w F inj n cn flds) := by
  refine ⟨rfl, fun c hc j hj => ?_⟩
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  obtain ⟨cv, nF, hf, hcf, hl, A, hA, hocc, hrd⟩ := h j hj
  refine ⟨cv, 0, nF, hf, hcf, fun mm hmm => ?_,
    fun _ _ _ _ _ ρ _ => by rw [List.take_zero]; exact Sat_nil V ρ, A, hA, hocc, fun ψ => ?_⟩
  · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cvT, capsT, hfT, hl⟩
  · obtain ⟨hlen, ab, hab, hmap⟩ := hrd ψ
    refine ⟨rfl, hlen, ab, [.sort (w ψ)], ?_, by rw [← hlen, ← hmap, List.length_map], rfl,
      fun mm hmm => ?_, ?_⟩
    · show denoteMeta acval env ψ 1 A = _
      rw [hab]; simp [lfp0]
    · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      refine ⟨cvT, capsT, hfT, fun ty hty => ?_, fun ρp X _ hX => ?_⟩
      · simp only [uNestPhs, List.range_zero, List.map_nil, uInstPisWith, Option.some.injEq] at hty
        subst hty
        exact htyT ψ
      · show app (X 0) (tupW 0 []) ∈ˢ (univ (w ψ) : V)
        rw [tupW_zero]
        exact famSpace_app (hX 0 Nat.one_pos) (by rw [lfp0_idx]; exact pt_mem_unitSet)
    · show FieldsEqOn V _ (ab.map (·.2.2)) (flds j)
      rw [hmap]
      exact FieldsEqOn.refl _ _

end Lfp0

theorem spineFit_nil_iff {ρ : Nat → V} {fs : List V} : SpineFit ρ [] fs ↔ fs = [] := by
  cases fs <;> simp [SpineFit]

/-! ## `Empty` and `False`: no constructors -/

/-- The zero-constructor datum at sort level `w`. -/
noncomputable def emptyLfp (nm : Key md) (w : Nat) : LfpDatum V md :=
  lfp0 nm (fun _ => w) (fun _ => empty) (fun _ _ => pt) 0 (fun _ => nm) (fun _ => [])

theorem emptyLfp_clause {acval : Key md → (LevelParam → Nat) → AnnotTerm} {nm : Key md} (w : Nat)
    (hleaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval nm ψ) = empty) :
    LfpClause acval (emptyLfp (V := V) nm w) :=
  lfp0_clause (C := fun _ => empty) (fits := fun _ _ _ => False) (fun _ _ _ => Subset.refl _)
    (fun _ _ _ => empty_mem_univ w)
    (fun _ x => ⟨fun h => absurd h (not_mem_empty x), fun ⟨_, _, h, _⟩ => h.elim⟩)
    (fun _ => empty_mem_univ w) (fun _ => Subset.refl _)
    (fun _ _ _ _ x hx => absurd hx (not_mem_empty x)) hleaf
    (fun _ _ j _ => ⟨False.elim, fun h => absurd h.1 (Nat.not_lt_zero j)⟩)
    (fun _ _ _ _ => rfl)
    (fun _ _ j _ _ _ hj => absurd hj (Nat.not_lt_zero j))
    (fun j hj => absurd hj (Nat.not_lt_zero j))
    (fun _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero j))
    (fun _ => ⟨empty, fun _ => empty_mem_univ w, fun _ _ _ h => h.elim⟩)

/-! ## `PUnit`: 0 params, 0 indices, 1 fieldless constructor, polymorphic sort `u` -/

/-- `PUnit`'s datum (`D13 §5`): 0 params, 0 indices, 1 constructor `un` with 0 fields,
sort `lv`, leaf `unitSet`, constructor value `pt`. -/
noncomputable def punitLfp (nm un : Key md) (lv : (LevelParam → Nat) → Nat) : LfpDatum V md :=
  lfp0 nm lv (fun _ => unitSet) (fun _ _ => pt) 1 (fun _ => un) (fun _ => [])

theorem punitLfp_clause {acval : Key md → (LevelParam → Nat) → AnnotTerm} {nm un : Key md}
    {lv : (LevelParam → Nat) → Nat}
    (hleaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval nm ψ) = unitSet)
    (hunit : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval un ψ) = pt) :
    LfpClause acval (punitLfp (V := V) nm un lv) :=
  lfp0_clause (C := fun _ => unitSet) (fits := fun _ j fs => j = 0 ∧ fs = [])
    (fun _ _ _ => Subset.refl _)
    (fun ψ _ _ => unitSet_mem_univ (lv ψ))
    (fun _ x => by
      rw [mem_unitSet_iff]
      exact ⟨fun hx => by subst hx; exact ⟨0, [], ⟨rfl, rfl⟩, rfl⟩, fun ⟨_, _, _, hx⟩ => hx⟩)
    (fun ψ => unitSet_mem_univ (lv ψ))
    (fun _ => Subset.refl _)
    (fun _ _ _ hS => hS)
    hleaf
    (fun _ _ j fs => by
      rw [spineFit_nil_iff]
      exact ⟨fun h => ⟨h.1 ▸ Nat.one_pos, h.2⟩, fun ⟨hj, hfs⟩ => ⟨Nat.lt_one_iff.mp hj, hfs⟩⟩)
    (fun _ _ _ _ => rfl)
    (fun _ _ j fs j' fs' hj hj' hl hl' _ =>
      ⟨(Nat.lt_one_iff.mp hj).trans (Nat.lt_one_iff.mp hj').symm,
       (List.eq_nil_of_length_eq_zero hl).trans (List.eq_nil_of_length_eq_zero hl').symm⟩)
    (fun j hj ψ ρ fs hsp => by
      obtain rfl : fs = [] := spineFit_nil_iff.mp hsp
      exact hunit ψ ρ)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun ψ => ⟨empty, fun _ => empty_mem_univ (lv ψ), fun _ j fs hf =>
      ⟨empty, fun _ => empty, empty_subset _, fun b hb => absurd hb (not_mem_empty b),
        fun _ _ => hf⟩⟩)

/-! ## `Nat`: zero and successor -/

noncomputable def natF (S : V) : V :=
  sUnion (upair (upair empty empty) (image vsucc S))

def natFits (S : V) (j : Nat) (fs : List V) : Prop :=
  (j = 0 ∧ fs = []) ∨ (j = 1 ∧ ∃ m, fs = [m] ∧ m ∈ˢ S)

noncomputable def natInj (j : Nat) (fs : List V) : V :=
  if j = 0 then empty else vsucc (fs.headD empty)

def natFlds (j : Nat) : List AnnotTerm := if j = 0 then [] else [.bvar 0]

noncomputable def natLfp (nm zn sn : Key md) : LfpDatum V md :=
  lfp0 nm (fun _ => 1) natF natInj 2 (fun j => if j = 0 then zn else sn) natFlds

theorem mem_natF {S x : V} : x ∈ˢ natF S ↔ x = empty ∨ ∃ m, m ∈ˢ S ∧ x = vsucc m := by
  unfold natF
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases mem_upair.mp hy with rfl | rfl
    · rcases mem_upair.mp hxy with h | h <;> exact Or.inl h
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp hxy
      exact Or.inr ⟨m, hm, rfl⟩
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨_, mem_upair.mpr (Or.inl rfl), mem_upair.mpr (Or.inl rfl)⟩
    · exact ⟨_, mem_upair.mpr (Or.inr rfl), mem_image.mpr ⟨m, hm, rfl⟩⟩

theorem vsucc_inj {m m' : V} (h : vsucc m = vsucc m') : m = m' := by
  have h1 : m ∈ˢ vsucc m' := h ▸ mem_vsucc.mpr (Or.inr rfl)
  have h2 : m' ∈ˢ vsucc m := h ▸ mem_vsucc.mpr (Or.inr rfl)
  rcases mem_vsucc.mp h1 with h1 | h1
  · rcases mem_vsucc.mp h2 with h2 | h2
    · exact (SetTheory.no_two_cycle h1 h2).elim
    · exact h2.symm
  · exact h1

theorem natLfp_clause {acval : Key md → (LevelParam → Nat) → AnnotTerm} {nm zn sn : Key md}
    (hleaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval nm ψ) = omega)
    (hzero : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval zn ψ) = empty)
    (hsucc : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval sn ψ) = natSuccV V) :
    LfpClause acval (natLfp (V := V) nm zn sn) :=
  lfp0_clause (C := fun _ => omega) (fits := natFits)
    (fun S S' hS x hx => by
      rcases mem_natF.mp hx with h | ⟨m, hm, rfl⟩
      · exact mem_natF.mpr (Or.inl h)
      · exact mem_natF.mpr (Or.inr ⟨m, hS m hm, rfl⟩))
    (fun _ S hS => by
      have hU : IsTGUniverse (Mem (V := V)) (univ 1) := univ_isTGUniverse (by decide)
      have h0 : (empty : V) ∈ˢ univ 1 := hU.empty_mem hS
      refine hU.sUnion_mem (hU.upair_mem hS (hU.upair_mem hS h0 h0) (hU.image_mem hS ?_))
      intro m hm
      have hmU : m ∈ˢ (univ 1 : V) := hU.transitive hS hm
      exact hU.binUnion_mem hS hmU (hU.sing_mem hS hmU))
    (fun S x => by
      rw [mem_natF]
      constructor
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨0, [], Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨1, [m], Or.inr ⟨rfl, m, rfl, hm⟩, rfl⟩
      · rintro ⟨j, fs, ⟨rfl, rfl⟩ | ⟨rfl, m, rfl, hm⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hm, rfl⟩)
    (fun _ => omega_mem_univ_succ 0)
    (fun _ x hx => by
      rcases mem_natF.mp hx with rfl | ⟨m, hm, rfl⟩
      · exact empty_mem_omega
      · exact vsucc_mem_omega hm)
    (fun _ S _ hS => by
      intro n hn
      have hI : Inductive (sep (omega : V) fun x => x ∈ˢ S) := by
        refine ⟨mem_sep.mpr ⟨empty_mem_omega, hS _ (mem_natF.mpr (Or.inl rfl))⟩,
          fun m hm => ?_⟩
        obtain ⟨hmo, hmS⟩ := mem_sep.mp hm
        exact mem_sep.mpr ⟨vsucc_mem_omega hmo, hS _ (mem_natF.mpr (Or.inr ⟨m, hmS, rfl⟩))⟩
      exact (mem_sep.mp (omega_subset_inductive hI n hn)).2)
    hleaf
    (fun ρp S j fs => by
      unfold natFits natFlds
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, m, rfl, hm⟩)
        · exact ⟨by omega, trivial⟩
        · exact ⟨by omega, ⟨by simpa using hm, trivial⟩⟩
      · rintro ⟨hj, hsp⟩
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact Or.inl ⟨rfl, spineFit_nil_iff.mp hsp⟩
        · simp only [if_neg (show (1 : Nat) ≠ 0 by decide)] at hsp
          match fs, hsp with
          | [m], hsp => exact Or.inr ⟨rfl, m, rfl, by simpa using hsp.1⟩)
    (fun _ h => absurd h (by decide))
    (fun _ _ j fs j' fs' hj hj' hl hl' h => by
      unfold natFlds at hl hl'
      unfold natInj at h
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        rcases (show j' = 0 ∨ j' = 1 by omega) with rfl | rfl
      · simp only [if_pos] at hl hl'
        rw [List.eq_nil_of_length_eq_zero hl, List.eq_nil_of_length_eq_zero hl']
        exact ⟨rfl, rfl⟩
      · simp only [if_pos, if_neg (show (1 : Nat) ≠ 0 by decide)] at h
        exact absurd h.symm (vsucc_ne_empty _)
      · simp only [if_pos, if_neg (show (1 : Nat) ≠ 0 by decide)] at h
        exact absurd h (vsucc_ne_empty _)
      · simp only [if_neg (show (1 : Nat) ≠ 0 by decide)] at hl hl' h
        match fs, fs', hl, hl' with
        | [m], [m'], _, _ =>
          have h' : vsucc m = vsucc m' := by simpa using h
          exact ⟨rfl, by rw [vsucc_inj h']⟩)
    (fun j hj ψ ρ fs hsp => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have := spineFit_nil_iff.mp (by simpa [natFlds] using hsp)
        subst this
        show interp V ρ (acval (if (0 : Nat) = 0 then zn else sn) ψ) = natInj 0 []
        rw [if_pos rfl, hzero]; rfl
      · simp only [natFlds, if_neg (show (1 : Nat) ≠ 0 by decide)] at hsp
        match fs, hsp with
        | [m], hsp =>
          have hm : m ∈ˢ (omega : V) := by simpa using hsp.1
          show app (interp V ρ (acval (if (1 : Nat) = 0 then zn else sn) ψ)) m = natInj 1 [m]
          rw [if_neg (by decide), hsucc, natSuccV_app (V := V) hm]
          simp [natInj, natsucc])
    (fun _ _ S _ hS j _ => by
      unfold natFlds
      split
      · trivial
      · exact ⟨by simp, fun _ => by simpa using hS, fun _ _ => trivial⟩)
    (fun _ => by
      refine ⟨unitSet, fun _ => unitSet_mem_univ 1, fun S j fs h => ?_⟩
      rcases h with h | ⟨hj, m, hfs, hm⟩
      · exact ⟨empty, fun _ => empty, empty_subset _, fun b hb => absurd hb (not_mem_empty b),
          fun _ _ => Or.inl h⟩
      · exact ⟨unitSet, fun _ => m, Subset.refl _, fun _ _ => hm,
          fun _ h' => Or.inr ⟨hj, m, hfs, h' pt pt_mem_unitSet⟩⟩)

/-! ## `Eq`: two parameters, one index, one fieldless constructor -/

noncomputable def eqFib (ρp : Nat → V) (t : V) : V := truthVal (ρp 0 = projS 0 t)

noncomputable def eqLfp (nm cn : Key md) (lv : (LevelParam → Nat) → Nat) : LfpDatum V md where
  names := [nm]
  k := 1
  N := 1
  w := fun _ => 0
  params := fun ψ => [.sort (lv ψ), .bvar 0]
  pars := fun _ ψ => [.sort (lv ψ), .bvar 0]
  ids := fun _ _ => [.bvar 1]
  u := fun _ ψ => lv ψ
  Φ := fun ψ ρp _ _ => graph (eqFib ρp) (idxSet (lv ψ) ρp [.bvar 1])
  inj := fun _ _ _ _ => pt
  nctors := fun _ => 1
  ctorName := fun _ _ => cn
  fields := fun _ _ _ => []
  resIdx := fun _ _ _ => [.bvar 1]

section EqLfp

variable {nm cn : Key md} {lv : (LevelParam → Nat) → Nat}

theorem app_eqLfp_carrier {ψ : LevelParam → Nat} {ρp : Nat → V} {t : V}
    (ht : t ∈ˢ idxSet (lv ψ) ρp [.bvar 1]) :
    app ((eqLfp (V := V) nm cn lv).carrier ψ ρp 0) t = eqFib ρp t := by
  let D := eqLfp (V := V) nm cn lv
  let K : Nat → V := fun _ => graph (eqFib ρp) (idxSet (lv ψ) ρp [.bvar 1])
  have hK : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) K := fun _ _ =>
    graph_mem_famSpace fun _ _ => by
      show _ ∈ˢ (univ 0 : V); rw [univ_zero]; exact truthVal_mem_univZero _
  have hcl : IsClosedTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) K :=
    ⟨hK, TupleLe.refl _ _ _⟩
  have hmono : MonoTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) :=
    fun _ _ _ _ _ => TupleLe.refl _ _ _
  have h1 := lfpTuple_le hcl 0 Nat.one_pos t ht
  have h2 := lfpTuple_closed ⟨K, hcl⟩ hmono 0 Nat.one_pos t ht
  have hKt : app (K 0) t = eqFib ρp t := app_graph ht
  rw [← hKt]
  exact Subset.antisymm h1 h2

theorem eqFib_tupW {ψ : LevelParam → Nat} {ρ : Nat → V} {A a b : V}
    (hA : A ∈ˢ (univ (lv ψ) : V)) (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    eqFib (consList [A, a] ρ) (tupW (lv ψ) [b]) = eqv a b := by
  unfold eqFib eqv
  refine truthVal_congr ?_
  show a = projS 0 (tupW (lv ψ) [b]) ↔ a = b
  by_cases hu : lv ψ = 0
  · rw [hu, univ_zero] at hA
    rw [hu, tupW_zero, eq_pt_of_mem_univZero hA ha, eq_pt_of_mem_univZero hA hb]
    show pt = sfst pt ↔ pt = pt
    rw [sfst_pt]
  · rw [tupW_pos hu]
    show a = sfst (spair b (mkTower [])) ↔ a = b
    rw [sfst_spair]

theorem foldl_app_pt_eq : ∀ (xs : List V), xs.foldl app (pt : V) = (pt : V)
  | [] => rfl
  | x :: xs => by simp only [List.foldl_cons, app_pt]; exact foldl_app_pt_eq xs

theorem eqLfp_clause {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    (hleaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (A a b : V), A ∈ˢ (univ (lv ψ) : V) →
      a ∈ˢ A → b ∈ˢ A → [A, a, b].foldl app (interp V ρ (acval nm ψ)) = eqv a b)
    (hctor : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), interp V ρ (acval cn ψ) = pt) :
    LfpClause acval (eqLfp (V := V) nm cn lv) where
  kN := Nat.le_refl 1
  idxOk := fun ψ ρp hs _ _ => by
    have hA : ρp 1 ∈ˢ (univ (lv ψ) : V) := by
      have := hs 1 (.sort (lv ψ)) rfl
      simpa using this
    exact ⟨⟨by simp, fun _ => hA, fun _ _ => trivial⟩, ⟨hA, fun _ _ => trivial⟩⟩
  maps := fun ψ ρp _ X _ _ _ =>
    graph_mem_famSpace fun _ _ => by
      show _ ∈ˢ (univ 0 : V); rw [univ_zero]; exact truthVal_mem_univZero _
  fitAcc := fun ψ ρp _ => ⟨empty, fun hw => absurd rfl hw, fun X _ c _ t j fs hf =>
    ⟨empty, fun _ => (0, pt, pt), empty_subset _, fun b hb => absurd hb (not_mem_empty b),
      fun Y _ _ => by
    have hfr : ∀ Z, (eqLfp (V := V) nm cn lv).frame ψ ρp Z 1 = ρp 0 := by
      intro Z; show consList [_] ρp 1 = ρp 0; rw [consList_cons, consList_nil]; rfl
    obtain ⟨hj, hsp, hidx⟩ := hf
    have hfs : fs = [] := spineFit_nil_iff.mp hsp
    subst hfs
    refine ⟨hj, trivial, fun l hl => ?_⟩
    obtain ⟨e, he, hv⟩ := hidx l hl
    refine ⟨e, he, ?_⟩
    have hl0 : l = 0 := Nat.lt_one_iff.mp hl
    subst hl0
    obtain rfl := Option.some.inj he.symm
    rw [consList_nil, interp_bvar, hfr] at hv ⊢
    exact hv⟩⟩
  fibre := fun ψ ρp _ X _ c _ t ht x => by
    have hfr : (eqLfp (V := V) nm cn lv).frame ψ ρp X 1 = ρp 0 := by
      show consList [_] ρp 1 = ρp 0; rw [consList_cons, consList_nil]; rfl
    have hfits : ∀ j fs, (j = 0 ∧ fs = [] ∧ ρp 0 = projS 0 t) ↔
        (eqLfp (V := V) nm cn lv).HFits ψ ρp X t c j fs := by
      intro j fs
      show (j = 0 ∧ fs = [] ∧ ρp 0 = projS 0 t) ↔ (j < 1 ∧ SpineFit _ [] fs ∧
        ∀ l, l < 1 → ∃ e, ([AnnotTerm.bvar 1] : List AnnotTerm)[l]? = some e ∧
          interp V (consList fs ((eqLfp (V := V) nm cn lv).frame ψ ρp X)) e = projS l t)
      rw [spineFit_nil_iff]
      constructor
      · rintro ⟨rfl, rfl, h⟩
        refine ⟨Nat.one_pos, rfl, fun l hl => ?_⟩
        obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
        refine ⟨_, rfl, ?_⟩
        rw [consList_nil, interp_bvar, hfr, h]
      · rintro ⟨hj, rfl, h⟩
        obtain ⟨e, he, hv⟩ := h 0 Nat.one_pos
        obtain rfl := Option.some.inj he.symm
        rw [consList_nil, interp_bvar, hfr] at hv
        exact ⟨Nat.lt_one_iff.mp hj, rfl, hv⟩
    show x ∈ˢ app (graph (eqFib ρp) _) t ↔ _
    rw [app_graph (show t ∈ˢ idxSet (lv ψ) ρp [.bvar 1] from ht)]
    unfold eqFib
    rw [mem_truthVal]
    exact ⟨fun ⟨h, hx⟩ => ⟨0, [], (hfits 0 []).mp ⟨rfl, rfl, h⟩, hx⟩,
      fun ⟨j, fs, hf, hx⟩ => ⟨((hfits j fs).mpr hf).2.2, hx⟩⟩
  leaf := fun mm hmm ψ ρ as is hsa hsi => by
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    match as, is, hsa, hsi with
    | [A, a], [b], ⟨hA, ha, _⟩, ⟨hb, _⟩ =>
      have hA' : A ∈ˢ (univ (lv ψ) : V) := by simpa using hA
      have ha' : a ∈ˢ A := by simpa [cons] using ha
      have hb' : b ∈ˢ A := by simpa [consList_cons, consList_nil, cons] using hb
      show ([A, a] ++ [b]).foldl app (interp V ρ (acval nm ψ))
        = app ((eqLfp (V := V) nm cn lv).carrier ψ (consList [A, a] ρ) 0) (tupW (lv ψ) [b])
      rw [app_eqLfp_carrier (tupW_mem (u := lv ψ) (show SpineFit (consList [A, a] ρ)
        [AnnotTerm.bvar 1] [b] from ⟨hb, trivial⟩)), eqFib_tupW hA' ha' hb']
      exact hleaf ψ ρ A a b hA' ha' hb'
  mkZero := fun _ _ _ _ _ => rfl
  mkInj := fun _ hw => absurd rfl hw
  injNePt := fun _ hw => absurd rfl hw
  fieldsOk := fun _ _ _ hw => absurd rfl hw
  ctor := fun _ _ _ ψ ρ as fs _ _ _ _ => by
    show (as ++ fs).foldl app (interp V ρ (acval cn ψ)) = pt
    rw [hctor]
    exact foldl_app_pt_eq _
  parsLen := fun _ _ _ => rfl
  parsSat := fun _ _ _ _ h => h
  parsSatInv := fun _ _ _ _ h => h
  resIdxFit := fun ψ ρp hs _ _ _ _ fs hsp => by
    have hfs : fs = [] := spineFit_nil_iff.mp hsp
    subst hfs
    have ha : ρp 0 ∈ˢ ρp 1 := by simpa using hs 0 (.bvar 0) rfl
    show SpineFit ρp [AnnotTerm.bvar 1]
      [interp V (consList [] ((eqLfp (V := V) nm cn lv).frame ψ ρp
        ((eqLfp (V := V) nm cn lv).carrier ψ ρp))) (.bvar 1)]
    refine ⟨?_, trivial⟩
    have hfr : (eqLfp (V := V) nm cn lv).frame ψ ρp
        ((eqLfp (V := V) nm cn lv).carrier ψ ρp) 1 = ρp 0 := by
      show consList [_] ρp 1 = ρp 0; rw [consList_cons, consList_nil]; rfl
    rw [consList_nil, interp_bvar, hfr, interp_bvar]
    exact ha

theorem eqLfp_reads {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hf : env.find? nm = some (.indInfo cv caps))
    (hty : ∀ ψ, denoteMeta acval env ψ 0 cv.type = some
      (.pi 0 1 (.sort (lv ψ)) (.pi 0 1 (.bvar 0) (.pi 0 1 (.bvar 1) (.sort 0))))) :
    LfpReads acval env (eqLfp (V := V) nm cn lv) :=
  LfpReads.of_eq fun mm hmm => by
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cv, caps, hf, fun ψ => ⟨[(0, 1, .sort (lv ψ)), (0, 1, .bvar 0), (0, 1, .bvar 1)],
      hty ψ, rfl, fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact Nat.one_ne_zero⟩⟩

theorem eqLfp_stored {env : Env md}
    (hT : ∃ cv caps, env.find? nm = some (.indInfo cv caps))
    (hC : ∃ cv nP nF, env.find? cn = some (.ctorInfo cv nP nF)) :
    LfpStored env (eqLfp (V := V) nm cn lv) := by
  refine ⟨rfl, fun mm hmm => ?_, fun _ _ _ _ => hC⟩
  obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
  exact hT

end EqLfp

/-! ## Generic `ModelExt` + `BasisInstallRun` transport for `EnvModelUEx` -/

section BasisTransport

variable {μ : CheckMode}

/-- Every `ModelExt` preserves `isSome` lookups and leaves of all previously stored constants. -/
theorem ModelExt.preserves_isSome_acval {env₁ env₂ : Env md} {mp₁ : EnvModelM V μ env₁}
    {mp₂ : EnvModelM V μ env₂} (hext : ModelExt mp₁ mp₂) :
    ∀ n, (env₁.find? n).isSome = true →
      (env₂.find? n).isSome = true ∧ mp₂.base2.acval n = mp₁.base2.acval n := by
  induction hext with
  | refl => intro _ h; exact ⟨h, rfl⟩
  | @step env₂ mp₂ c₀ A mp₃ _ hfresh _ _ hac ih =>
    intro n hn
    obtain ⟨h2, ha2⟩ := ih n hn
    have hne : c₀.name ≠ n := by
      intro heq; subst heq; rw [hfresh] at h2; simp at h2
    refine ⟨?_, ?_⟩
    · rw [Ix.Kernel.Env.find?_cons, if_neg hne]; exact h2
    · rw [hac, acvalWith_ne (fun h => hne h.symm), ha2]
  | swap _ hsome _ _ hac ih =>
    intro n hn
    obtain ⟨h2, ha2⟩ := ih n hn
    exact ⟨hsome n h2, by rw [hac, ha2]⟩

/-- Two `acval` valuations agreeing on every `env`-bound constant yield identical
`denoteMeta` readings on any `ConstsBound env` term. -/
theorem denoteMeta_acval_congr {acval₁ acval₂ : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hag : ∀ n, (env.find? n).isSome = true → acval₁ n = acval₂ n) :
    ∀ (d : Nat) (e : Expr md), ConstsBound env e →
      denoteMeta acval₁ env φ d e = denoteMeta acval₂ env φ d e
  | _, .bvar _, _ => by simp only [denoteMeta]
  | _, .sort _, _ => by simp only [denoteMeta]
  | _, .fvar _ _, _ => by simp only [denoteMeta]
  | _, .letE _ _ _ _, _ => by simp only [denoteMeta]
  | _, .const n us, hcb => by
    have hsome : (env.find? n).isSome = true := constsBound_const.mp hcb
    simp only [denoteMeta, hag n hsome]
  | d, .app f a, hcb => by
    obtain ⟨hf, ha⟩ := constsBound_app.mp hcb
    simp only [denoteMeta, denoteMeta_acval_congr hag d f hf, denoteMeta_acval_congr hag d a ha]
  | d, .lam ty body _, hcb => by
    obtain ⟨ht, hb⟩ := constsBound_lam.mp hcb
    simp only [denoteMeta, denoteMeta_acval_congr hag d ty ht,
      denoteMeta_acval_congr hag (d + 1) (body.instantiate1 (.fvar d ty))
        (ConstsBound.instantiate1 (constsBound_fvar.mpr ht) body 0 hb)]
  | d, .forallE ty body _, hcb => by
    obtain ⟨ht, hb⟩ := constsBound_forallE.mp hcb
    simp only [denoteMeta, denoteMeta_acval_congr hag d ty ht,
      denoteMeta_acval_congr hag (d + 1) (body.instantiate1 (.fvar d ty))
        (ConstsBound.instantiate1 (constsBound_fvar.mpr ht) body 0 hb)]
  | d, .proj sn i e', hcb => by
    have he := constsBound_proj.mp hcb
    simp only [denoteMeta, denoteMeta_acval_congr hag d e' he]
    cases hde : denoteMeta acval₂ env φ d e' with
    | none => rfl
    | some ea' =>
      cases hfp : env.findProj? sn i with
      | none => rfl
      | some entry =>
        simp only [projNodeAV?]
        split
        · rfl
        · cases hf : env.find? (projChainKey sn i) with
          | none => rfl
          | some _ =>
            simp only [hag (projChainKey sn i) (by rw [hf]; rfl)]
  | _, .lit l, _ => by
    cases l with
    | natVal n =>
      simp only [denoteMeta]
      cases hns : Ix.Kernel.natLitSupported env with
      | false => rfl
      | true =>
        have hnz : (env.find? natZeroName).isSome = true := by
          unfold Ix.Kernel.natLitSupported at hns
          simp only [Bool.and_eq_true] at hns
          cases hf : env.find? natZeroName with
          | none => simp [hf, Ix.Kernel.natZeroOk] at hns
          | some _ => rfl
        have hnsu : (env.find? natSuccName).isSome = true := by
          unfold Ix.Kernel.natLitSupported at hns
          simp only [Bool.and_eq_true] at hns
          cases hf : env.find? natSuccName with
          | none => simp [hf, Ix.Kernel.natSuccOk] at hns
          | some _ => rfl
        simp only [hag natZeroName hnz, hag natSuccName hnsu]
    | strVal s =>
      simp only [denoteMeta]
      cases hss : Ix.Kernel.strLitSupported env with
      | false => rfl
      | true =>
        have hns : Ix.Kernel.natLitSupported env = true := by
          unfold Ix.Kernel.strLitSupported at hss; simp only [Bool.and_eq_true] at hss; exact hss.1.1.1.1.1.1.1
        have hnz : (env.find? natZeroName).isSome = true := by
          unfold Ix.Kernel.natLitSupported at hns; simp only [Bool.and_eq_true] at hns
          cases hf : env.find? natZeroName with | none => simp [hf, Ix.Kernel.natZeroOk] at hns | some _ => rfl
        have hnsu : (env.find? natSuccName).isSome = true := by
          unfold Ix.Kernel.natLitSupported at hns; simp only [Bool.and_eq_true] at hns
          cases hf : env.find? natSuccName with | none => simp [hf, Ix.Kernel.natSuccOk] at hns | some _ => rfl
        have hso : (env.find? Ix.Kernel.stringOfListName).isSome = true := by
          unfold Ix.Kernel.strLitSupported at hss; simp only [Bool.and_eq_true] at hss
          cases hf : env.find? Ix.Kernel.stringOfListName with | none => simp [hf, Ix.Kernel.stringOfListTyOk] at hss | some _ => rfl
        have hln : (env.find? Ix.Kernel.listNilName).isSome = true := by
          unfold Ix.Kernel.strLitSupported at hss; simp only [Bool.and_eq_true] at hss
          cases hf : env.find? Ix.Kernel.listNilName with | none => simp [hf, Ix.Kernel.listNilTyOk] at hss | some _ => rfl
        have hlc : (env.find? Ix.Kernel.listConsName).isSome = true := by
          unfold Ix.Kernel.strLitSupported at hss; simp only [Bool.and_eq_true] at hss
          cases hf : env.find? Ix.Kernel.listConsName with | none => simp [hf, Ix.Kernel.listConsTyOk] at hss | some _ => rfl
        have hch : (env.find? Ix.Kernel.charName).isSome = true := by
          unfold Ix.Kernel.strLitSupported at hss; simp only [Bool.and_eq_true] at hss
          cases hf : env.find? Ix.Kernel.charName with | none => simp [hf, Ix.Kernel.charTyOk] at hss | some _ => rfl
        have hco : (env.find? Ix.Kernel.charOfNatName).isSome = true := by
          unfold Ix.Kernel.strLitSupported at hss; simp only [Bool.and_eq_true] at hss
          cases hf : env.find? Ix.Kernel.charOfNatName with | none => simp [hf, Ix.Kernel.charOfNatTyOk] at hss | some _ => rfl
        simp only [hag natZeroName hnz, hag natSuccName hnsu,
          hag Ix.Kernel.stringOfListName hso, hag Ix.Kernel.listNilName hln,
          hag Ix.Kernel.listConsName hlc, hag Ix.Kernel.charName hch,
          hag Ix.Kernel.charOfNatName hco]
termination_by _ e _ => e.sizeB
decreasing_by
  all_goals first
    | (simp [Ix.Kernel.Expr.sizeB]; omega)
    | (rw [Ix.Kernel.Expr.sizeB_instantiate1 _ rfl]; simp [Ix.Kernel.Expr.sizeB]; omega)
    | (simp [Ix.Kernel.Expr.sizeB])

/-- A single fresh non-`.projInfo` cons preserves `FindPreserved`, `LitGuardsMono`, `findProj? = none`. -/
theorem basisInstallRun_ext {env env₂ : Env md} :
    ∀ {bs : List (ConstantInfo md)},
      BasisInstallRun env bs env₂ →
      (∀ c ∈ bs, ∀ tbl, c ≠ .projInfo tbl) →
      FindPreserved env env₂ ∧ LitGuardsMono env env₂ ∧
        (∀ sn i, env.findProj? sn i = none → env₂.findProj? sn i = none)
  | [], h, _ => by
    subst h
    exact ⟨fun hf => hf, ⟨id, id⟩, fun _ _ h => h⟩
  | c :: bs, ⟨hf, hrest⟩, hntc => by
    have hfresh : env.find? c.name = none := Option.isNone_iff_eq_none.mp hf
    have h1 : FindPreserved env ⟨c :: env.consts⟩ := findPreserved_cons hfresh
    have h2 : LitGuardsMono env ⟨c :: env.consts⟩ := litGuardsMono_cons hfresh
    have h3 : ∀ sn i, env.findProj? sn i = none →
        (⟨c :: env.consts⟩ : Env md).findProj? sn i = none := by
      intro sn i hp
      unfold Ix.Kernel.Env.findProj? at hp ⊢
      rw [Ix.Kernel.Env.find?_cons]
      by_cases heq : c.name = Ix.Kernel.projTableName sn
      · rw [if_pos heq]
        cases hc : c with
        | projInfo tbl => exact absurd hc (hntc c (.head _) tbl)
        | _ => rfl
      · rw [if_neg heq]; exact hp
    obtain ⟨r1, r2, r3⟩ := basisInstallRun_ext hrest (fun x hx => hntc x (.tail _ hx))
    exact ⟨fun hf0 => r1 (h1 hf0),
      ⟨fun h => r2.1 (h2.1 h), fun h => r2.2 (h2.2 h)⟩,
      fun sn i hp => r3 sn i (h3 sn i hp)⟩

/-- Transport `EnvModelUEx` across an entire `BasisInstallRun` whose constants are non-`.projInfo`
and whose new inductives are either `quotName` or in `ex'`, and whose constructors do not target
previously recorded inductives. -/
def transportBasisRun {env env₂ : Env md} {bs : List (ConstantInfo md)} {ex' : List (Key md)}
    (u : EnvModelU V μ env) (mp₂ : EnvModelM V μ env₂)
    (hext : ModelExt u.mp mp₂)
    (hrun : BasisInstallRun env bs env₂)
    (hntc : ∀ c ∈ bs, ∀ tbl, c ≠ .projInfo tbl)
    (hback : ∀ n cv caps, env₂.find? n = some (.indInfo cv caps) → n ∉ ex' →
      n ≠ quotName → env.find? n = some (.indInfo cv caps))
    (hex' : ∀ n ∈ ex', env.find? n = none)
    (hnc : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k →
      uNestContainer env₂ (D.member c) = uNestContainer env (D.member c)) :
    EnvModelUEx V μ env₂ ex' :=
  u.transport mp₂
    (fun n ci hf _ => (basisInstallRun_ext hrun hntc).1 hf)
    (fun n ci hf _ => (ModelExt.preserves_isSome_acval hext n (by rw [hf]; rfl)).2)
    (fun n cv caps hf ψ ta hta => by
      obtain ⟨hF, hG, hP⟩ := basisInstallRun_ext hrun hntc
      have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k :=
        fun k hk => (ModelExt.preserves_isSome_acval hext k hk).2
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun n cv nP nF hf ψ ta hta => by
      obtain ⟨hF, hG, hP⟩ := basisInstallRun_ext hrun hntc
      have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k :=
        fun k hk => (ModelExt.preserves_isSome_acval hext k hk).2
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun n cv nP nF hf names B hB ψ d ta hta => by
      obtain ⟨hF, hG, hP⟩ := basisInstallRun_ext hrun hntc
      have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k :=
        fun k hk => (ModelExt.preserves_isSome_acval hext k hk).2
      have hcb := uNestCanonCrest_constsBound
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hB
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d B hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d B hcb hta)
    (fun n cv caps hf nP ty hty ψ d ta hta => by
      obtain ⟨hF, hG, hP⟩ := basisInstallRun_ext hrun hntc
      have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k :=
        fun k hk => (ModelExt.preserves_isSome_acval hext k hk).2
      have hcb := uInstPisWith_constsBound (uNestPhs_constsBound nP)
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hty
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d ty hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d ty hcb hta)
    (fun n cv caps hf hnex hq => ⟨hback n cv caps hf hnex hq, by simp⟩)
    (fun n hn => Or.inr (hex' n hn))
    hnc

/-- `uNestContainer` is preserved across a list of fresh constants whose constructors do not target `C`. -/
theorem uNestContainer_basisRun {env env₂ : Env md} {C : Key md}
    (hC : (env.find? C).isSome = true) :
    ∀ {bs : List (ConstantInfo md)},
      BasisInstallRun env bs env₂ →
      (∀ c ∈ bs, uCtorEntry C c = none) →
      uNestContainer env₂ C = uNestContainer env C
  | [], h, _ => by subst h; rfl
  | c :: bs, ⟨hf, hrest⟩, hno => by
    have hfresh : env.find? c.name = none := Option.isNone_iff_eq_none.mp hf
    have hC' : ((⟨c :: env.consts⟩ : Env md).find? C).isSome = true := by
      have hne : c.name ≠ C := by intro heq; subst heq; rw [hfresh] at hC; simp at hC
      rw [Ix.Kernel.Env.find?_cons, if_neg hne]; exact hC
    rw [uNestContainer_basisRun hC' hrest (fun x hx => hno x (.tail _ hx)),
      uNestContainer_cons hfresh hC (hno c (.head _))]

end BasisTransport

/-! ## `basisStepExtU`: all 6 `BasisKind`s extend `EnvModelU` and `ModelExt` -/

private theorem find?_cons_ne {env : Env md} {c : ConstantInfo md} {n : Key md}
    (hne : c.name ≠ n) : (⟨c :: env.consts⟩ : Env md).find? n = env.find? n := by
  rw [Ix.Kernel.Env.find?_cons, if_neg hne]

private theorem find?_cons_eq {env : Env md} {c : ConstantInfo md} {n : Key md}
    (heq : c.name = n) : (⟨c :: env.consts⟩ : Env md).find? n = some c := by
  subst heq; rw [Ix.Kernel.Env.find?_cons, if_pos rfl]

private theorem uCtorEntry_ne_of_head {C T : Key md} {c₀ : ConstantInfo md}
    {cv : ConstantVal md} {nPc nF : Nat}
    {bs : List (Expr md × Ix.Kernel.BinderMeta)} {body : Expr md} {us : List Level}
    (hc : c₀ = .ctorInfo cv nPc nF) (hs : cv.type.stripPis (nPc + nF) = some (bs, body))
    (hg : body.getAppFn = .const T us) (hne : C ≠ T) : uCtorEntry C c₀ = none := by
  cases hce : uCtorEntry C c₀ with
  | none => rfl
  | some _ => exact absurd (uCtorEntry_head hc hs hg (by rw [hce]; rfl)) hne

/-- **`basisStepExtU`**: every pinned basis declaration (`eqK`, `natK`, `punitK`,
`emptyK`, `falseK`, `quotK`) extends `EnvModelU V μ env` with a `ModelExt`,
recording the block's `LfpDatum` / `LfpClause` / `LfpStored` / `LfpReads` / `LfpCtorReads`
for all 5 container-capable basis inductives and preserving `u.lfpCover` across all 6. -/
theorem basisStepExtU {μ : CheckMode} {env env₂ : Env md} (u : EnvModelU V μ env)
    {kind : BasisKind} (h : DeclBasisRun env kind env₂) :
    ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  obtain ⟨mp₂, hext⟩ := basisStepExt u.mp h
  obtain ⟨_, hrun⟩ := h
  cases kind with
  | emptyK =>
    rw [show BasisKind.emptyK.declsA = [emptyA, emptyRecA] from rfl] at hrun
    obtain ⟨h1, h2, hnil⟩ := hrun
    subst hnil
    have hf1 : env.find? emptyName = none := Option.isNone_iff_eq_none.mp h1
    have hfindE : (⟨emptyRecA :: emptyA :: env.consts⟩ : Env md).find? emptyName = some emptyA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hD_leaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval emptyName ψ) = empty := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindE (by cases md <;> decide)
        (show pinnedStructT emptyName ψ = some (.const .empty [1]) by
          simp +decide [pinnedStructT])
      rw [hpin]; rfl
    let D := emptyLfp (V := V) (md := md) emptyName 1
    have hL : LfpClause mp₂.base2.acval D := emptyLfp_clause 1 hD_leaf
    have hst : LfpStored _ D := lfp0_stored ⟨_, _, hfindE⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
    have hrd : LfpReads mp₂.base2.acval _ D :=
      lfp0_reads hfindE fun _ => by
        show denoteMeta _ _ _ 0 (.sort (.succ .zero)) = some (.sort 1)
        simp [denoteMeta_sort, Level.eval]
    have hrdC : LfpCtorReads mp₂.base2.acval _ D :=
      lfp0_ctorReads hfindE
        (fun _ => by show denoteMeta _ _ _ 0 (.sort (.succ .zero)) = _; simp [denoteMeta_sort, Level.eval])
        (fun _ h => absurd h (Nat.not_lt_zero _))
    have hown : LfpOwn _ D :=
      lfpOwn_one (cs := []) rfl rfl hfindE rfl
        ⟨0, [], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        (fun nP' h => by cases h; exact ⟨List.nodup_nil, fun _ => rfl⟩)
        List.nodup_nil
        (fun _ _ h _ hj => by cases h; exact absurd hj (Nat.not_lt_zero _))
        ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
        (formerSort_of_stripPis (D := D) (c := 0) (nP := 0) (nI₀ := 0) (bs₀ := [])
          (s₀ := .succ .zero) rfl rfl (fun _ => rfl) (fun _ => rfl))
    have hall : ∀ mm, mm < D.k → ∀ cv caps,
        (⟨emptyRecA :: emptyA :: env.consts⟩ : Env md).find? (D.member mm) = some (.indInfo cv caps) →
        caps.all = D.names := by
      intro mm hmm cv caps hf
      obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      show _ = [emptyName]
      rw [show D.member 0 = emptyName from rfl, hfindE] at hf
      cases hf; rfl
    let uRaw : EnvModelUEx V μ _ [emptyName] :=
      transportBasisRun (bs := [emptyA, emptyRecA]) u mp₂ hext ⟨h1, h2, rfl⟩
        (fun c hc tbl heq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> exact nomatch heq)
        (fun n cv caps hf hnex _ => by
          rw [Ix.Kernel.Env.find?_cons] at hf
          split at hf
          · cases hf
          · rw [Ix.Kernel.Env.find?_cons] at hf
            split at hf
            · rename_i heq; exact absurd (heq ▸ List.mem_cons_self) hnex
            · exact hf)
        (fun n hn => by
          simp only [List.mem_singleton] at hn; subst hn; exact hf1)
        (fun D' hD' c hc => by
          obtain ⟨_, _, hfD⟩ := (u.lfp_ok D' hD').2.1.2.1 c hc
          exact uNestContainer_basisRun (by rw [hfD]; rfl) (bs := [emptyA, emptyRecA]) ⟨h1, h2, rfl⟩
            fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> rfl)
    have hfilt : ([emptyName] : List (Key md)).filter (fun n => !D.names.contains n) = [] := by
      simp [D, emptyLfp, lfp0]
    exact ⟨uRaw.addLfpEx D hL hst hrd hrdC (by simp [D, emptyLfp, lfp0]) rfl hall hown rfl hfilt, hext⟩
  | falseK =>
    rw [show BasisKind.falseK.declsA = [falseA, falseRecA] from rfl] at hrun
    obtain ⟨h1, h2, hnil⟩ := hrun
    subst hnil
    have hf1 : env.find? falseName = none := Option.isNone_iff_eq_none.mp h1
    have hfindF : (⟨falseRecA :: falseA :: env.consts⟩ : Env md).find? falseName = some falseA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hD_leaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval falseName ψ) = empty := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindF (by cases md <;> decide)
        (show pinnedStructT falseName ψ = some (.const .empty [0]) by
          simp +decide [pinnedStructT])
      rw [hpin]; rfl
    let D := emptyLfp (V := V) (md := md) falseName 0
    have hL : LfpClause mp₂.base2.acval D := emptyLfp_clause 0 hD_leaf
    have hst : LfpStored _ D := lfp0_stored ⟨_, _, hfindF⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
    have hrd : LfpReads mp₂.base2.acval _ D :=
      lfp0_reads hfindF fun _ => by
        show denoteMeta _ _ _ 0 (.sort .zero) = some (.sort 0)
        simp [denoteMeta_sort, Level.eval]
    have hrdC : LfpCtorReads mp₂.base2.acval _ D :=
      lfp0_ctorReads hfindF
        (fun _ => by show denoteMeta _ _ _ 0 (.sort .zero) = _; simp [denoteMeta_sort, Level.eval])
        (fun _ h => absurd h (Nat.not_lt_zero _))
    have hown : LfpOwn _ D :=
      lfpOwn_one (cs := []) rfl rfl hfindF rfl
        ⟨0, [], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        (fun nP' h => by cases h; exact ⟨List.nodup_nil, fun _ => rfl⟩)
        List.nodup_nil
        (fun _ _ h _ hj => by cases h; exact absurd hj (Nat.not_lt_zero _))
        ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
        (formerSort_of_stripPis (D := D) (c := 0) (nP := 0) (nI₀ := 0) (bs₀ := [])
          (s₀ := .zero) rfl rfl (fun _ => rfl) (fun _ => rfl))
    have hall : ∀ mm, mm < D.k → ∀ cv caps,
        (⟨falseRecA :: falseA :: env.consts⟩ : Env md).find? (D.member mm) = some (.indInfo cv caps) →
        caps.all = D.names := by
      intro mm hmm cv caps hf
      obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      rw [show D.member 0 = falseName from rfl, hfindF] at hf
      cases hf; rfl
    let uRaw : EnvModelUEx V μ _ [falseName] :=
      transportBasisRun (bs := [falseA, falseRecA]) u mp₂ hext ⟨h1, h2, rfl⟩
        (fun c hc tbl heq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> exact nomatch heq)
        (fun n cv caps hf hnex _ => by
          rw [Ix.Kernel.Env.find?_cons] at hf
          split at hf
          · cases hf
          · rw [Ix.Kernel.Env.find?_cons] at hf
            split at hf
            · rename_i heq; exact absurd (heq ▸ List.mem_cons_self) hnex
            · exact hf)
        (fun n hn => by
          simp only [List.mem_singleton] at hn; subst hn; exact hf1)
        (fun D' hD' c hc => by
          obtain ⟨_, _, hfD⟩ := (u.lfp_ok D' hD').2.1.2.1 c hc
          exact uNestContainer_basisRun (by rw [hfD]; rfl) (bs := [falseA, falseRecA]) ⟨h1, h2, rfl⟩
            fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> rfl)
    have hfilt : ([falseName] : List (Key md)).filter (fun n => !D.names.contains n) = [] := by
      simp [D, emptyLfp, lfp0]
    exact ⟨uRaw.addLfpEx D hL hst hrd hrdC (by simp [D, emptyLfp, lfp0]) rfl hall hown rfl hfilt, hext⟩
  | punitK =>
    rw [show BasisKind.punitK.declsA = [punitA, punitUnitA, punitRecA] from rfl] at hrun
    obtain ⟨h1, h2, h3, hnil⟩ := hrun
    subst hnil
    have hf1 : env.find? punitName = none := Option.isNone_iff_eq_none.mp h1
    have hfindP : (⟨punitRecA :: punitUnitA :: punitA :: env.consts⟩ : Env md).find? punitName =
        some punitA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hfindU : (⟨punitRecA :: punitUnitA :: punitA :: env.consts⟩ : Env md).find? punitUnitName =
        some punitUnitA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hD_leaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval punitName ψ) = unitSet := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindP (by cases md <;> decide)
        (show pinnedStructT punitName ψ = some (.const .punit [ψ uN]) by
          simp +decide [pinnedStructT])
      rw [hpin]; rfl
    have hD_unit : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval punitUnitName ψ) = pt := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindU (by cases md <;> decide)
        (show pinnedStructT punitUnitName ψ = some (.const .punitUnit [ψ uN]) by
          simp +decide [pinnedStructT])
      rw [hpin]; rfl
    let D := punitLfp (V := V) (md := md) punitName punitUnitName (fun ψ => ψ uN)
    have hL : LfpClause mp₂.base2.acval D := punitLfp_clause hD_leaf hD_unit
    have hst : LfpStored _ D := lfp0_stored ⟨_, _, hfindP⟩ (fun _ _ => ⟨_, _, _, hfindU⟩)
    have hPtype : ∀ ψ, denoteMeta mp₂.base2.acval
        ⟨punitRecA :: punitUnitA :: punitA :: env.consts⟩ ψ 0
        (punitA (md := md)).toConstantVal.type = some (.sort (ψ uN)) := fun ψ => by
      show denoteMeta _ _ ψ 0 (.sort (.param uN)) = some (.sort (ψ uN))
      simp [denoteMeta_sort, Level.eval]
    have hrd : LfpReads mp₂.base2.acval _ D := lfp0_reads hfindP hPtype
    have hrdC : LfpCtorReads mp₂.base2.acval _ D :=
      lfp0_ctorReads hfindP hPtype fun j hj => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        refine ⟨(punitUnitA (md := md)).toConstantVal, 0, hfindU, rfl, rfl,
          .fvar 0 (.sort .zero), ?_, rfl, fun ψ => ⟨rfl, [], ?_, rfl⟩⟩
        · show uNestCanonCrest [punitName] [.param uN] 0 (.const punitName [.param uN]) =
              some (.fvar 0 (.sort .zero))
          simp [uNestCanonCrest, uNestPhs, uInstPisWith, uReplaceApps, uAppHole?, uPhApp?, uNestCanonSub]
        · show denoteMeta _ _ ψ 1 (.fvar 0 (.sort .zero)) = some (.bvar 0)
          rw [denoteMeta_fvar]
    have hcs : [punitUnitName].filterMap
        (uCtorLook (⟨punitRecA :: punitUnitA :: punitA :: env.consts⟩ : Env md).find? punitName) =
        [((punitUnitA (md := md)).toConstantVal, 0, 0)] := by
      simp only [List.filterMap_cons, List.filterMap_nil, uCtorLook, hfindU, Option.bind_some]
      have hent : uCtorEntry punitName (punitUnitA (md := md)) =
          some ((punitUnitA (md := md)).toConstantVal, 0, 0) :=
        uCtorEntry_self (c₀ := punitUnitA) (cv := (punitUnitA (md := md)).toConstantVal) (nPc := 0) (nF := 0)
          (bs := []) (body := .const punitName [.param uN]) (us := [.param uN]) rfl rfl rfl
      rw [hent]
    have hown : LfpOwn _ D :=
      lfpOwn_one (cs := [((punitUnitA (md := md)).toConstantVal, 0, 0)]) rfl rfl hfindP hcs
        ⟨0, [((punitUnitA (md := md)).toConstantVal, 0)], rfl, rfl, fun j hj => by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact hfindU⟩
        (fun _ h => by simp [uNestPick] at h)
        (by show ([uN] : List LevelParam).Nodup; simp)
        (fun nP' L h j hj => by
          simp only [uNestPick, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
          exact ⟨[], [], rfl, fun _ => rfl⟩)
        ⟨rfl, fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl, fun _ => rfl⟩
        (formerSort_of_stripPis (D := D) (c := 0) (nP := 0) (nI₀ := 0) (bs₀ := [])
          (s₀ := .param uN) rfl rfl (fun _ => rfl) (fun _ => rfl))
    have hall : ∀ mm, mm < D.k → ∀ cv caps,
        (⟨punitRecA :: punitUnitA :: punitA :: env.consts⟩ : Env md).find? (D.member mm) =
          some (.indInfo cv caps) → caps.all = D.names := by
      intro mm hmm cv caps hf
      obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      rw [show D.member 0 = punitName from rfl, hfindP] at hf
      cases hf; rfl
    let uRaw : EnvModelUEx V μ _ [punitName] :=
      transportBasisRun (bs := [punitA, punitUnitA, punitRecA]) u mp₂ hext ⟨h1, h2, h3, rfl⟩
        (fun c hc tbl heq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> exact nomatch heq)
        (fun n cv caps hf hnex _ => by
          rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
          · cases hf
          · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
            · cases hf
            · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
              · rename_i heq; exact absurd (heq ▸ List.mem_cons_self) hnex
              · exact hf)
        (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hf1)
        (fun D' hD' c hc => by
          obtain ⟨_, _, hfD⟩ := (u.lfp_ok D' hD').2.1.2.1 c hc
          have hneP : D'.member c ≠ punitName := by
            intro heq; rw [heq, hf1] at hfD; exact nomatch hfD
          exact uNestContainer_basisRun (by rw [hfD]; rfl) (bs := [punitA, punitUnitA, punitRecA])
            ⟨h1, h2, h3, rfl⟩ fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · rfl
              · exact uCtorEntry_ne_of_head (c₀ := punitUnitA) (cv := (punitUnitA (md := md)).toConstantVal)
                  (nPc := 0) (nF := 0) (bs := []) (body := .const punitName [.param uN])
                  (us := [.param uN]) rfl rfl rfl hneP
              · rfl)
    have hfilt : ([punitName] : List (Key md)).filter (fun n => !D.names.contains n) = [] := by
      simp [D, punitLfp, lfp0]
    exact ⟨uRaw.addLfpEx D hL hst hrd hrdC (by simp [D, punitLfp, lfp0]) rfl hall hown rfl hfilt, hext⟩
  | natK =>
    rw [show BasisKind.natK.declsA = [natA, natZeroA, natSuccA, natRecA] from rfl] at hrun
    obtain ⟨h1, h2, h3, h4, hnil⟩ := hrun
    subst hnil
    have hf1 : env.find? natName = none := Option.isNone_iff_eq_none.mp h1
    have hfindN : (⟨natRecA :: natSuccA :: natZeroA :: natA :: env.consts⟩ : Env md).find? natName =
        some natA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hfindZ : (⟨natRecA :: natSuccA :: natZeroA :: natA :: env.consts⟩ : Env md).find? natZeroName =
        some natZeroA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hfindS : (⟨natRecA :: natSuccA :: natZeroA :: natA :: env.consts⟩ : Env md).find? natSuccName =
        some natSuccA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hD_leaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval natName ψ) = omega := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindN (by cases md <;> decide)
        (show pinnedStructT natName ψ = some (.const .nat []) by simp +decide [pinnedStructT])
      rw [hpin]; rfl
    have hD_zero : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval natZeroName ψ) = empty := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindZ (by cases md <;> decide)
        (show pinnedStructT natZeroName ψ = some (.const .natZero []) by simp +decide [pinnedStructT])
      rw [hpin]; simp [interp, bval, natzero]
    have hD_succ : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval natSuccName ψ) = natSuccV V := by
      intro ψ ρ
      have hpin := acval_basis_pinned (m := mp₂.base2) hfindS (by cases md <;> decide)
        (show pinnedStructT natSuccName ψ = some (.const .natSucc []) by simp +decide [pinnedStructT])
      rw [hpin]; rfl
    let D := natLfp (V := V) (md := md) natName natZeroName natSuccName
    have hL : LfpClause mp₂.base2.acval D := natLfp_clause hD_leaf hD_zero hD_succ
    have hst : LfpStored _ D := lfp0_stored ⟨_, _, hfindN⟩ fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ⟨_, _, _, hfindZ⟩
      · exact ⟨_, _, _, hfindS⟩
    have hNtype : ∀ ψ, denoteMeta mp₂.base2.acval
        ⟨natRecA :: natSuccA :: natZeroA :: natA :: env.consts⟩ ψ 0
        (natA (md := md)).toConstantVal.type = some (.sort 1) := fun ψ => by
      show denoteMeta _ _ ψ 0 (.sort (.succ .zero)) = some (.sort 1)
      simp [denoteMeta_sort, Level.eval]
    have hrd : LfpReads mp₂.base2.acval _ D := lfp0_reads hfindN hNtype
    have hrdC : LfpCtorReads mp₂.base2.acval _ D :=
      lfp0_ctorReads hfindN hNtype fun j hj => by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · refine ⟨(natZeroA (md := md)).toConstantVal, 0, hfindZ, rfl, rfl,
            .fvar 0 (.sort .zero), ?_, rfl, fun ψ => ⟨rfl, [], ?_, rfl⟩⟩
          · show uNestCanonCrest [natName] [] 0 (.const natName []) = some (.fvar 0 (.sort .zero))
            simp [uNestCanonCrest, uNestPhs, uInstPisWith, uReplaceApps, uAppHole?, uPhApp?, uNestCanonSub]
          · show denoteMeta _ _ ψ 1 (.fvar 0 (.sort .zero)) = some (.bvar 0)
            rw [denoteMeta_fvar]
        · refine ⟨(natSuccA (md := md)).toConstantVal, 1, hfindS, rfl, rfl,
            .forallE (.fvar 0 (.sort .zero)) (.fvar 0 (.sort .zero)) { pw := .never }, ?_, rfl,
            fun ψ => ⟨rfl, [(0, 1, .bvar 0)], ?_, rfl⟩⟩
          · show uNestCanonCrest [natName] [] 0
                (.forallE (.const natName []) (.const natName []) { pw := .never }) =
              some (.forallE (.fvar 0 (.sort .zero)) (.fvar 0 (.sort .zero)) { pw := .never })
            simp [uNestCanonCrest, uNestPhs, uInstPisWith, uReplaceApps, uAppHole?, uPhApp?, uNestCanonSub]
          · show denoteMeta _ _ ψ 1
                (.forallE (.fvar 0 (.sort .zero)) (.fvar 0 (.sort .zero)) { pw := .never }) =
              some (.pi 0 1 (.bvar 0) (.bvar 1))
            simp [denoteMeta_forallE, denoteMeta_fvar, Expr.instantiate1, pwBit_never]
    have hcs : [natZeroName, natSuccName].filterMap
        (uCtorLook (⟨natRecA :: natSuccA :: natZeroA :: natA :: env.consts⟩ : Env md).find? natName) =
        [((natZeroA (md := md)).toConstantVal, 0, 0), ((natSuccA (md := md)).toConstantVal, 0, 1)] := by
      simp only [List.filterMap_cons, List.filterMap_nil, uCtorLook, hfindZ, hfindS, Option.bind_some]
      have hz : uCtorEntry natName (natZeroA (md := md)) =
          some ((natZeroA (md := md)).toConstantVal, 0, 0) :=
        uCtorEntry_self (c₀ := natZeroA) (cv := (natZeroA (md := md)).toConstantVal) (nPc := 0) (nF := 0)
          (bs := []) (body := .const natName []) (us := []) rfl rfl rfl
      have hs : uCtorEntry natName (natSuccA (md := md)) =
          some ((natSuccA (md := md)).toConstantVal, 0, 1) :=
        uCtorEntry_self (c₀ := natSuccA) (cv := (natSuccA (md := md)).toConstantVal) (nPc := 0) (nF := 1)
          (bs := [(.const natName [], { pw := .never })]) (body := .const natName []) (us := []) rfl rfl rfl
      rw [hz, hs]
    have hown : LfpOwn _ D :=
      lfpOwn_one (cs := [((natZeroA (md := md)).toConstantVal, 0, 0),
          ((natSuccA (md := md)).toConstantVal, 0, 1)]) rfl rfl hfindN hcs
        ⟨0, [((natZeroA (md := md)).toConstantVal, 0), ((natSuccA (md := md)).toConstantVal, 1)],
          rfl, rfl, fun j hj => by
            simp only [List.length_cons, List.length_nil] at hj
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · exact hfindZ
            · exact hfindS⟩
        (fun _ h => by simp [uNestPick] at h)
        List.nodup_nil
        (fun nP' L h j hj => by
          simp only [uNestPick, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [List.length_map, List.length_cons, List.length_nil] at hj
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact ⟨[], [], rfl, fun _ => rfl⟩
          · exact ⟨[(.const natName [], { pw := .never })], [], rfl, fun _ => rfl⟩)
        ⟨rfl, fun j hj => by
          have hj2 : j < 2 := hj
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl, fun _ => rfl⟩
        (formerSort_of_stripPis (D := D) (c := 0) (nP := 0) (nI₀ := 0) (bs₀ := [])
          (s₀ := .succ .zero) rfl rfl (fun _ => rfl) (fun _ => rfl))
    have hall : ∀ mm, mm < D.k → ∀ cv caps,
        (⟨natRecA :: natSuccA :: natZeroA :: natA :: env.consts⟩ : Env md).find? (D.member mm) =
          some (.indInfo cv caps) → caps.all = D.names := by
      intro mm hmm cv caps hf
      obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      rw [show D.member 0 = natName from rfl, hfindN] at hf
      cases hf; rfl
    let uRaw : EnvModelUEx V μ _ [natName] :=
      transportBasisRun (bs := [natA, natZeroA, natSuccA, natRecA]) u mp₂ hext ⟨h1, h2, h3, h4, rfl⟩
        (fun c hc tbl heq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> exact nomatch heq)
        (fun n cv caps hf hnex _ => by
          rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
          · cases hf
          · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
            · cases hf
            · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
              · cases hf
              · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
                · rename_i heq; exact absurd (heq ▸ List.mem_cons_self) hnex
                · exact hf)
        (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hf1)
        (fun D' hD' c hc => by
          obtain ⟨_, _, hfD⟩ := (u.lfp_ok D' hD').2.1.2.1 c hc
          have hneN : D'.member c ≠ natName := by
            intro heq; rw [heq, hf1] at hfD; exact nomatch hfD
          exact uNestContainer_basisRun (by rw [hfD]; rfl) (bs := [natA, natZeroA, natSuccA, natRecA])
            ⟨h1, h2, h3, h4, rfl⟩ fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · rfl
              · exact uCtorEntry_ne_of_head (c₀ := natZeroA) (cv := (natZeroA (md := md)).toConstantVal)
                  (nPc := 0) (nF := 0) (bs := []) (body := .const natName []) (us := []) rfl rfl rfl hneN
              · exact uCtorEntry_ne_of_head (c₀ := natSuccA) (cv := (natSuccA (md := md)).toConstantVal)
                  (nPc := 0) (nF := 1) (bs := [(.const natName [], { pw := .never })])
                  (body := .const natName []) (us := []) rfl rfl rfl hneN
              · rfl)
    have hfilt : ([natName] : List (Key md)).filter (fun n => !D.names.contains n) = [] := by
      simp [D, natLfp, lfp0]
    exact ⟨uRaw.addLfpEx D hL hst hrd hrdC (by simp [D, natLfp, lfp0]) rfl hall hown rfl hfilt, hext⟩
  | eqK =>
    rw [show BasisKind.eqK.declsA = [eqA, eqReflA, eqRecA] from rfl] at hrun
    obtain ⟨h1, h2, h3, hnil⟩ := hrun
    subst hnil
    have hf1 : env.find? eqName = none := Option.isNone_iff_eq_none.mp h1
    have hfindEq : (⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ : Env md).find? eqName = some eqA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hfindRefl : (⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ : Env md).find? eqReflName =
        some eqReflA := by
      rw [Ix.Kernel.Env.find?_cons, if_neg (by cases md <;> decide),
        Ix.Kernel.Env.find?_cons, if_pos (by rfl)]
    have hEqLeaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (A a b : V), A ∈ˢ (univ (ψ uN) : V) →
        a ∈ˢ A → b ∈ˢ A → [A, a, b].foldl app (interp V ρ (mp₂.base2.acval eqName ψ)) = eqv a b := by
      intro ψ ρ A a b hA ha hb
      exact (mp₂.eq_law hfindEq ψ).1 ρ A a b hA ha hb
    have hEqReflLeaf : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        interp V ρ (mp₂.base2.acval eqReflName ψ) = pt := by
      intro ψ ρ
      obtain ⟨ta, hta⟩ := mp₂.type_reads eqReflA (Ix.Kernel.Semantics.Env.find?_mem hfindRefl) ψ
      have hmem := mp₂.mem_type eqReflA (Ix.Kernel.Semantics.Env.find?_mem hfindRefl) ψ ta hta ρ
      have htyEq : denoteMeta mp₂.base2.acval ⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ ψ 0
          (eqReflA (md := md)).toConstantVal.type =
          some (.pi 0 0 (.sort (ψ uN)) (.pi 0 0 (.bvar 0)
            (.app (.app (.app (mp₂.base2.acval eqName ψ) (.bvar 1)) (.bvar 0)) (.bvar 0)))) := by
        have hEc : ∀ d, denoteMeta mp₂.base2.acval ⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ ψ d
            (.const eqName [.param uN]) = some (mp₂.base2.acval eqName ψ) := by
          intro d
          rw [denoteMeta_const hfindEq (by rfl),
            show (eqA (md := md)).toConstantVal.levelParams = [uN] from rfl,
            show ([Level.param uN] : List Level) = List.map Level.param [uN] from rfl,
            Level.substFn_param_self ψ [uN]]
        rw [show (eqReflA (md := md)).toConstantVal.type
            = Expr.forallE (.sort (.param uN))
                (Expr.forallE (.bvar 0)
                  (.app (.app (.app (.const eqName [.param uN]) (.bvar 1)) (.bvar 0)) (.bvar 0))
                  { pw := .ifAllZero [] })
                { pw := .ifAllZero [] } from rfl]
        simp [denoteMeta_forallE, denoteMeta_sort, denoteMeta_app, denoteMeta_fvar,
          Expr.instantiate1, pwBit_ifAllZero_nil, hEc, Level.eval]
      rw [htyEq] at hta
      obtain rfl := Option.some.inj hta
      rw [interp_pi] at hmem
      exact eq_pt_of_mem_piR_zero hmem
    let D := eqLfp (V := V) (md := md) eqName eqReflName (fun ψ => ψ uN)
    have hL : LfpClause mp₂.base2.acval D := eqLfp_clause hEqLeaf hEqReflLeaf
    have hst : LfpStored _ D := eqLfp_stored ⟨_, _, hfindEq⟩ ⟨_, _, _, hfindRefl⟩
    have hEqType : ∀ ψ, denoteMeta mp₂.base2.acval ⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ ψ 0
        (eqA (md := md)).toConstantVal.type =
        some (.pi 0 1 (.sort (ψ uN)) (.pi 0 1 (.bvar 0) (.pi 0 1 (.bvar 1) (.sort 0)))) := fun ψ => by
      simp [eqA, ConstantInfo.toConstantVal, denoteMeta_forallE, denoteMeta_sort,
        denoteMeta_fvar, Expr.instantiate1, pwBit_never, Level.eval, uN]
    have hrd : LfpReads mp₂.base2.acval _ D := eqLfp_reads hfindEq hEqType
    have hrdC : LfpCtorReads mp₂.base2.acval ⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ D := by
      refine ⟨rfl, fun c hc j hj => ?_⟩
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      refine ⟨(eqReflA (md := md)).toConstantVal, 2, 0, hfindRefl, rfl, fun mm hmm => ?_,
        fun ψ dsC bodyC hden hle ρ hsat => ?_,
        .app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)), ?_, rfl, fun ψ => ?_⟩
      · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
        exact ⟨_, _, hfindEq, rfl⟩
      · have hEc : ∀ d, denoteMeta mp₂.base2.acval ⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ ψ d
            (.const eqName [.param uN]) = some (mp₂.base2.acval eqName ψ) := by
          intro d
          rw [denoteMeta_const hfindEq (by rfl),
            show (eqA (md := md)).toConstantVal.levelParams = [uN] from rfl,
            show ([Level.param uN] : List Level) = List.map Level.param [uN] from rfl,
            Level.substFn_param_self ψ [uN]]
        have hty : denoteMeta mp₂.base2.acval ⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ ψ 0
            (eqReflA (md := md)).toConstantVal.type =
            some (.pi 0 0 (.sort (ψ uN)) (.pi 0 0 (.bvar 0)
              (.app (.app (.app (mp₂.base2.acval eqName ψ) (.bvar 1)) (.bvar 0)) (.bvar 0)))) := by
          rw [show (eqReflA (md := md)).toConstantVal.type
              = Expr.forallE (.sort (.param uN))
                  (Expr.forallE (.bvar 0)
                    (.app (.app (.app (.const eqName [.param uN]) (.bvar 1)) (.bvar 0)) (.bvar 0))
                    { pw := .ifAllZero [] })
                  { pw := .ifAllZero [] } from rfl]
          simp [denoteMeta_forallE, denoteMeta_sort, denoteMeta_app, denoteMeta_fvar,
            Expr.instantiate1, pwBit_ifAllZero_nil, hEc, Level.eval]
        rw [hty] at hden
        have hpi := Option.some.inj hden
        match dsC, hle, hpi with
        | (_, _, t0) :: (_, _, t1) :: ds', _, hpi =>
          simp only [mkPisAV, AnnotTerm.pi.injEq] at hpi
          obtain ⟨_, _, ht0, _, _, ht1, _⟩ := hpi
          subst ht0; subst ht1
          simpa [D, eqLfp] using hsat
      · show uNestCanonCrest [eqName] [.param uN] 2 (eqReflA (md := md)).toConstantVal.type =
            some (.app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero)))
        rw [show (eqReflA (md := md)).toConstantVal.type
            = Expr.forallE (.sort (.param uN))
                (Expr.forallE (.bvar 0)
                  (.app (.app (.app (.const eqName [.param uN]) (.bvar 1)) (.bvar 0)) (.bvar 0))
                  { pw := .ifAllZero [] })
                { pw := .ifAllZero [] } from rfl]
        simp only [uNestCanonCrest, show uNestPhs (md := md) 2 = [.fvar 0 (.sort .zero), .fvar 1 (.sort .zero)] from rfl,
          uInstPisWith, Expr.instantiate1, Option.map_some]
        simp [uReplaceApps, uAppHole?, uPhApp?, uNestCanonSub]
      · refine ⟨rfl, rfl, [], [.pi 0 1 (.bvar 1) (.sort 0)], ?_, rfl, rfl, fun mm hmm => ?_, trivial⟩
        · show denoteMeta _ _ ψ 3 (.app (.fvar 2 (.sort .zero)) (.fvar 1 (.sort .zero))) =
              some (.app (.bvar 0) (.bvar 1))
          simp [denoteMeta_app, denoteMeta_fvar]
        · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
          refine ⟨(eqA (md := md)).toConstantVal, _, hfindEq, fun ty hty => ?_, fun ρp X hsat hX => ?_⟩
          · rw [show (eqA (md := md)).toConstantVal.type
                = Expr.forallE (.sort (.param uN))
                    (Expr.forallE (.bvar 0)
                      (Expr.forallE (.bvar 1) (.sort .zero) { pw := .never })
                      { pw := .never })
                    { pw := .never } from rfl,
              show uNestPhs (md := md) 2 = [.fvar 0 (.sort .zero), .fvar 1 (.sort .zero)] from rfl] at hty
            simp only [uInstPisWith, Expr.instantiate1, Option.some.injEq] at hty
            subst hty
            simp [denoteMeta_forallE, denoteMeta_fvar, denoteMeta_sort, Expr.instantiate1,
              pwBit_never, Level.eval]
          · show LfpDatum.holeVal D ψ ρp X 0 ∈ˢ interp V ρp (.pi 0 1 (.bvar 1) (.sort 0))
            rw [interp_pi, interp_bvar, piR_pos (by decide)]
            show lamR 1 (ρp 1) (fun b => app (X 0) (tupW (ψ uN) [b])) ∈ˢ _
            rw [lamR_pos (by decide)]
            refine graph_mem_piSet fun b hb => ?_
            rw [interp_sort]
            have hfit : SpineFit ρp [.bvar 1] [b] := ⟨by simpa using hb, trivial⟩
            exact famSpace_app (hX 0 Nat.one_pos) (tupW_mem hfit)
    have hcs : [eqReflName].filterMap
        (uCtorLook (⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ : Env md).find? eqName) =
        [((eqReflA (md := md)).toConstantVal, 2, 0)] := by
      simp only [List.filterMap_cons, List.filterMap_nil, uCtorLook, hfindRefl, Option.bind_some]
      have hent : uCtorEntry eqName (eqReflA (md := md)) =
          some ((eqReflA (md := md)).toConstantVal, 2, 0) :=
        uCtorEntry_self (c₀ := eqReflA) (cv := (eqReflA (md := md)).toConstantVal) (nPc := 2) (nF := 0)
          (bs := [(.sort (.param uN), { pw := .ifAllZero [] }), (.bvar 0, { pw := .ifAllZero [] })])
          (body := .app (.app (.app (.const eqName [.param uN]) (.bvar 1)) (.bvar 0)) (.bvar 0))
          (us := [.param uN]) rfl rfl rfl
      rw [hent]
    have hown : LfpOwn _ D :=
      lfpOwn_one (cs := [((eqReflA (md := md)).toConstantVal, 2, 0)]) rfl rfl hfindEq hcs
        ⟨2, [((eqReflA (md := md)).toConstantVal, 0)], rfl, rfl, fun j hj => by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact hfindRefl⟩
        (fun _ h => by simp [uNestPick] at h)
        (by show ([uN] : List LevelParam).Nodup; simp)
        (fun nP' L h j hj => by
          simp only [uNestPick, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
          exact ⟨[(.sort (.param uN), { pw := .ifAllZero [] }), (.bvar 0, { pw := .ifAllZero [] })],
            [.bvar 1, .bvar 0, .bvar 0], rfl, fun _ => rfl⟩)
        ⟨rfl, fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl, fun _ => rfl⟩
        (formerSort_of_stripPis (D := D) (c := 0) (nP := 2) (nI₀ := 1)
          (bs₀ := [(.sort (.param uN), { pw := .never }),
                   (.bvar 0, { pw := .never }),
                   (.bvar 1, { pw := .never })])
          (s₀ := .zero) rfl rfl (fun _ => rfl) (fun _ => rfl))
    have hall : ∀ mm, mm < D.k → ∀ cv caps,
        (⟨eqRecA :: eqReflA :: eqA :: env.consts⟩ : Env md).find? (D.member mm) =
          some (.indInfo cv caps) → caps.all = D.names := by
      intro mm hmm cv caps hf
      obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      rw [show D.member 0 = eqName from rfl, hfindEq] at hf
      cases hf; rfl
    let uRaw : EnvModelUEx V μ _ [eqName] :=
      transportBasisRun (bs := [eqA, eqReflA, eqRecA]) u mp₂ hext ⟨h1, h2, h3, rfl⟩
        (fun c hc tbl heq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> exact nomatch heq)
        (fun n cv caps hf hnex _ => by
          rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
          · cases hf
          · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
            · cases hf
            · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
              · rename_i heq; exact absurd (heq ▸ List.mem_cons_self) hnex
              · exact hf)
        (fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hf1)
        (fun D' hD' c hc => by
          obtain ⟨_, _, hfD⟩ := (u.lfp_ok D' hD').2.1.2.1 c hc
          have hneEq : D'.member c ≠ eqName := by
            intro heq; rw [heq, hf1] at hfD; exact nomatch hfD
          exact uNestContainer_basisRun (by rw [hfD]; rfl) (bs := [eqA, eqReflA, eqRecA])
            ⟨h1, h2, h3, rfl⟩ fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · rfl
              · exact uCtorEntry_ne_of_head (c₀ := eqReflA) (cv := (eqReflA (md := md)).toConstantVal)
                  (nPc := 2) (nF := 0)
                  (bs := [(.sort (.param uN), { pw := .ifAllZero [] }), (.bvar 0, { pw := .ifAllZero [] })])
                  (body := .app (.app (.app (.const eqName [.param uN]) (.bvar 1)) (.bvar 0)) (.bvar 0))
                  (us := [.param uN]) rfl rfl rfl hneEq
              · rfl)
    have hfilt : ([eqName] : List (Key md)).filter (fun n => !D.names.contains n) = [] := by
      simp [D, eqLfp]
    exact ⟨uRaw.addLfpEx D hL hst hrd hrdC (by simp [D, eqLfp]) rfl hall hown rfl hfilt, hext⟩
  | quotK =>
    rw [show BasisKind.quotK.declsA = [quotA, quotMkA, quotLiftA, quotIndA, quotSoundA] from rfl] at hrun
    obtain ⟨h1, h2, h3, h4, h5, hnil⟩ := hrun
    subst hnil
    have hf1 : env.find? quotName = none := Option.isNone_iff_eq_none.mp h1
    let u₂ : EnvModelU V μ _ :=
      transportBasisRun (bs := [quotA, quotMkA, quotLiftA, quotIndA, quotSoundA]) (ex' := [])
        u mp₂ hext ⟨h1, h2, h3, h4, h5, rfl⟩
        (fun c hc tbl heq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact nomatch heq)
        (fun n cv caps hf _ hq => by
          rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
          · cases hf
          · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
            · cases hf
            · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
              · cases hf
              · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
                · cases hf
                · rw [Ix.Kernel.Env.find?_cons] at hf; split at hf
                  · rename_i heq; exact absurd heq.symm hq
                  · exact hf)
        (fun _ hn => nomatch hn)
        (fun D' hD' c hc => by
          obtain ⟨_, _, hfD⟩ := (u.lfp_ok D' hD').2.1.2.1 c hc
          have hneQ : D'.member c ≠ quotName := by
            intro heq; rw [heq, hf1] at hfD; exact nomatch hfD
          exact uNestContainer_basisRun (by rw [hfD]; rfl)
            (bs := [quotA, quotMkA, quotLiftA, quotIndA, quotSoundA]) ⟨h1, h2, h3, h4, h5, rfl⟩
            fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · rfl
              · exact uCtorEntry_ne_of_head (c₀ := quotMkA) (cv := (quotMkA (md := md)).toConstantVal)
                  (nPc := 2) (nF := 1)
                  (bs := [(.sort (.param uN), { pw := .ifAllZero [uN] }),
                    (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero) { pw := .never })
                      { pw := .never }, { pw := .ifAllZero [uN] }),
                    (.bvar 1, { pw := .ifAllZero [uN] })])
                  (body := .app (.app (.const quotName [.param uN]) (.bvar 2)) (.bvar 1))
                  (us := [.param uN]) rfl rfl rfl hneQ
              · rfl
              · rfl
              · rfl)
    exact ⟨u₂, hext⟩

end Ix.Kernel.Model.Uniform
