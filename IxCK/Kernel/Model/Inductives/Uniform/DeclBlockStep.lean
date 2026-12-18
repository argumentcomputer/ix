module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecord
public import IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc
public import IxCK.Kernel.Model.Inductives.Uniform.RecLeaf
public import IxCK.Kernel.Model.Inductives.Uniform.Recursor
public import IxCK.Kernel.Model.Inductives.Uniform.SubstAV
public import IxCK.Kernel.Model.Inductives.TowerCons
public import IxCK.Kernel.Model.Inductives.DeclRecTwin
public import IxCK.Kernel.Model.Inductives.SumIntro
public import IxCK.Kernel.Model.Inductives.FixLeafOk
public import IxCK.Kernel.Model.Swap
public import IxCK.Kernel.Model.ThmVal
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Semantics.DenoteClosed

@[expose] public section

/-!
# Full ZFC model-extension theorem for uniform inductive blocks (`DeclBlockStep`)

Assembles the complete `W9 K3` Steps 1–2 ZFC model base for an arbitrary
`k`-member heterogeneous uniform inductive block over ANY `J : JudgementsW md`
(`rulesJW`, `rulesJNDW`, `runJW`):

1. **Generic `k`-member `lfpFam` former leaf (`uniformJointLfpAV`,
   `uniformFormerBodyAV`)**: spells the joint fixed point of an arbitrary
   `k`-member block with heterogeneous index arities/universes using ONLY
   existing `IxCK` `BConst`s (`BConst.lfpFam`, `BConst.psigma`,
   `BConst.psigmaMk`, `Tower.jointIdxAV`, `Tower.jointInjAV`), proving exact
   fibrewise identity with `LfpTuple.lfpTuple` via
   `SetModel.app_lfpFamSet_tagged_eq_lfpTuple`.
2. **Recursor leaf bridge (`uniformRecLeaf_closed_of_blockRecAVI`)**: lifts
   `RecLeaf.blockRecAVI` directly into `ConsHead` closedness + `WellDenotedV`
   obligations.
3. **Multi-member capability preservation (`capsOk_cons_uniform`)**: extends
   `StructCaps.capsOk_cons_native` to arbitrary `k`-member blocks cleanly.
4. **Four deterministic environment-extension stages**:
   * `stageUniformFormers` (`env → envAfterFormers`)
   * `stageUniformCtors` (`envAfterFormers → envAfterCtors`, establishing
     `LfpClause` via `PosTeleAcc.fitAcc_lfpTuple_fixed` / Brouwer-tree
     accessibility and recording the block in `EnvModelU`)
   * `stageUniformRecs` (`envAfterCtors → envAfterRecs`, discharging `CapsOk`
     via `capsOk_cons_rec_nonproj` and `RecRules` via `recRules_cons_rec`)
   * `stageUniformTables` (`envAfterRecs → envAfterTables`, via
     `declStep_preserves_of_tower_cons` and `ModelExt.step`)
5. **Top-level Wave W9-2 entry points**:
   * `declUniformBlockJ` (parametric over any `J : JudgementsW md`),
   * `declUniformBlock_rulesJW` (at `rulesJW`),
   * `declUniformBlock_rulesJNDW` (at `rulesJNDW`, via `of_rulesJNDW`),
   * `declUniformBlock_runJW` (at `runJW .verified F`, via `of_runJW`),
   * `blockModel_exists` (existential `EnvModelM` + `ModelExt` corollary).
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  IndCaps RecRule ProjEntry ProjTable EnvExt)

universe w

/-! ## Section 1: Generic `k`-member `lfpFam` former leaf (`uniformFormerBodyAV`) -/

section FormerLeaf

variable {V : Type w} [SetTheory V]

/-- Joint family space `jointIdxAV uI us Idss → Sort w`. -/
def uniformJointFamTyAV (uI w : Nat) (us : List Nat) (Idss : List (List AnnotTerm)) : AnnotTerm :=
  .pi uI (w + 1) (jointIdxAV uI us Idss) (.sort w)

/-- Joint monotone operator λ: `λ (X : jointIdx → Sort w) (t : jointIdx), stepBody`. -/
def uniformJointFunAV (uI w : Nat) (us : List Nat) (Idss : List (List AnnotTerm))
    (stepBody : AnnotTerm) : AnnotTerm :=
  .lam (Nat.max uI (w + 1)) (uniformJointFamTyAV uI w us Idss)
    (.lam (w + 1) ((jointIdxAV uI us Idss).liftN 1 0) stepBody)

/-- Joint least pre-fixed family `lfpFam.{uI, w} jointIdx jointFun` at the parameter frame. -/
def uniformJointLfpAV (uI w : Nat) (us : List Nat) (Idss : List (List AnnotTerm))
    (stepBody : AnnotTerm) : AnnotTerm :=
  AnnotTerm.mkAppN (.const .lfpFam [uI, w])
    [jointIdxAV uI us Idss, uniformJointFunAV uI w us Idss stepBody]

/-- Member `m`'s former body under its index binders `Idss[m]`:
`(uniformJointLfpAV ...).liftN nIdx_m 0 (jointInjAV ... (numeralAV m) (mkTowerGo u_m Idss[m]))`. -/
def uniformFormerBodyAV (uI w : Nat) (us : List Nat) (Idss : List (List AnnotTerm))
    (stepBody : AnnotTerm) (m : Nat) : AnnotTerm :=
  let Ids := Idss.getD m []
  .app ((uniformJointLfpAV uI w us Idss stepBody).liftN Ids.length 0)
    (jointInjAV uI us Idss Ids.length (numeralAV m) (mkTowerGo (us.getD m 0) Ids))

/-- Semantic family function `X ↦ λ t ∈ jointIdx, interp (cons t (cons X ρp)) stepBody`. -/
noncomputable def uniformJointFunV (uI w : Nat) (ρp : Nat → V) (us : List Nat)
    (Idss : List (List AnnotTerm)) (stepBody : AnnotTerm) : V :=
  let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
  lamR (Nat.max uI (w + 1)) (lfpFamSpace V w I) fun X =>
    lamR (w + 1) I fun t => interp V (cons t (cons X ρp)) stepBody

/-- Grading premise for the joint operator body `stepBody` at parameter frame `ρp`. -/
def JointStepOk (uI w : Nat) (ρp : Nat → V) (us : List Nat) (Idss : List (List AnnotTerm))
    (stepBody : AnnotTerm) : Prop :=
  let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
  ∀ X, X ∈ˢ lfpFamSpace V w I → ∀ t, t ∈ˢ I →
    interp V (cons t (cons X ρp)) stepBody ∈ˢ (univ w : V) ∧
    WellDenotedV V (cons t (cons X ρp)) stepBody

theorem uniformJointFamTyAV_facts {uI w : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} (h : CompIdxsOk uI ρp us Idss) :
    let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
    interp V ρp (uniformJointFamTyAV uI w us Idss) = lfpFamSpace V w I ∧
    lfpFamSpace V w I ∈ˢ (univ (Nat.max uI (w + 1)) : V) ∧
    WellDenotedV V ρp (uniformJointFamTyAV uI w us Idss) := by
  obtain ⟨hv, hu, hok, hval⟩ := jointIdxAV_facts h
  have huI : jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
      ∈ˢ (univ uI : V) := by rwa [← hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold uniformJointFamTyAV lfpFamSpace
    rw [interp_pi, hv]; rfl
  · unfold lfpFamSpace
    have := piR_mem_univ (u := uI) (v := w + 1) huI (fun _ _ => univ_mem_univ w)
    rwa [if_neg (Nat.succ_ne_zero w)] at this
  · unfold uniformJointFamTyAV
    rw [WellDenoted_pi]
    exact ⟨hok, fun _ _ => trivial⟩
  · unfold uniformJointFamTyAV
    rw [AnnotValid_pi]
    exact ⟨hval, fun _ _ => trivial, fun h0 => absurd h0 (Nat.succ_ne_zero w)⟩

theorem uniformJointFunV_mem {uI w : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {stepBody : AnnotTerm}
    (hstep : JointStepOk uI w ρp us Idss stepBody) :
    let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
    uniformJointFunV uI w ρp us Idss stepBody ∈ˢ lfpFamFunSpace V uI w I :=
  lamR_mem fun X hX => lamR_mem fun t ht => (hstep X hX t ht).1

theorem uniformJointFunV_app {uI w : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {stepBody : AnnotTerm}
    {X t : V}
    (hX : X ∈ˢ lfpFamSpace V w (jointIdxSet uI Idss.length
      (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))))
    (ht : t ∈ˢ jointIdxSet uI Idss.length
      (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))) :
    SetTheory.app (SetTheory.app (uniformJointFunV uI w ρp us Idss stepBody) X) t =
      interp V (cons t (cons X ρp)) stepBody := by
  unfold uniformJointFunV
  rw [app_lamR_pos (max_succ_ne_zero uI w) hX, app_lamR_pos (Nat.succ_ne_zero w) ht]

theorem uniformJointLfpAV_facts {uI w : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {stepBody : AnnotTerm}
    (h : CompIdxsOk uI ρp us Idss) (hstep : JointStepOk uI w ρp us Idss stepBody) :
    let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
    interp V ρp (uniformJointLfpAV uI w us Idss stepBody) =
      lfpFamSet w I (uniformJointFunV uI w ρp us Idss stepBody) ∧
    lfpFamSet w I (uniformJointFunV uI w ρp us Idss stepBody) ∈ˢ lfpFamSpace V w I ∧
    WellDenotedV V ρp (uniformJointLfpAV uI w us Idss stepBody) := by
  obtain ⟨hiv, hiu, hiok, hival⟩ := jointIdxAV_facts h
  obtain ⟨hfv, _, hfok, hfval⟩ := uniformJointFamTyAV_facts (w := w) h
  have hiu' : jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
      ∈ˢ (univ uI : V) := by rwa [← hiv]
  have hsh1 : ∀ X : V, shiftE 1 0 (cons X ρp) = ρp := fun X => by
    rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
  have hfunV : interp V ρp (uniformJointFunAV uI w us Idss stepBody) =
      uniformJointFunV uI w ρp us Idss stepBody := by
    unfold uniformJointFunAV uniformJointFunV
    rw [interp_lam, hfv]
    refine lamR_congr fun X _ => ?_
    rw [interp_lam, interp_liftN, hsh1, hiv]
  have hfunOk : WellDenotedV V ρp (uniformJointFunAV uI w us Idss stepBody) := by
    let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
    constructor
    · unfold uniformJointFunAV
      rw [WellDenoted_lam]
      refine ⟨hfok, fun X hX => ?_, fun _ => lfpFamSpace V w I, fun X hX => ?_,
        fun h0 => absurd h0 (max_succ_ne_zero uI w)⟩
      · rw [hfv] at hX
        rw [WellDenoted_lam]
        refine ⟨by rw [WellDenoted_liftN, hsh1]; exact hiok, fun t ht => ?_,
          fun _ => (univ w : V), fun t ht => ?_, fun h0 => absurd h0 (Nat.succ_ne_zero w)⟩
        · rw [interp_liftN, hsh1, hiv] at ht
          exact (hstep X hX t ht).2.1
        · rw [interp_liftN, hsh1, hiv] at ht
          exact (hstep X hX t ht).1
      · rw [hfv] at hX
        rw [interp_lam, interp_liftN, hsh1, hiv]
        exact lamR_mem fun t ht => (hstep X hX t ht).1
    · unfold uniformJointFunAV
      rw [AnnotValid_lam]
      refine ⟨hfval, fun X hX => ?_⟩
      rw [hfv] at hX
      rw [AnnotValid_lam]
      refine ⟨by rw [AnnotValid_liftN, hsh1]; exact hival, fun t ht => ?_⟩
      rw [interp_liftN, hsh1, hiv] at ht
      exact (hstep X hX t ht).2.2
  have hc : interp V ρp (.const .lfpFam [uI, w]) = lfpFamV V uI w := rfl
  refine ⟨?_, lfpFamSet_mem_space V w _ _, ?_, ?_⟩
  · show SetTheory.app (SetTheory.app (interp V ρp (.const .lfpFam [uI, w]))
      (interp V ρp (jointIdxAV uI us Idss)))
      (interp V ρp (uniformJointFunAV uI w us Idss stepBody)) = _
    rw [hc, hiv, hfunV]
    exact lfpFamV_app V hiu' (uniformJointFunV_mem hstep)
  · show WellDenoted V ρp (.app (.app (.const .lfpFam [uI, w]) _) _)
    let I := jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m []))
    rw [WellDenoted_app]
    refine ⟨?_, hfunOk.1, Nat.max uI (w + 1), lfpFamFunSpace V uI w I,
      fun _ => lfpFamSpace V w I, ?_, ?_, fun h0 => absurd h0 (max_succ_ne_zero uI w)⟩
    · rw [WellDenoted_app]
      refine ⟨trivial, hiok, Nat.max uI (w + 1), univ uI,
        fun I => piR (Nat.max uI (w + 1)) (lfpFamFunSpace V uI w I) fun _ => lfpFamSpace V w I,
        lfpFamV_mem V uI w, hiu, fun h0 => absurd h0 (max_succ_ne_zero uI w)⟩
    · show SetTheory.app (interp V ρp (.const .lfpFam [uI, w]))
        (interp V ρp (jointIdxAV uI us Idss)) ∈ˢ _
      rw [hc, hiv]
      exact app_mem_piR_pos (max_succ_ne_zero uI w) (lfpFamV_mem V uI w) hiu'
    · rw [hfunV]; exact uniformJointFunV_mem hstep
  · unfold uniformJointLfpAV
    refine mkAppN_validV (by simp) fun a ha => ?_
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact hival
    · exact hfunOk.2
    · exact nomatch ha

/-- **Fibrewise identity between `uniformFormerBodyAV` and `LfpTuple.lfpTuple`**:
using ONLY existing `IxCK` `BConst.lfpFam` + `Tower.jointIdxAV`/`jointInjAV`,
whenever `stepBody` matches a `k`-tuple operator `Φ` on every component `c < k`,
member `m`'s former body evaluates to `app (lfpTuple w k Is Φ m) (mkTower is)`,
inhabits `univ w`, and is `WellDenotedV` (both `WellDenoted` and `AnnotValid`). -/
theorem uniformFormerBodyAV_eq_lfpTuple {uI w m : Nat} {ρp : Nat → V}
    {us : List Nat} {Idss : List (List AnnotTerm)} {stepBody : AnnotTerm}
    {Φ : (Nat → V) → Nat → V} {is : List V}
    (h : CompIdxsOk uI ρp us Idss)
    (hstep : JointStepOk uI w ρp us Idss stepBody)
    (hm : m < Idss.length)
    (hsp : SpineFit ρp (Idss.getD m []) is)
    (hmatch : let Is := fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])
      ∀ G, G ∈ˢ famSpace w (jointIdxSet uI Idss.length Is) →
        ∀ c, c < Idss.length → ∀ t, t ∈ˢ Is c →
          interp V (cons (inj c t) (cons G ρp)) stepBody =
            SetTheory.app (Φ (unpackJoint Is G) c) t)
    (hΦext : let Is := fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])
      ∀ X Y, InTupleSpace w Idss.length Is X → InTupleSpace w Idss.length Is Y →
        (∀ c, c < Idss.length → X c = Y c) → ∀ c, c < Idss.length → Φ X c = Φ Y c) :
    let Is := fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])
    let tVal : V := if us.getD m 0 = 0 then pt else mkTower is
    interp V (consList is ρp) (uniformFormerBodyAV uI w us Idss stepBody m) =
      SetTheory.app (lfpTuple w Idss.length Is Φ m) tVal ∧
    interp V (consList is ρp) (uniformFormerBodyAV uI w us Idss stepBody m) ∈ˢ (univ w : V) ∧
    WellDenotedV V (consList is ρp) (uniformFormerBodyAV uI w us Idss stepBody m) := by
  let Is := fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])
  let I := jointIdxSet uI Idss.length Is
  let Ids := Idss.getD m []
  have hsh : shiftE Ids.length 0 (consList is ρp) = ρp := by
    rw [← hsp.length_eq]; exact shiftE_consList is ρp
  obtain ⟨hlv, hlm, hlok, hlval⟩ := uniformJointLfpAV_facts h hstep
  obtain ⟨_, hIdxOk, hIdxVal⟩ := h.2 m hm
  have hpayV : interp V (consList is ρp) (mkTowerGo (us.getD m 0) Ids) =
      tupW (us.getD m 0) is :=
    mkTowerGo_interp (fun _ => hIdxOk.2) hsp
  have hpayMem : interp V (consList is ρp) (mkTowerGo (us.getD m 0) Ids) ∈ˢ Is m := by
    rw [hpayV]; exact tupW_mem hsp
  have hpayOk : WellDenotedV V (consList is ρp) (mkTowerGo (us.getD m 0) Ids) :=
    ⟨mkTowerGo_wellDenoted hIdxOk.1 hsp, mkTowerGo_validV hIdxVal (fun _ => hIdxOk.2) hsp⟩
  obtain ⟨hinjV, hinjMem, hinjOk, hinjVal⟩ := jointInjAV_facts (V := V) (c := m)
    hsh h hm (interp_numeralAV m _) ⟨numeralAV_wellDenoted m _, numeralAV_validV m _⟩
    hpayMem hpayOk
  have hFmatch : ∀ G, G ∈ˢ famSpace w I → ∀ c, c < Idss.length → ∀ t, t ∈ˢ Is c →
      SetTheory.app (SetTheory.app (uniformJointFunV uI w ρp us Idss stepBody) G) (inj c t) =
        SetTheory.app (Φ (unpackJoint Is G) c) t := by
    intro G hG c hc t ht
    rw [uniformJointFunV_app (by rw [lfpFamSpace_eq]; exact hG) (inj_mem_jointIdxSet h.1 hc ht)]
    exact hmatch G hG c hc t ht
  have heq : interp V (consList is ρp) (uniformFormerBodyAV uI w us Idss stepBody m) =
      SetTheory.app (lfpTuple w Idss.length Is Φ m)
        (if us.getD m 0 = 0 then pt else mkTower is) := by
    unfold uniformFormerBodyAV
    rw [interp_app, interp_liftN, hsh, hlv, hinjV, hpayV]
    exact app_lfpFamSet_tagged_eq_lfpTuple h.1 hFmatch hΦext hm (by rwa [hpayV] at hpayMem)
  have hmemW : interp V (consList is ρp) (uniformFormerBodyAV uI w us Idss stepBody m) ∈ˢ (univ w : V) := by
    unfold uniformFormerBodyAV
    rw [interp_app, interp_liftN, hsh, hlv]
    exact app_mem_piR_pos (Nat.succ_ne_zero w) hlm hinjMem
  refine ⟨heq, hmemW, ?_, ?_⟩
  · unfold uniformFormerBodyAV
    rw [WellDenoted_app]
    refine ⟨by rw [WellDenoted_liftN, hsh]; exact hlok, hinjOk, w + 1, I, fun _ => (univ w : V),
      by rw [interp_liftN, hsh, hlv]; exact hlm, hinjMem, fun h0 => absurd h0 (Nat.succ_ne_zero w)⟩
  · unfold uniformFormerBodyAV
    rw [AnnotValid_app]
    exact ⟨by rw [AnnotValid_liftN, hsh]; exact hlval, hinjVal⟩

end FormerLeaf

/-! ## Section 2: Recursor leaf bridge, `acvalWithList`, `EnvWF`, `CapsOk`, and `EnvModelU` transport -/

section Helpers

variable {V : Type w} [SetTheory V] {μ : CheckMode}

private theorem term_bvarsBelow_mono (t : Term) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → Term.bvarsBelow k₁ t → Term.bvarsBelow k₂ t := by
  induction t with
  | bvar _ => intro _ _ hle h; exact Nat.lt_of_lt_of_le h hle
  | sort _ => intro _ _ _ _; trivial
  | const _ _ => intro _ _ _ _; trivial
  | prf => intro _ _ _ _; trivial
  | app _ _ ih1 ih2 => intro _ _ hle h; exact ⟨ih1 hle h.1, ih2 hle h.2⟩
  | lam _ _ ih1 ih2 => intro _ _ hle h; exact ⟨ih1 hle h.1, ih2 (Nat.succ_le_succ hle) h.2⟩
  | pi _ _ ih1 ih2 => intro _ _ hle h; exact ⟨ih1 hle h.1, ih2 (Nat.succ_le_succ hle) h.2⟩
  | eqE _ _ ih1 ih2 => intro _ _ hle h; exact ⟨ih1 hle h.1, ih2 hle h.2⟩
  | fst _ ih => intro _ _ hle h; exact ih hle h
  | snd _ ih => intro _ _ hle h; exact ih hle h
  | chain _ _ ih1 ih2 => intro _ _ hle h; exact ⟨fun m => ih1 m hle (h.1 m), ih2 hle h.2⟩
  | bgraph _ _ ih => intro _ _ hle h; exact ih hle h

/-- Closedness bridge from `Term.Closed e.erase` to `ConsHead`'s `liftN 1 k = e`. -/
theorem liftN_eq_self_of_closed {e : AnnotTerm} (hc : Term.Closed e.erase) (k : Nat) :
    e.liftN 1 k = e :=
  AnnotTerm.liftN_eq_self e (term_bvarsBelow_mono e.erase (Nat.zero_le k) hc) 1

/-- Connect `RecLeaf.blockRecAVI` directly to `ConsHead`'s closedness requirements. -/
theorem uniformRecLeaf_closed_of_blockRecAVI {s k : Nat} {T : Nat → AnnotTerm}
    {eqs : List AnnotTerm}
    (hT : ∀ mm, mm < k → Term.Closed (T mm).erase)
    (heq : ∀ e ∈ eqs, Term.bvarsBelow k e.erase) (mm : Nat) :
    Term.Closed (blockRecAVI s k T eqs mm).erase ∧
    ∀ j : Nat, (blockRecAVI s k T eqs mm).liftN 1 j = blockRecAVI s k T eqs mm :=
  have hc := blockRecAVI_closed hT heq mm
  ⟨hc, liftN_eq_self_of_closed hc⟩

/-- Fold `acvalWith` over a list of `(Key, leaf)` bindings (first element installed first). -/
def acvalWithList (base : Key md → (LevelParam → Nat) → AnnotTerm) :
    List (Key md × ((LevelParam → Nat) → AnnotTerm)) → Key md → (LevelParam → Nat) → AnnotTerm
  | [], n => base n
  | (k, A) :: rest, n => acvalWithList (acvalWith base k A) rest n

theorem acvalWithList_nil (base : Key md → (LevelParam → Nat) → AnnotTerm) :
    acvalWithList base [] = base := rfl

theorem acvalWithList_cons (base : Key md → (LevelParam → Nat) → AnnotTerm)
    (k : Key md) (A : (LevelParam → Nat) → AnnotTerm)
    (rest : List (Key md × ((LevelParam → Nat) → AnnotTerm))) :
    acvalWithList base ((k, A) :: rest) = acvalWithList (acvalWith base k A) rest := rfl

theorem acvalWithList_ne (base : Key md → (LevelParam → Nat) → AnnotTerm) :
    ∀ (xs : List (Key md × ((LevelParam → Nat) → AnnotTerm))) {n : Key md},
      (∀ p ∈ xs, p.1 ≠ n) → acvalWithList base xs n = base n
  | [], _, _ => rfl
  | (k, A) :: rest, n, hne => by
    rw [acvalWithList_cons,
      acvalWithList_ne (acvalWith base k A) rest (fun p hp => hne p (.tail _ hp)),
      acvalWith_ne (hne (k, A) (.head _)).symm]

/-- Transport `EnvModelUEx` across a single fresh cons step `c₀` whose crossing
condition holds on `env`. -/
def transportEnvModelUEx_cons {env : Env md} {ex ex' : List (Key md)}
    (u : EnvModelUEx V μ env ex)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    (mp' : EnvModelM V μ ⟨c₀ :: env.consts⟩)
    (hfresh : env.find? c₀.name = none)
    (hcross : ConsCrossEnv env c₀)
    (hac : mp'.base2.acval = acvalWith u.mp.base2.acval c₀.name A)
    (hex : ∀ n ∈ ex, n ∈ ex')
    (hni : ∀ cv caps, c₀ = .indInfo cv caps → c₀.name = Ix.Kernel.quotName ∨ c₀.name ∈ ex')
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ n = c₀.name)
    (hhead : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k → uCtorEntry (D.member c) c₀ = none) :
    EnvModelUEx V μ ⟨c₀ :: env.consts⟩ ex' :=
  u.transportCons mp' hfresh hcross hac hex hni hex' hhead

/-- Transport `EnvModelU` across a single fresh non-inductive, non-constructor cons step `c₀`
(`.recInfo` or `.projInfo`) whose crossing condition holds on `env`. -/
def transportEnvModelU_cons {env : Env md} (u : EnvModelU V μ env)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    (mp' : EnvModelM V μ ⟨c₀ :: env.consts⟩)
    (hfresh : env.find? c₀.name = none)
    (hcross : ConsCrossEnv env c₀)
    (hac : mp'.base2.acval = acvalWith u.mp.base2.acval c₀.name A)
    (hni : ∀ cv caps, c₀ ≠ .indInfo cv caps := by intro _ _ h; exact nomatch h)
    (hnc : ∀ cv nP nF, c₀ ≠ .ctorInfo cv nP nF := by intro _ _ _ h; exact nomatch h) :
    EnvModelU V μ ⟨c₀ :: env.consts⟩ :=
  transportEnvModelUEx_cons u mp' hfresh hcross hac
    (fun _ h => nomatch h)
    (fun cv caps h => absurd h (hni cv caps))
    (fun _ h => nomatch h)
    (fun _ _ _ _ => by
      cases c₀ with
      | ctorInfo cv nP nF => exact absurd rfl (hnc cv nP nF)
      | _ => rfl)

/-- Monotonicity of `recRuleKOf` under fresh lookups. -/
theorem recRuleKOf_mono {f g : Key md → Option (ConstantInfo md)}
    (hkeep : ∀ n ci, f n = some ci → g n = some ci) {ctor : Key md}
    (h : Ix.Kernel.recRuleKOf f ctor = true) : Ix.Kernel.recRuleKOf g ctor = true := by
  unfold Ix.Kernel.recRuleKOf at h ⊢
  cases hc : f ctor with
  | none => rw [hc] at h; exact nomatch h
  | some ci =>
    rw [hc] at h; rw [hkeep ctor ci hc]
    cases ci with
    | ctorInfo cvj _ cnF =>
      dsimp only at h ⊢
      split at h
      · rename_i T us _
        cases hT : f T with
        | none => rw [hT] at h; exact nomatch h
        | some ciT => rw [hT] at h; rw [hkeep T ciT hT]; exact h
      · exact nomatch h
    | _ => exact nomatch h

/-- Monotonicity of `recRuleEtaOf` under fresh lookups. -/
theorem recRuleEtaOf_mono {f g : Key md → Option (ConstantInfo md)}
    (hkeep : ∀ n ci, f n = some ci → g n = some ci) {recName ctor : Key md}
    (h : Ix.Kernel.recRuleEtaOf f recName ctor = true) :
    Ix.Kernel.recRuleEtaOf g recName ctor = true := by
  unfold Ix.Kernel.recRuleEtaOf at h ⊢
  cases hc : f ctor with
  | none => rw [hc] at h; exact nomatch h
  | some ci =>
    rw [hc] at h; rw [hkeep ctor ci hc]
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only at h ⊢
      split at h
      · rename_i T us _
        cases hT : f T with
        | none => rw [hT] at h; exact nomatch h
        | some ciT => rw [hT] at h; rw [hkeep T ciT hT]; exact h
      · exact nomatch h
    | _ => exact nomatch h

/-- Monotonicity of `TowerHead` under fresh lookups. -/
theorem towerHead_mono {env env' : Env md}
    (hkeep : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    {entry : ProjEntry md} (h : Ix.Kernel.TowerHead env entry) :
    Ix.Kernel.TowerHead env' entry := by
  obtain ⟨h1, h2, h3, ⟨cvT, caps, hfT, h4, h5⟩, ⟨cvC, hfC, h6, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, ⟨cvT, caps, hkeep _ _ hfT, h4, h5⟩, ⟨cvC, hkeep _ _ hfC, h6, h7⟩, ?_⟩
  rcases h8 with hle | ⟨cv, hf⟩
  · exact Or.inl hle
  · exact Or.inr ⟨cv, hkeep _ _ hf⟩

/-- **Multi-member `CapsOk` preservation** across any block former or constructor cons.
Generalizes `StructCaps.capsOk_cons_native` from a single family `T` to an arbitrary
predicate `inBlock : Key md → Prop` identifying the current block's member formers:
every pre-block stored family (`¬ inBlock T'`) transports verbatim via `hother`
(from `EtaFamiliesClosed`), and block members (`inBlock T'`) supply their own `CapsLawsAt`. -/
theorem capsOk_cons_uniform {env : Env md} (mp : EnvModelM V μ env)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    {inBlock : Key md → Prop}
    (hfresh : env.find? c₀.name = none)
    (hcross : ConsCrossEnv env c₀)
    (hpshape : c₀.name.isProjFnShape = false)
    (hkind : (∃ cvT caps, c₀ = .indInfo cvT caps ∧ inBlock c₀.name) ∨
      ∀ cv caps, c₀ ≠ .indInfo cv caps)
    (hother : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      env.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
      Ix.Kernel.reservedBasisNames.contains T' = false →
      caps'.eta = true →
      ∃ C cvC', caps'.etaCtor = some C ∧
        env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields))
    (m₂ : EnvModel V ⟨c₀ :: env.consts⟩)
    (hac : m₂.acval = acvalWith mp.base2.acval c₀.name A)
    (hblockLaws : ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
      inBlock T →
      (⟨c₀ :: env.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
      Ix.Kernel.reservedBasisNames.contains T = false →
      CapsLawsAt m₂ T cvT caps) :
    CapsOk m₂ := by
  have hdown : ∀ n : Key md, n ≠ c₀.name →
      (⟨c₀ :: env.consts⟩ : Env md).find? n = env.find? n := by
    intro n hn
    rw [Ix.Kernel.Env.find?_cons, if_neg (fun hh => hn hh.symm)]
  have hneT : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      (⟨c₀ :: env.consts⟩ : Env md).find? T' = some (.indInfo cvT' caps') →
      ¬ inBlock T' → T' ≠ c₀.name := by
    intro T' cvT' caps' hf hnb hh
    rcases hkind with ⟨cvT₀, caps₀, rfl, hin⟩ | hnotind
    · exact hnb (hh ▸ hin)
    · rw [hh, Ix.Kernel.Env.find?_cons_self] at hf
      exact hnotind cvT' caps' (Option.some.inj hf)
  constructor
  · intro T' cvT' caps' hf hcape hres hfam φ' C hC us hlen
    by_cases hin : inBlock T'
    · exact (hblockLaws T' cvT' caps' hin hf hres).1 hcape hfam φ' C hC us hlen
    have hnT' : T' ≠ c₀.name := hneT T' cvT' caps' hf hin
    have hfE : env.find? T' = some (.indInfo cvT' caps') := by
      rwa [hdown _ hnT'] at hf
    obtain ⟨C', cvC', hC', hfC'⟩ := hother T' cvT' caps' hfE hin hres hcape
    obtain rfl : C' = C := Option.some.inj (hC'.symm.trans hC)
    have hnC : C' ≠ c₀.name := fun hh => by rw [hh, hfresh] at hfC'; exact nomatch hfC'
    have hnP : ∀ j, j < caps'.etaFields → Ix.Kernel.projFnName T' j ≠ c₀.name := fun j _ hh => by
      have := projFnName_isProjFnShape T' j
      rw [hh, hpshape] at this
      exact nomatch this
    have hfam₀ : Ix.Kernel.EtaFamilyStored env T' caps' := by
      obtain ⟨C'', hC'', hCres, ⟨cvC'', hfC''⟩, hfP⟩ := hfam
      obtain rfl : C'' = C' := Option.some.inj (hC''.symm.trans hC')
      refine ⟨C'', hC'', hCres, ⟨cvC'', by rwa [hdown _ hnC] at hfC''⟩, fun j hj => ?_⟩
      obtain ⟨cv2, mI2, rP2, rules2, hf2⟩ := hfP j hj
      exact ⟨cv2, mI2, rP2, rules2, by rwa [hdown _ (hnP j hj)] at hf2⟩
    obtain ⟨TVa, hTVa, hokTVa, hlaw⟩ :=
      mp.caps_ok.1 T' cvT' caps' hfE hcape hres hfam₀ φ' C' hC' us hlen
    refine ⟨TVa, ?_, hokTVa, ?_⟩
    · rw [hac]
      exact denoteMeta_cons_mono hfresh
        ((hcross.typeOf hfE).instantiateLevelParams _ _) _ 0
        (constsBound_instType mp.base2.wf
          (Ix.Kernel.Semantics.Env.find?_mem hfE) us) hTVa
    · intro ρ ts rest x hlents hfit hmem
      rw [hac, acvalWith_ne hnT'] at hmem
      have hfab : etaFabArgsV
            (fun n => interp V ρ (m₂.acval n (Level.substFn φ' cvT'.levelParams us)))
            T' ts x caps'.etaFields
          = etaFabArgsV
            (fun n => interp V ρ (mp.base2.acval n (Level.substFn φ' cvT'.levelParams us)))
            T' ts x caps'.etaFields := by
        unfold etaFabArgsV projSpines
        refine congrArg _ (List.map_congr_left fun j hj => ?_)
        dsimp only
        rw [hac, acvalWith_ne (hnP j (List.mem_range.mp hj))]
      rw [hfab, hac, acvalWith_ne hnC]
      exact hlaw ρ ts rest x hlents hfit hmem
  · intro T' cvT' caps' hf hcapu hres φ' us hlen
    by_cases hin : inBlock T'
    · exact (hblockLaws T' cvT' caps' hin hf hres).2 hcapu φ' us hlen
    have hnT' : T' ≠ c₀.name := hneT T' cvT' caps' hf hin
    have hfE : env.find? T' = some (.indInfo cvT' caps') := by
      rwa [hdown _ hnT'] at hf
    obtain ⟨TVa, hTVa, hokTVa, hlaw⟩ := mp.caps_ok.2 T' cvT' caps' hfE hcapu hres φ' us hlen
    refine ⟨TVa, ?_, hokTVa, ?_⟩
    · rw [hac]
      exact denoteMeta_cons_mono hfresh
        ((hcross.typeOf hfE).instantiateLevelParams _ _) _ 0
        (constsBound_instType mp.base2.wf
          (Ix.Kernel.Semantics.Env.find?_mem hfE) us) hTVa
    · intro ρ ts rest x y hlents hfit hmx hmy
      rw [hac, acvalWith_ne hnT'] at hmx hmy
      exact hlaw ρ ts rest x y hlents hfit hmx hmy

end Helpers

/-! ## Section 3: Per-constant leaf certificates and the four deterministic stages -/

section Stages

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- Construct a `ConsHead` for a non-reserved `.indInfo` or `.ctorInfo`. -/
theorem consHead_of_member {env : Env md} {c₀ : ConstantInfo md}
    {A : (LevelParam → Nat) → AnnotTerm}
    (hwf : Ix.Kernel.EnvWF ⟨c₀ :: env.consts⟩)
    (hnres : Ix.Kernel.reservedBasisNames.contains c₀.name = false)
    (hknd : (∃ cv caps, c₀ = .indInfo cv caps) ∨ ∃ cv nP nF, c₀ = .ctorInfo cv nP nF)
    (hvclosed : ∀ ψ : LevelParam → Nat, Term.Closed (A ψ).erase) :
    ConsHead env c₀ A where
  wf := hwf
  vclosed := hvclosed
  pin := fun hres => absurd hres (by rw [hnres]; exact fun h => nomatch h)
  projTower := fun _ h => by rcases hknd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact nomatch h
  projTowerHead := fun _ h => by rcases hknd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact nomatch h
  ctorsHead := fun _ _ _ _ h => by rcases hknd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact nomatch h

/-- Construct a `ConsHead` for a non-reserved `.recInfo`. -/
theorem consHead_of_rec {env : Env md} {cvR : ConstantVal md} {mI rP : Nat}
    {rules : List (RecRule md)} {A : (LevelParam → Nat) → AnnotTerm}
    (hwf : Ix.Kernel.EnvWF ⟨.recInfo cvR mI rP rules :: env.consts⟩)
    (hnres : Ix.Kernel.reservedBasisNames.contains cvR.name = false)
    (hvclosed : ∀ ψ : LevelParam → Nat, Term.Closed (A ψ).erase)
    (hctors : ∀ r ∈ rules,
      Ix.Kernel.RuleCtorOk env.find? cvR mI rP r ∧
      (r.k = true → Ix.Kernel.recRuleKOf env.find? r.ctor = true) ∧
      (r.eta = true → Ix.Kernel.recRuleEtaOf env.find? cvR.name r.ctor = true)) :
    ConsHead env (.recInfo cvR mI rP rules) A where
  wf := hwf
  vclosed := hvclosed
  pin := fun hres => absurd hres (by
    show Ix.Kernel.reservedBasisNames.contains cvR.name = true → False
    rw [hnres]; exact fun h => nomatch h)
  projTower := fun _ h => nomatch h
  projTowerHead := fun _ h => nomatch h
  ctorsHead := fun cv2 mI2 rP2 rules2 heq => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
    exact hctors

/-- Single member-cons step (`.indInfo` or `.ctorInfo`) advancing `EnvModelUEx` + `ModelExt`. -/
theorem stepUniformMemberEx {env : Env md} {ex ex' : List (Key md)}
    (u : EnvModelUEx V μ env ex)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    (hfresh : env.find? c₀.name = none)
    (hnres : Ix.Kernel.reservedBasisNames.contains c₀.name = false)
    (hknd : (∃ cv caps, c₀ = .indInfo cv caps) ∨ ∃ cv nP nF, c₀ = .ctorInfo cv nP nF)
    (hwf : Ix.Kernel.EnvWF ⟨c₀ :: env.consts⟩)
    (hvclosed : ∀ ψ : LevelParam → Nat, Term.Closed (A ψ).erase)
    (hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ c₀.toConstantVal.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂)
    (hAwdV : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), WellDenotedV V ρ (A ψ))
    (htyMem : ∀ ψ : LevelParam → Nat,
      ∃ ta : AnnotTerm,
        denoteMeta (acvalWith u.mp.base2.acval c₀.name A) ⟨c₀ :: env.consts⟩ ψ 0
          c₀.toConstantVal.type = some ta ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
        (∀ ρ : Nat → V, interp V ρ (A ψ) ∈ˢ interp V ρ ta))
    (hcaps : ∀ m₂ : EnvModel V ⟨c₀ :: env.consts⟩,
      m₂.acval = acvalWith u.mp.base2.acval c₀.name A → CapsOk m₂)
    (hex : ∀ n ∈ ex, n ∈ ex')
    (hni : ∀ cv caps, c₀ = .indInfo cv caps → c₀.name = Ix.Kernel.quotName ∨ c₀.name ∈ ex')
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ n = c₀.name)
    (hhead : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k → uCtorEntry (D.member c) c₀ = none) :
    ∃ u' : EnvModelUEx V μ ⟨c₀ :: env.consts⟩ ex',
      u'.mp.base2.acval = acvalWith u.mp.base2.acval c₀.name A ∧
      ModelExt u.mp u'.mp ∧
      u'.lfpBlocks = u.lfpBlocks := by
  have hh := consHead_of_member hwf hnres hknd hvclosed
  obtain ⟨mp', hac'⟩ := declStep_preserves_of_ind_member_cons u.mp hfresh hnres hknd hh
    (fun ψ k => liftN_eq_self_of_closed (hvclosed ψ) k)
    hAparams
    (fun ψ ρ => (hAwdV ψ ρ).1)
    (fun ψ ρ => (hAwdV ψ ρ).2)
    (fun ψ => let ⟨ta, hta, _, _⟩ := htyMem ψ; ⟨ta, hta⟩)
    (fun ψ ta hta ρ => by
      obtain ⟨ta', hta', hok, _⟩ := htyMem ψ
      obtain rfl := Option.some.inj (hta'.symm.trans hta)
      exact hok ρ)
    (fun ψ ta hta ρ => by
      obtain ⟨ta', hta', _, hm⟩ := htyMem ψ
      obtain rfl := Option.some.inj (hta'.symm.trans hta)
      exact hm ρ)
    hcaps
  have hext : ModelExt u.mp mp' :=
    ModelExt.plain ModelExt.refl hac' hfresh
      (fun _ h => by rcases hknd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact nomatch h)
      (fun _ _ h => by rcases hknd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact nomatch h)
  exact ⟨transportEnvModelUEx_cons u mp' hfresh hh.projTower hac' hex hni hex' hhead,
    hac', hext, rfl⟩

/-- Single recursor-cons step (`.recInfo`) advancing `EnvModelU` + `ModelExt`,
with `CapsOk` discharged automatically by `capsOk_cons_rec_nonproj` and prefix
`RecRules` discharged automatically by `recRules_cons_rec`. -/
theorem stepUniformRec {env : Env md} (u : EnvModelU V μ env)
    {cvR : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    {A : (LevelParam → Nat) → AnnotTerm}
    (hfresh : env.find? cvR.name = none)
    (hnres : Ix.Kernel.reservedBasisNames.contains cvR.name = false)
    (hpshape : cvR.name.isProjFnShape = false)
    (hwf : Ix.Kernel.EnvWF ⟨.recInfo cvR mI rP rules :: env.consts⟩)
    (hctors : ∀ r ∈ rules,
      Ix.Kernel.RuleCtorOk env.find? cvR mI rP r ∧
      (r.k = true → Ix.Kernel.recRuleKOf env.find? r.ctor = true) ∧
      (r.eta = true → Ix.Kernel.recRuleEtaOf env.find? cvR.name r.ctor = true))
    (hvclosed : ∀ ψ : LevelParam → Nat, Term.Closed (A ψ).erase)
    (hAparams : ∀ ψ₁ ψ₂ : LevelParam → Nat,
      (∀ p ∈ cvR.levelParams, ψ₁ p = ψ₂ p) → A ψ₁ = A ψ₂)
    (hAwdV : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V), WellDenotedV V ρ (A ψ))
    (htyMem : ∀ ψ : LevelParam → Nat,
      ∃ ta : AnnotTerm,
        denoteMeta (acvalWith u.mp.base2.acval cvR.name A)
          ⟨.recInfo cvR mI rP rules :: env.consts⟩ ψ 0 cvR.type = some ta ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
        (∀ ρ : Nat → V, interp V ρ (A ψ) ∈ˢ interp V ρ ta))
    (hrules : ∀ m₂ : EnvModel V ⟨.recInfo cvR mI rP rules :: env.consts⟩,
      m₂.acval = acvalWith u.mp.base2.acval cvR.name A →
      ∀ φ : LevelParam → Nat, ∀ rl ∈ rules, Ix.Kernel.RecRule.fire rl ≠ .inert →
        RecRuleLaw m₂ φ cvR.name cvR mI rP rl) :
    ∃ u' : EnvModelU V μ ⟨.recInfo cvR mI rP rules :: env.consts⟩,
      u'.mp.base2.acval = acvalWith u.mp.base2.acval cvR.name A ∧
      ModelExt u.mp u'.mp ∧
      u'.lfpBlocks = u.lfpBlocks := by
  have hh := consHead_of_rec hwf hnres hvclosed hctors
  obtain ⟨mp', hac'⟩ := declStep_preserves_of_ind_rec_cons u.mp
    (c₀ := .recInfo cvR mI rP rules) (A := A) hfresh hnres ⟨cvR, mI, rP, rules, rfl⟩ hh
    (fun ψ k => liftN_eq_self_of_closed (hvclosed ψ) k)
    hAparams
    (fun ψ ρ => (hAwdV ψ ρ).1)
    (fun ψ ρ => (hAwdV ψ ρ).2)
    (fun ψ => let ⟨ta, hta, _, _⟩ := htyMem ψ; ⟨ta, hta⟩)
    (fun ψ ta hta ρ => by
      obtain ⟨ta', hta', hok, _⟩ := htyMem ψ
      obtain rfl := Option.some.inj (hta'.symm.trans hta)
      exact hok ρ)
    (fun ψ ta hta ρ => by
      obtain ⟨ta', hta', _, hm⟩ := htyMem ψ
      obtain rfl := Option.some.inj (hta'.symm.trans hta)
      exact hm ρ)
    (fun m₂ hm₂ => capsOk_cons_rec_nonproj u.mp hfresh hpshape m₂ hm₂)
    (fun m₂ hm₂ φ => recRules_cons_rec u.mp (c₀ := .recInfo cvR mI rP rules) hfresh rfl m₂ hm₂ φ (hrules m₂ hm₂ φ))
  have hext : ModelExt u.mp mp' := ModelExt.plain ModelExt.refl hac' hfresh
  exact ⟨transportEnvModelU_cons u mp' hfresh hh.projTower hac', hac', hext, rfl⟩

/-- Single tower-table cons step (`.projInfo tbl`) advancing `EnvModelU` + `ModelExt`. -/
theorem stepUniformTable {env : Env md} (u : EnvModelU V μ env)
    {tbl : ProjTable md}
    (hfresh : env.find? (ConstantInfo.projInfo tbl).name = none)
    (hnres : Ix.Kernel.reservedBasisNames.contains (ConstantInfo.projInfo tbl).name = false)
    (hwf : Ix.Kernel.EnvWF ⟨.projInfo tbl :: env.consts⟩)
    (hnp : ∀ i, NoProjEnv env tbl.structName i)
    (hhead : ∀ i, i < tbl.numFields →
      Ix.Kernel.TowerHead ⟨.projInfo tbl :: env.consts⟩ (tbl.entry i))
    (hlaw : ∀ m₂ : EnvModel V ⟨.projInfo tbl :: env.consts⟩,
      m₂.acval = acvalWith u.mp.base2.acval
        (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) →
      ∀ (φ : LevelParam → Nat) (i : Nat), i < tbl.numFields →
        TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i))
    (hthm : ∀ (cv : ConstantVal md) (v : Expr md),
      ConstantInfo.thmInfo cv v ∈ env.consts → ∀ i, Expr.NoProjAt tbl.structName i v) :
    ∃ u' : EnvModelU V μ ⟨.projInfo tbl :: env.consts⟩,
      u'.mp.base2.acval = acvalWith u.mp.base2.acval
        (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) ∧
      ModelExt u.mp u'.mp ∧
      u'.lfpBlocks = u.lfpBlocks := by
  obtain ⟨mp', hac'⟩ := declStep_preserves_of_tower_cons u.mp hfresh hnres hwf hnp hhead hlaw
  have hcross : ConsCrossEnv env (.projInfo tbl) := fun tbl' heq => by
    obtain rfl := ConstantInfo.projInfo.inj heq
    exact hnp
  have hext : ModelExt u.mp mp' :=
    ModelExt.step (c₀ := .projInfo tbl) ModelExt.refl hfresh
      (fun cv v hmem tbl' heq i => by
        obtain rfl := ConstantInfo.projInfo.inj heq
        exact hthm cv v hmem i)
      (fun _ _ h => nomatch h) hac'
  exact ⟨transportEnvModelU_cons u mp' hfresh hcross hac', hac', hext, rfl⟩

/-- Single tower-table cons step (`.projInfo tbl`) advancing `EnvModelU` without
requiring theorem-value projection checks (`ThmValOk`-free host fold variant). -/
theorem stepUniformTableNoExt {env : Env md} (u : EnvModelU V μ env)
    {tbl : ProjTable md}
    (hfresh : env.find? (ConstantInfo.projInfo tbl).name = none)
    (hnres : Ix.Kernel.reservedBasisNames.contains (ConstantInfo.projInfo tbl).name = false)
    (hwf : Ix.Kernel.EnvWF ⟨.projInfo tbl :: env.consts⟩)
    (hnp : ∀ i, NoProjEnv env tbl.structName i)
    (hhead : ∀ i, i < tbl.numFields →
      Ix.Kernel.TowerHead ⟨.projInfo tbl :: env.consts⟩ (tbl.entry i))
    (hlaw : ∀ m₂ : EnvModel V ⟨.projInfo tbl :: env.consts⟩,
      m₂.acval = acvalWith u.mp.base2.acval
        (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) →
      ∀ (φ : LevelParam → Nat) (i : Nat), i < tbl.numFields →
        TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i)) :
    ∃ u' : EnvModelU V μ ⟨.projInfo tbl :: env.consts⟩,
      u'.mp.base2.acval = acvalWith u.mp.base2.acval
        (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) ∧
      u'.lfpBlocks = u.lfpBlocks := by
  obtain ⟨mp', hac'⟩ := declStep_preserves_of_tower_cons u.mp hfresh hnres hwf hnp hhead hlaw
  have hcross : ConsCrossEnv env (.projInfo tbl) := fun tbl' heq => by
    obtain rfl := ConstantInfo.projInfo.inj heq
    exact hnp
  exact ⟨transportEnvModelU_cons u mp' hfresh hcross hac', hac', rfl⟩

/-! ### Stage folds across arbitrary lists of formers, constructors, recursors, and tables -/

/-- **Stage 1 (`stageUniformFormersEx`)**: folds `stepUniformMemberEx` + `capsOk_cons_uniform`
across any list of member formers, advancing `EnvModelUEx` (adding the member names to the
pending-exemption list `ex`) and chaining `ModelExt`. -/
theorem stageUniformFormersEx :
    ∀ {env : Env md} {ex : List (Key md)} (u : EnvModelUEx V μ env ex)
      (inBlock : Key md → Prop)
      (members : List (UniformMemberSpec md))
      (leaves : UniformMemberSpec md → (LevelParam → Nat) → AnnotTerm),
      (∀ mem ∈ members, inBlock mem.cv.name) →
      (∀ mem ∈ members, env.find? mem.cv.name = none) →
      ((members.map fun mem => mem.cv.name).Nodup) →
      (∀ mem ∈ members, Ix.Kernel.reservedBasisNames.contains mem.cv.name = false) →
      (∀ mem ∈ members, mem.cv.name.isProjFnShape = false) →
      (∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
        env.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
        Ix.Kernel.reservedBasisNames.contains T' = false →
        caps'.eta = true →
        ∃ C cvC', caps'.etaCtor = some C ∧
          env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields)) →
      (∀ mem ∈ members,
        mem.cv.type.hasFvar = false ∧
        mem.cv.type.allLevelParamsDefined mem.cv.levelParams = true ∧
        mem.cv.type.constsResolve env = true ∧
        mem.cv.type.looseBVarsBounded 0 = true ∧
        Ix.Kernel.IndCapsWF (.indInfo mem.cv mem.caps)) →
      (∀ mem ∈ members,
        (∀ ψ, Term.Closed (leaves mem ψ).erase) ∧
        (∀ ψ₁ ψ₂, (∀ p ∈ mem.cv.levelParams, ψ₁ p = ψ₂ p) → leaves mem ψ₁ = leaves mem ψ₂) ∧
        (∀ ψ ρ, WellDenotedV V ρ (leaves mem ψ))) →
      (∀ (pre : List (UniformMemberSpec md)) (mem : UniformMemberSpec md)
        (suf : List (UniformMemberSpec md)),
        members = pre ++ mem :: suf →
        let env₁ := consInfos env (pre.map UniformBlockSpec.memberInfo)
        let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun m' => (m'.cv.name, leaves m'))
        (∀ ψ, ∃ ta,
          denoteMeta (acvalWith ac₁ mem.cv.name (leaves mem))
            ⟨.indInfo mem.cv mem.caps :: env₁.consts⟩ ψ 0 mem.cv.type = some ta ∧
          (∀ ρ, WellDenotedV V ρ ta) ∧
          (∀ ρ, interp V ρ (leaves mem ψ) ∈ˢ interp V ρ ta)) ∧
        (∀ m₂ : EnvModel V ⟨.indInfo mem.cv mem.caps :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ mem.cv.name (leaves mem) →
          ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
            inBlock T →
            (⟨.indInfo mem.cv mem.caps :: env₁.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
            Ix.Kernel.reservedBasisNames.contains T = false →
            CapsLawsAt m₂ T cvT caps)) →
      ∃ u₁ : EnvModelUEx V μ (consInfos env (members.map UniformBlockSpec.memberInfo))
          ((members.map fun mem => mem.cv.name).reverse ++ ex),
        u₁.mp.base2.acval =
          acvalWithList u.mp.base2.acval (members.map fun m' => (m'.cv.name, leaves m')) ∧
        ModelExt u.mp u₁.mp ∧
        u₁.lfpBlocks = u.lfpBlocks
  | _, _, u, _, [], _, _, _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, ex, u, inBlock, mem :: rest, leaves, hin, hfr, hnd, hnres, hps, hother, hwfM, hleaf, hstep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? mem.cv.name = none := hfr mem (.head _)
    obtain ⟨hfv, hlps, hres, hlb, hcapsWF⟩ := hwfM mem (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.indInfo mem.cv mem.caps :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF hfv hlps (Ix.Kernel.Expr.constsResolve_mono hres) hlb
          (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) hcapsWF)
    obtain ⟨hvcl, hpar, hwdV⟩ := hleaf mem (.head _)
    obtain ⟨hty0, hbl0⟩ := hstep [] mem rest rfl
    have hcaps0 : ∀ m₂ : EnvModel V ⟨.indInfo mem.cv mem.caps :: env.consts⟩,
        m₂.acval = acvalWith u.mp.base2.acval mem.cv.name (leaves mem) → CapsOk m₂ :=
      fun m₂ hm₂ => capsOk_cons_uniform u.mp (c₀ := .indInfo mem.cv mem.caps) (A := leaves mem)
        (inBlock := inBlock) hfr0 (fun _ h => nomatch h) (hps mem (.head _))
        (Or.inl ⟨mem.cv, mem.caps, rfl, hin mem (.head _)⟩) hother m₂ hm₂ (hbl0 m₂ hm₂)
    obtain ⟨u0, hac0, hext0, hlfp0⟩ := stepUniformMemberEx (ex' := mem.cv.name :: ex) u
      (c₀ := .indInfo mem.cv mem.caps) (A := leaves mem)
      hfr0 (hnres mem (.head _)) (Or.inl ⟨mem.cv, mem.caps, rfl⟩)
      hwf0 hvcl hpar hwdV hty0 hcaps0
      (fun _ hn => List.mem_cons_of_mem _ hn)
      (fun _ _ _ => Or.inr List.mem_cons_self)
      (fun _ hn => (List.mem_cons.mp hn).elim Or.inr Or.inl)
      (fun _ _ _ _ => rfl)
    obtain ⟨u1, hac1, hext1, hlfp1⟩ := stageUniformFormersEx u0 inBlock rest leaves
      (fun m' hm' => hin m' (.tail _ hm'))
      (fun m' hm' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by change mem.cv.name = m'.cv.name at heq; rw [heq]; exact List.mem_map_of_mem hm') hnd.1
        · exact hfr m' (.tail _ hm'))
      hnd.2
      (fun m' hm' => hnres m' (.tail _ hm'))
      (fun m' hm' => hps m' (.tail _ hm'))
      (fun T' cvT' caps' hf hnb hres' heta => by
        have hne : (ConstantInfo.indInfo mem.cv mem.caps).name ≠ T' :=
          fun heq => hnb (heq ▸ hin mem (.head _))
        rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · next heq => exact absurd heq hne
        · obtain ⟨C, cvC', hC, hfC⟩ := hother T' cvT' caps' hf hnb hres' heta
          exact ⟨C, cvC', hC, Ix.Kernel.Env.find?_cons_of_fresh hfr0 hfC⟩)
      (fun m' hm' => by
        obtain ⟨a, b, c, d, e⟩ := hwfM m' (.tail _ hm')
        exact ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d, e⟩)
      (fun m' hm' => hleaf m' (.tail _ hm'))
      (fun pre m' suf heq => by
        have h := hstep (mem :: pre) m' suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, UniformBlockSpec.memberInfo, consInfos, acvalWithList] at h
        rwa [hac0])
    have hexEq : (rest.map fun mem => mem.cv.name).reverse ++ mem.cv.name :: ex =
        ((mem :: rest).map fun mem => mem.cv.name).reverse ++ ex := by
      simp [List.reverse_cons, List.append_assoc]
    have castEx : ∀ {ex₁ ex₂ : List (Key md)} (h : ex₁ = ex₂)
        (u' : EnvModelUEx V μ (consInfos env ((mem :: rest).map UniformBlockSpec.memberInfo)) ex₁),
        (h ▸ u' : EnvModelUEx V μ _ ex₂).mp = u'.mp ∧
        (h ▸ u' : EnvModelUEx V μ _ ex₂).lfpBlocks = u'.lfpBlocks := by
      intro ex₁ ex₂ h u'
      cases h
      exact ⟨rfl, rfl⟩
    have ⟨hmpC, hlfpC⟩ := castEx hexEq u1
    refine ⟨hexEq ▸ u1, ?_, ?_, ?_⟩
    · rw [hmpC, hac1, hac0]; rfl
    · rw [hmpC]; exact hext0.trans hext1
    · rw [hlfpC]; exact hlfp1.trans hlfp0

/-- **Stage 2 (`stageUniformCtorsLoopEx`)**: folds `stepUniformMemberEx` + `capsOk_cons_uniform`
across all block constructors (`envAfterFormers → envAfterCtors`), preserving `EnvModelUEx`
at the same pending-exemption list `ex` and chaining `ModelExt`. -/
theorem stageUniformCtorsLoopEx :
    ∀ {env : Env md} {ex : List (Key md)} (u : EnvModelUEx V μ env ex)
      (inBlock : Key md → Prop)
      (ctors : List (Nat × Nat × UniformCtorSpec md))
      (nP : Nat)
      (leaves : Nat × Nat × UniformCtorSpec md → (LevelParam → Nat) → AnnotTerm),
      (∀ e ∈ ctors, env.find? e.2.2.cv.name = none) →
      ((ctors.map fun e => e.2.2.cv.name).Nodup) →
      (∀ e ∈ ctors, Ix.Kernel.reservedBasisNames.contains e.2.2.cv.name = false) →
      (∀ e ∈ ctors, e.2.2.cv.name.isProjFnShape = false) →
      (∀ e ∈ ctors, ∀ T : Key md, T ∉ ex →
        uCtorEntry T (UniformBlockSpec.ctorInfo nP e.2.2) = none) →
      (∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
        env.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
        Ix.Kernel.reservedBasisNames.contains T' = false →
        caps'.eta = true →
        ∃ C cvC', caps'.etaCtor = some C ∧
          env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields)) →
      (∀ e ∈ ctors,
        e.2.2.cv.type.hasFvar = false ∧
        e.2.2.cv.type.allLevelParamsDefined e.2.2.cv.levelParams = true ∧
        e.2.2.cv.type.constsResolve env = true ∧
        e.2.2.cv.type.looseBVarsBounded 0 = true) →
      (∀ e ∈ ctors,
        (∀ ψ, Term.Closed (leaves e ψ).erase) ∧
        (∀ ψ₁ ψ₂, (∀ p ∈ e.2.2.cv.levelParams, ψ₁ p = ψ₂ p) → leaves e ψ₁ = leaves e ψ₂) ∧
        (∀ ψ ρ, WellDenotedV V ρ (leaves e ψ))) →
      (∀ (pre : List (Nat × Nat × UniformCtorSpec md)) (e : Nat × Nat × UniformCtorSpec md)
        (suf : List (Nat × Nat × UniformCtorSpec md)),
        ctors = pre ++ e :: suf →
        let env₁ := consInfos env (pre.map fun x => UniformBlockSpec.ctorInfo nP x.2.2)
        let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun x => (x.2.2.cv.name, leaves x))
        (∀ ψ, ∃ ta,
          denoteMeta (acvalWith ac₁ e.2.2.cv.name (leaves e))
            ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env₁.consts⟩ ψ 0 e.2.2.cv.type = some ta ∧
          (∀ ρ, WellDenotedV V ρ ta) ∧
          (∀ ρ, interp V ρ (leaves e ψ) ∈ˢ interp V ρ ta)) ∧
        (∀ m₂ : EnvModel V ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ e.2.2.cv.name (leaves e) →
          ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
            inBlock T →
            (⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env₁.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
            Ix.Kernel.reservedBasisNames.contains T = false →
            CapsLawsAt m₂ T cvT caps)) →
      ∃ u₂ : EnvModelUEx V μ (consInfos env (ctors.map fun e => UniformBlockSpec.ctorInfo nP e.2.2)) ex,
        u₂.mp.base2.acval =
          acvalWithList u.mp.base2.acval (ctors.map fun e => (e.2.2.cv.name, leaves e)) ∧
        ModelExt u.mp u₂.mp ∧
        u₂.lfpBlocks = u.lfpBlocks
  | _, _, u, _, [], _, _, _, _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, ex, u, inBlock, e :: rest, nP, leaves, hfr, hnd, hnres, hps, hhead, hother, hwfC, hleaf, hstep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? e.2.2.cv.name = none := hfr e (.head _)
    obtain ⟨hfv, hlps, hres, hlb⟩ := hwfC e (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF hfv hlps (Ix.Kernel.Expr.constsResolve_mono hres) hlb
          (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
          (fun _ _ h => nomatch h))
    obtain ⟨hvcl, hpar, hwdV⟩ := hleaf e (.head _)
    obtain ⟨hty0, hbl0⟩ := hstep [] e rest rfl
    have hcaps0 : ∀ m₂ : EnvModel V ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env.consts⟩,
        m₂.acval = acvalWith u.mp.base2.acval e.2.2.cv.name (leaves e) → CapsOk m₂ :=
      fun m₂ hm₂ => capsOk_cons_uniform u.mp (c₀ := .ctorInfo e.2.2.cv nP e.2.2.nF) (A := leaves e)
        (inBlock := inBlock) hfr0 (fun _ h => nomatch h) (hps e (.head _))
        (Or.inr fun _ _ h => nomatch h) hother m₂ hm₂ (hbl0 m₂ hm₂)
    obtain ⟨u0, hac0, hext0, hlfp0⟩ := stepUniformMemberEx (ex' := ex) u
      (c₀ := .ctorInfo e.2.2.cv nP e.2.2.nF) (A := leaves e)
      hfr0 (hnres e (.head _)) (Or.inr ⟨e.2.2.cv, nP, e.2.2.nF, rfl⟩)
      hwf0 hvcl hpar hwdV hty0 hcaps0
      (fun _ hn => hn)
      (fun _ _ h => nomatch h)
      (fun _ hn => Or.inl hn)
      (fun D hD c hc => hhead e (.head _) (D.member c) (u.lfpCover.fresh D hD c hc))
    obtain ⟨u1, hac1, hext1, hlfp1⟩ := stageUniformCtorsLoopEx u0 inBlock rest nP leaves
      (fun e' he' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by change e.2.2.cv.name = e'.2.2.cv.name at heq; rw [heq]; exact List.mem_map_of_mem he') hnd.1
        · exact hfr e' (.tail _ he'))
      hnd.2
      (fun e' he' => hnres e' (.tail _ he'))
      (fun e' he' => hps e' (.tail _ he'))
      (fun e' he' => hhead e' (.tail _ he'))
      (fun T' cvT' caps' hf hnb hres' heta => by
        rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch Option.some.inj hf
        · obtain ⟨C, cvC', hC, hfC⟩ := hother T' cvT' caps' hf hnb hres' heta
          exact ⟨C, cvC', hC, Ix.Kernel.Env.find?_cons_of_fresh hfr0 hfC⟩)
      (fun e' he' => by
        obtain ⟨a, b, c, d⟩ := hwfC e' (.tail _ he')
        exact ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d⟩)
      (fun e' he' => hleaf e' (.tail _ he'))
      (fun pre e' suf heq => by
        have h := hstep (e :: pre) e' suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, UniformBlockSpec.ctorInfo, consInfos, acvalWithList] at h
        rwa [hac0])
    refine ⟨u1, ?_, hext0.trans hext1, hlfp1.trans hlfp0⟩
    rw [hac1, hac0]; rfl

/-- **Stage 3 (`stageUniformRecs`)**: folds `stepUniformRec` across all block
recursors (`envAfterCtors → envAfterRecs`), preserving `EnvModelU` and `ModelExt`. -/
theorem stageUniformRecs :
    ∀ {env : Env md} (u : EnvModelU V μ env)
      (recs : List (UniformRecSpec md))
      (leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm),
      (∀ r ∈ recs, env.find? r.cv.name = none) →
      ((recs.map fun r => r.cv.name).Nodup) →
      (∀ r ∈ recs, Ix.Kernel.reservedBasisNames.contains r.cv.name = false) →
      (∀ r ∈ recs, r.cv.name.isProjFnShape = false) →
      (∀ r ∈ recs,
        r.cv.type.hasFvar = false ∧
        r.cv.type.allLevelParamsDefined r.cv.levelParams = true ∧
        r.cv.type.constsResolve env = true ∧
        r.cv.type.looseBVarsBounded 0 = true ∧
        ∀ rl ∈ r.rules,
          (Ix.Kernel.RecRule.rhs rl).hasFvar = false ∧
          (Ix.Kernel.RecRule.rhs rl).allLevelParamsDefined r.cv.levelParams = true ∧
          (Ix.Kernel.RecRule.rhs rl).constsResolve env = true ∧
          (Ix.Kernel.RecRule.rhs rl).looseBVarsBounded 0 = true ∧
          ∀ lvls pins, Ix.Kernel.RecRule.fire rl = .nested lvls pins →
            r.numRecParams ≤ r.majorIdx ∧
            (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
            (∀ pin ∈ pins, pin.hasFvar = false ∧
              pin.allLevelParamsDefined r.cv.levelParams = true ∧
              pin.constsResolve env = true ∧
              pin.looseBVarsBounded r.numRecParams = true) ∧
            ∃ pre dom body bm D,
              r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
              dom.getAppFn = .const D lvls ∧
              dom.getAppArgs =
                pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
                  (List.range (r.majorIdx - r.numRecParams)).map
                    (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i))) →
      (∀ r ∈ recs, ∀ rl ∈ r.rules,
        Ix.Kernel.RuleCtorOk env.find? r.cv r.majorIdx r.numRecParams rl ∧
        (rl.k = true → Ix.Kernel.recRuleKOf env.find? rl.ctor = true) ∧
        (rl.eta = true → Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor = true)) →
      (∀ r ∈ recs,
        (∀ ψ, Term.Closed (leaves r ψ).erase) ∧
        (∀ ψ₁ ψ₂, (∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) → leaves r ψ₁ = leaves r ψ₂) ∧
        (∀ ψ ρ, WellDenotedV V ρ (leaves r ψ))) →
      (∀ (pre : List (UniformRecSpec md)) (r : UniformRecSpec md)
        (suf : List (UniformRecSpec md)),
        recs = pre ++ r :: suf →
        let env₁ := consInfos env (pre.map UniformBlockSpec.recInfo)
        let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun r' => (r'.cv.name, leaves r'))
        (∀ ψ, ∃ ta,
          denoteMeta (acvalWith ac₁ r.cv.name (leaves r))
            ⟨.recInfo r.cv r.majorIdx r.numRecParams r.rules :: env₁.consts⟩ ψ 0 r.cv.type = some ta ∧
          (∀ ρ, WellDenotedV V ρ ta) ∧
          (∀ ρ, interp V ρ (leaves r ψ) ∈ˢ interp V ρ ta)) ∧
        (∀ m₂ : EnvModel V ⟨.recInfo r.cv r.majorIdx r.numRecParams r.rules :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ r.cv.name (leaves r) →
          ∀ φ : LevelParam → Nat, ∀ rl ∈ r.rules, Ix.Kernel.RecRule.fire rl ≠ .inert →
            RecRuleLaw m₂ φ r.cv.name r.cv r.majorIdx r.numRecParams rl)) →
      ∃ u₃ : EnvModelU V μ (consInfos env (recs.map UniformBlockSpec.recInfo)),
        u₃.mp.base2.acval =
          acvalWithList u.mp.base2.acval (recs.map fun r' => (r'.cv.name, leaves r')) ∧
        ModelExt u.mp u₃.mp ∧
        u₃.lfpBlocks = u.lfpBlocks
  | _, u, [], _, _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, u, r :: rest, leaves, hfr, hnd, hnres, hpshape, hwfR, hctors, hleaf, hstep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? r.cv.name = none := hfr r (.head _)
    obtain ⟨hfv, hlps, hres, hlb, hrlWF⟩ := hwfR r (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.recInfo r.cv r.majorIdx r.numRecParams r.rules :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF hfv hlps (Ix.Kernel.Expr.constsResolve_mono hres) hlb
          (fun _ _ _ h => nomatch h)
          (fun cv' mI' rP' rules' heq rl hrl => by
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
            obtain ⟨a, b, c, d, hnest⟩ := hrlWF rl hrl
            refine ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d, fun lvls pins hfire => ?_⟩
            obtain ⟨h1, h2, h3, h4⟩ := hnest lvls pins hfire
            exact ⟨h1, h2, fun pin hp =>
              let ⟨p1, p2, p3, p4⟩ := h3 pin hp
              ⟨p1, p2, Ix.Kernel.Expr.constsResolve_mono p3, p4⟩, h4⟩)
          (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
          (fun _ _ h => nomatch h))
    obtain ⟨hvcl, hpar, hwdV⟩ := hleaf r (.head _)
    obtain ⟨hty0, hrules0⟩ := hstep [] r rest rfl
    obtain ⟨u0, hac0, hext0, hbl0⟩ := stepUniformRec u
      (cvR := r.cv) (mI := r.majorIdx) (rP := r.numRecParams) (rules := r.rules)
      (A := leaves r)
      hfr0 (hnres r (.head _)) (hpshape r (.head _))
      hwf0 (hctors r (.head _)) hvcl hpar hwdV hty0 hrules0
    have hkeep : ∀ n ci, env.find? n = some ci →
        (⟨.recInfo r.cv r.majorIdx r.numRecParams r.rules :: env.consts⟩ : Env md).find? n = some ci :=
      fun _ _ hf => Ix.Kernel.Env.find?_cons_of_fresh hfr0 hf
    obtain ⟨u1, hac1, hext1, hbl1⟩ := stageUniformRecs u0 rest leaves
      (fun r' hr' => by
        rw [Ix.Kernel.Env.find?_cons, if_neg (fun heq => hnd.1 (by
          change r.cv.name = r'.cv.name at heq
          rw [heq]; exact List.mem_map_of_mem hr'))]
        exact hfr r' (.tail _ hr'))
      hnd.2
      (fun r' hr' => hnres r' (.tail _ hr'))
      (fun r' hr' => hpshape r' (.tail _ hr'))
      (fun r' hr' => by
        obtain ⟨a, b, c, d, hrl⟩ := hwfR r' (.tail _ hr')
        refine ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d, fun rl hrlm => ?_⟩
        obtain ⟨x1, x2, x3, x4, hn⟩ := hrl rl hrlm
        refine ⟨x1, x2, Ix.Kernel.Expr.constsResolve_mono x3, x4, fun lvls pins hfire => ?_⟩
        obtain ⟨y1, y2, y3, y4⟩ := hn lvls pins hfire
        exact ⟨y1, y2, fun pin hp =>
          let ⟨p1, p2, p3, p4⟩ := y3 pin hp
          ⟨p1, p2, Ix.Kernel.Expr.constsResolve_mono p3, p4⟩, y4⟩)
      (fun r' hr' rl hrl => by
        obtain ⟨hc1, hc2, hc3⟩ := hctors r' (.tail _ hr') rl hrl
        exact ⟨hc1.mono (fun _ _ _ hf => hkeep _ _ hf),
          fun hk => recRuleKOf_mono hkeep (hc2 hk),
          fun he => recRuleEtaOf_mono hkeep (hc3 he)⟩)
      (fun r' hr' => hleaf r' (.tail _ hr'))
      (fun pre r' suf heq => by
        have h := hstep (r :: pre) r' suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, UniformBlockSpec.recInfo, consInfos, acvalWithList] at h
        rwa [hac0])
    refine ⟨u1, ?_, hext0.trans hext1, hbl1.trans hbl0⟩
    rw [hac1, hac0]; rfl

private theorem swapShList_consInfos_recs :
    ∀ (recs : List (UniformRecSpec md)) (env₀ env₃ : Env md),
      Ix.Kernel.SwapShList env₀.consts env₃.consts →
      Ix.Kernel.SwapShList
        (consInfos env₀ (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })).consts
        (consInfos env₃ (recs.map UniformBlockSpec.recInfo)).consts
  | [], _, _, hsw => hsw
  | r :: rest, env₀, env₃, hsw =>
    swapShList_consInfos_recs rest
      ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env₀.consts⟩
      ⟨UniformBlockSpec.recInfo r :: env₃.consts⟩
      (Ix.Kernel.SwapShList.cons (Or.inr ⟨r.cv, r.majorIdx, r.numRecParams, r.rules, rfl, rfl⟩) hsw)

private theorem find?_consInfos_not_mem {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {n : Key md},
      (∀ c ∈ cs, c.name ≠ n) → (consInfos env cs).find? n = env.find? n
  | [], _, _ => rfl
  | c :: rest, n, hne => by
    simp only [consInfos]
    rw [find?_consInfos_not_mem (fun c' hc' => hne c' (.tail _ hc')), Ix.Kernel.Env.find?_cons]
    split
    · next heq => exact absurd heq (hne c (.head _))
    · rfl

private theorem find?_consInfos_mem_of_nodup {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {c : ConstantInfo md},
      (cs.map ConstantInfo.name).Nodup → c ∈ cs → (consInfos env cs).find? c.name = some c
  | [], _, _, hc => nomatch hc
  | c₀ :: rest, c, hnd, hc => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [consInfos]
    rcases List.mem_cons.mp hc with rfl | hrest
    · rw [find?_consInfos_not_mem (fun c' hc' heq => hnd.1 (by rw [← heq]; exact List.mem_map_of_mem hc')),
        Ix.Kernel.Env.find?_cons_self]
    · exact find?_consInfos_mem_of_nodup hnd.2 hrest

/-- **Stage 3a (`stageUniformRecsBare`)**: provisions every recursor in `recs` with empty rule
lists (`rules := []`), keeping `leaves : UniformRecSpec md → ...` untouched. -/
theorem stageUniformRecsBare :
    ∀ {env : Env md} (u : EnvModelU V μ env)
      (recs : List (UniformRecSpec md))
      (leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm),
      (∀ r ∈ recs, env.find? r.cv.name = none) →
      ((recs.map fun r => r.cv.name).Nodup) →
      (∀ r ∈ recs, Ix.Kernel.reservedBasisNames.contains r.cv.name = false) →
      (∀ r ∈ recs, r.cv.name.isProjFnShape = false) →
      (∀ r ∈ recs,
        r.cv.type.hasFvar = false ∧
        r.cv.type.allLevelParamsDefined r.cv.levelParams = true ∧
        r.cv.type.constsResolve env = true ∧
        r.cv.type.looseBVarsBounded 0 = true) →
      (∀ r ∈ recs,
        (∀ ψ, Term.Closed (leaves r ψ).erase) ∧
        (∀ ψ₁ ψ₂, (∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) → leaves r ψ₁ = leaves r ψ₂) ∧
        (∀ ψ ρ, WellDenotedV V ρ (leaves r ψ))) →
      (∀ (pre : List (UniformRecSpec md)) (r : UniformRecSpec md)
        (suf : List (UniformRecSpec md)),
        recs = pre ++ r :: suf →
        let env₁ := consInfos env (pre.map fun r' => UniformBlockSpec.recInfo { r' with rules := [] })
        let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun r' => (r'.cv.name, leaves r'))
        ∀ ψ, ∃ ta,
          denoteMeta (acvalWith ac₁ r.cv.name (leaves r))
            ⟨.recInfo r.cv r.majorIdx r.numRecParams [] :: env₁.consts⟩ ψ 0 r.cv.type = some ta ∧
          (∀ ρ, WellDenotedV V ρ ta) ∧
          (∀ ρ, interp V ρ (leaves r ψ) ∈ˢ interp V ρ ta)) →
      ∃ uBare : EnvModelU V μ
          (consInfos env (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })),
        uBare.mp.base2.acval =
          acvalWithList u.mp.base2.acval (recs.map fun r' => (r'.cv.name, leaves r')) ∧
        ModelExt u.mp uBare.mp ∧
        uBare.lfpBlocks = u.lfpBlocks
  | _, u, [], _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, u, r :: rest, leaves, hfr, hnd, hnres, hpshape, hwfR, hleaf, hstep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? r.cv.name = none := hfr r (.head _)
    obtain ⟨hfv, hlps, hres, hlb⟩ := hwfR r (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.recInfo r.cv r.majorIdx r.numRecParams [] :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF hfv hlps (Ix.Kernel.Expr.constsResolve_mono hres) hlb
          (fun _ _ _ h => nomatch h)
          (fun _ _ _ _ heq rl hrl => by
            obtain ⟨_, _, _, rfl⟩ := ConstantInfo.recInfo.inj heq
            exact nomatch hrl)
          (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
          (fun _ _ h => nomatch h))
    obtain ⟨hvcl, hpar, hwdV⟩ := hleaf r (.head _)
    have hty0 := hstep [] r rest rfl
    obtain ⟨u0, hac0, hext0, hbl0⟩ := stepUniformRec u
      (cvR := r.cv) (mI := r.majorIdx) (rP := r.numRecParams) (rules := [])
      (A := leaves r) hfr0 (hnres r (.head _)) (hpshape r (.head _))
      hwf0 (fun _ h => nomatch h) hvcl hpar hwdV hty0
      (fun _ _ _ _ h => nomatch h)
    obtain ⟨u1, hac1, hext1, hbl1⟩ := stageUniformRecsBare u0 rest leaves
      (fun r' hr' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by change r.cv.name = r'.cv.name at heq; rw [heq]; exact List.mem_map_of_mem hr') hnd.1
        · exact hfr r' (.tail _ hr'))
      hnd.2
      (fun r' hr' => hnres r' (.tail _ hr'))
      (fun r' hr' => hpshape r' (.tail _ hr'))
      (fun r' hr' => by
        obtain ⟨a, b, c, d⟩ := hwfR r' (.tail _ hr')
        exact ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d⟩)
      (fun r' hr' => hleaf r' (.tail _ hr'))
      (fun pre r' suf heq => by
        have h := hstep (r :: pre) r' suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, UniformBlockSpec.recInfo, consInfos, acvalWithList] at h
        rwa [hac0])
    refine ⟨u1, ?_, hext0.trans hext1, hbl1.trans hbl0⟩
    rw [hac1, hac0]; rfl

/-- **Stage 3 atomic bare-provision + rule-list swap (`stageUniformRecsBareSwap`)**:
provisions all block recursors with `rules := []` first (`envBare`), then attaches all rule
lists simultaneously via `swapEnvFacts` + `EnvModelM.swapP` + `ModelExt.swap` +
`EnvModelUEx.transportSwap`. Supports mutual and nested recursor RHSs referencing sibling
recursor names in the same block, and handles `recs = []` trivially. -/
theorem stageUniformRecsBareSwap {env : Env md} (u : EnvModelU V μ env)
    (recs : List (UniformRecSpec md))
    (leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm)
    (hfr : ∀ r ∈ recs, env.find? r.cv.name = none)
    (hnd : (recs.map fun r => r.cv.name).Nodup)
    (hnres : ∀ r ∈ recs, Ix.Kernel.reservedBasisNames.contains r.cv.name = false)
    (hpshape : ∀ r ∈ recs, r.cv.name.isProjFnShape = false)
    (hwfTy : ∀ r ∈ recs,
      r.cv.type.hasFvar = false ∧
      r.cv.type.allLevelParamsDefined r.cv.levelParams = true ∧
      r.cv.type.constsResolve env = true ∧
      r.cv.type.looseBVarsBounded 0 = true)
    (hleaf : ∀ r ∈ recs,
      (∀ ψ, Term.Closed (leaves r ψ).erase) ∧
      (∀ ψ₁ ψ₂, (∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) → leaves r ψ₁ = leaves r ψ₂) ∧
      (∀ ψ ρ, WellDenotedV V ρ (leaves r ψ)))
    (htyStep : ∀ (pre : List (UniformRecSpec md)) (r : UniformRecSpec md)
      (suf : List (UniformRecSpec md)),
      recs = pre ++ r :: suf →
      let env₁ := consInfos env (pre.map fun r' => UniformBlockSpec.recInfo { r' with rules := [] })
      let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun r' => (r'.cv.name, leaves r'))
      ∀ ψ, ∃ ta,
        denoteMeta (acvalWith ac₁ r.cv.name (leaves r))
          ⟨.recInfo r.cv r.majorIdx r.numRecParams [] :: env₁.consts⟩ ψ 0 r.cv.type = some ta ∧
        (∀ ρ, WellDenotedV V ρ ta) ∧
        (∀ ρ, interp V ρ (leaves r ψ) ∈ˢ interp V ρ ta))
    (hwfRules :
      let envBare := consInfos env (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })
      ∀ r ∈ recs, ∀ rl ∈ r.rules,
        (Ix.Kernel.RecRule.rhs rl).hasFvar = false ∧
        (Ix.Kernel.RecRule.rhs rl).allLevelParamsDefined r.cv.levelParams = true ∧
        (Ix.Kernel.RecRule.rhs rl).constsResolve envBare = true ∧
        (Ix.Kernel.RecRule.rhs rl).looseBVarsBounded 0 = true ∧
        ∀ lvls pins, Ix.Kernel.RecRule.fire rl = .nested lvls pins →
          r.numRecParams ≤ r.majorIdx ∧
          (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
          (∀ pin ∈ pins, pin.hasFvar = false ∧
            pin.allLevelParamsDefined r.cv.levelParams = true ∧
            pin.constsResolve envBare = true ∧
            pin.looseBVarsBounded r.numRecParams = true) ∧
          ∃ pre dom body bm D,
            r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
            dom.getAppFn = .const D lvls ∧
            dom.getAppArgs =
              pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
                (List.range (r.majorIdx - r.numRecParams)).map
                  (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i)))
    (hctors :
      let envBare := consInfos env (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })
      ∀ r ∈ recs, ∀ rl ∈ r.rules,
        Ix.Kernel.RuleCtorOk envBare.find? r.cv r.majorIdx r.numRecParams rl ∧
        (rl.k = true → Ix.Kernel.recRuleKOf envBare.find? rl.ctor = true) ∧
        (rl.eta = true → Ix.Kernel.recRuleEtaOf envBare.find? r.cv.name rl.ctor = true))
    (hrecLaws :
      let envBare := consInfos env (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })
      let acR := acvalWithList u.mp.base2.acval (recs.map fun r' => (r'.cv.name, leaves r'))
      ∀ mBare : EnvModel V envBare, mBare.acval = acR →
        ∀ r ∈ recs, ∀ rl ∈ r.rules, Ix.Kernel.RecRule.fire rl ≠ .inert →
          ∀ φ : LevelParam → Nat, RecRuleLaw mBare φ r.cv.name r.cv r.majorIdx r.numRecParams rl) :
    ∃ u₃ : EnvModelU V μ (consInfos env (recs.map UniformBlockSpec.recInfo)),
      u₃.mp.base2.acval =
        acvalWithList u.mp.base2.acval (recs.map fun r' => (r'.cv.name, leaves r')) ∧
      ModelExt u.mp u₃.mp ∧
      u₃.lfpBlocks = u.lfpBlocks := by
  let bareInfos := recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] }
  let fullInfos := recs.map UniformBlockSpec.recInfo
  let envBare := consInfos env bareInfos
  let envFull := consInfos env fullInfos
  obtain ⟨uBare, hacBare, hextBare, hlfpBare⟩ :=
    stageUniformRecsBare u recs leaves hfr hnd hnres hpshape hwfTy hleaf htyStep
  have hsw : Ix.Kernel.SwapShList envBare.consts envFull.consts :=
    swapShList_consInfos_recs recs env env (Ix.Kernel.SwapShList.of_eq env.consts)
  have hcg : Ix.Kernel.SwapCongr envBare envFull := Ix.Kernel.SwapShList.congr hsw
  have hndFull : (fullInfos.map ConstantInfo.name).Nodup := by
    simpa only [fullInfos, List.map_map, Function.comp_def, UniformBlockSpec.recInfo,
      ConstantInfo.name, ConstantInfo.toConstantVal] using hnd
  have hruleFacts : ∀ r ∈ recs, ∀ rl ∈ r.rules,
      RuleFacts envBare uBare.mp.base2.cvalE r.cv r.majorIdx r.numRecParams rl := by
    intro r hr rl hrl
    obtain ⟨h1, h2, h3, h4, hnest⟩ := hwfRules r hr rl hrl
    obtain ⟨hct, hk, heta⟩ := hctors r hr rl hrl
    refine ⟨h1, h2, h3, h4, hnest, hct, fun hfire => ?_, hk, heta⟩
    have hL0 := hrecLaws uBare.mp.base2 hacBare r hr rl hrl hfire (fun _ => 0)
    refine ⟨hL0.1, fun φ => ?_⟩
    obtain ⟨_, hLφ⟩ := hrecLaws uBare.mp.base2 hacBare r hr rl hrl hfire φ
    obtain ⟨Ra, hRa, -⟩ := hLφ (r.cv.levelParams.map Level.param) (by simp)
    rw [denotePInstLevels uBare.mp.base2, Ix.Kernel.Level.substFn_param_self] at hRa
    exact ⟨Ra.erase, denoteMeta_erase uBare.mp.base2.acval_erase 0 rl.rhs hRa⟩
  have hnresR : SwapNResS envBare envFull := by
    intro n cv mI rP rules hf₀ hf₃
    by_cases hm : n ∈ recs.map fun r => r.cv.name
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      exact Or.inr (hnres r hr)
    · have hnb : ∀ c ∈ bareInfos, c.name ≠ n := by
        intro c hc heq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        change r.cv.name = n at heq
        exact hm (by rw [← heq]; exact List.mem_map_of_mem (f := fun r : UniformRecSpec md => r.cv.name) hr)
      have hnf : ∀ c ∈ fullInfos, c.name ≠ n := by
        intro c hc heq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        change r.cv.name = n at heq
        exact hm (by rw [← heq]; exact List.mem_map_of_mem (f := fun r : UniformRecSpec md => r.cv.name) hr)
      rw [find?_consInfos_not_mem hnb] at hf₀
      rw [find?_consInfos_not_mem hnf, hf₀] at hf₃
      obtain ⟨-, -, -, rfl⟩ := ConstantInfo.recInfo.inj (Option.some.inj hf₃)
      exact Or.inl rfl
  have hentR : ∀ c ∈ envFull.consts, c ∈ envBare.consts ∨
      ∃ (cv : ConstantVal md) (mI rP : Nat) (rules : List (RecRule md)),
        c = .recInfo cv mI rP rules ∧
        ∀ rl ∈ rules, RuleFacts envBare uBare.mp.base2.cvalE cv mI rP rl := by
    intro c hc
    have hc' : c ∈ fullInfos.reverse ++ env.consts := by
      dsimp only [envFull] at hc
      rw [consInfos_eq_append] at hc
      exact hc
    rcases List.mem_append.mp hc' with hnew | hold
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hnew)
      exact Or.inr ⟨r.cv, r.majorIdx, r.numRecParams, r.rules, rfl, hruleFacts r hr⟩
    · left
      dsimp only [envBare]
      rw [consInfos_eq_append]
      exact List.mem_append_right _ hold
  have hentF : ∀ (n : Key md) (cv : ConstantVal md) (mI rP : Nat) (rules : List (RecRule md)),
      envFull.find? n = some (.recInfo cv mI rP rules) →
      envBare.find? n = some (.recInfo cv mI rP rules) ∨
      (∀ rl ∈ rules,
        (Ix.Kernel.RecRule.fire rl ≠ .inert →
          ∀ φ : LevelParam → Nat, RecRuleLaw uBare.mp.base2 φ cv.name cv mI rP rl) ∧
        RuleFacts envBare uBare.mp.base2.cvalE cv mI rP rl) := by
    intro n cv mI rP rules hf₃
    by_cases hm : n ∈ recs.map fun r => r.cv.name
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      have hfind := find?_consInfos_mem_of_nodup (env := env) hndFull
        (List.mem_map_of_mem (f := UniformBlockSpec.recInfo) hr)
      change envFull.find? r.cv.name = some (.recInfo r.cv r.majorIdx r.numRecParams r.rules) at hfind
      rw [hfind] at hf₃
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj (Option.some.inj hf₃)
      exact Or.inr fun rl hrl =>
        ⟨fun hfire φ => hrecLaws uBare.mp.base2 hacBare r hr rl hrl hfire φ, hruleFacts r hr rl hrl⟩
    · have hnb : ∀ c ∈ bareInfos, c.name ≠ n := by
        intro c hc heq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        change r.cv.name = n at heq
        exact hm (by rw [← heq]; exact List.mem_map_of_mem (f := fun r : UniformRecSpec md => r.cv.name) hr)
      have hnf : ∀ c ∈ fullInfos, c.name ≠ n := by
        intro c hc heq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        change r.cv.name = n at heq
        exact hm (by rw [← heq]; exact List.mem_map_of_mem (f := fun r : UniformRecSpec md => r.cv.name) hr)
      rw [find?_consInfos_not_mem hnf] at hf₃
      rw [find?_consInfos_not_mem hnb]
      exact Or.inl hf₃
  obtain ⟨hwf₃, hctors₃, hbp₃, hproj₃⟩ :=
    swapEnvFacts uBare.mp.base2.wf uBare.mp.base2.rec_ctors uBare.mp.base2.basis_pinned
      uBare.mp.base2.proj_ok hsw hnresR hentR
      (fun n cv mI rP rules hf₃ => (hentF n cv mI rP rules hf₃).imp id (fun h rl hrl => (h rl hrl).2))
  have hrecP : ∀ m₃ : EnvModel V envFull, m₃.acval = uBare.mp.base2.acval →
      ∀ φ : LevelParam → Nat, RecRules m₃ φ := by
    intro m₃ hac φ n cv mI rP rules hf₃ rl hrl hfire
    rcases hentF n cv mI rP rules hf₃ with hfS | hlaws
    · exact RecRuleLaw.swapP hcg hac (uBare.mp.rec_rules φ n cv mI rP rules hfS rl hrl hfire)
    · rw [← Ix.Kernel.Semantics.Env.find?_name hf₃]
      exact RecRuleLaw.swapP hcg hac ((hlaws rl hrl).1 hfire φ)
  obtain ⟨mp₃, hacc, -⟩ := EnvModelM.swapP uBare.mp hsw hwf₃ hctors₃ hbp₃ hproj₃ hrecP
  have hextSwap : ModelExt uBare.mp mp₃ :=
    ModelExt.swap ModelExt.refl
      (fun n hn => by rw [← hcg.isSomeEq n]; exact hn)
      (fun cv v hmem => by
        rcases hentR _ hmem with h | ⟨_, _, _, _, heq, -⟩
        · exact h
        · exact nomatch heq)
      (fun ψ d e => denoteMeta_swap hcg ψ d e) hacc
  let u₃ : EnvModelU V μ envFull :=
    uBare.transportSwap mp₃
      (fun n ci hf hnr => hcg.findUp n ci hf hnr)
      (fun n ci hf hnr => hcg.findDown n ci hf hnr)
      (fun ψ d e => denoteMeta_swap hcg ψ d e) hacc
  exact ⟨u₃, hacc.trans hacBare, hextBare.trans hextSwap, hlfpBare⟩

/-- **Stage 4 (`stageUniformTables`)**: folds `stepUniformTable` across all optional
projection tables (`envAfterRecs → envAfterTables`), preserving `EnvModelU` and `ModelExt`. -/
theorem stageUniformTables :
    ∀ {env : Env md} (u : EnvModelU V μ env)
      (tables : List (ProjTable md)),
      (∀ tbl ∈ tables, env.find? (ConstantInfo.projInfo tbl).name = none) →
      ((tables.map fun tbl => (ConstantInfo.projInfo tbl).name).Nodup) →
      (∀ tbl ∈ tables, Ix.Kernel.reservedBasisNames.contains (ConstantInfo.projInfo tbl).name = false) →
      (∀ tbl ∈ tables,
        tbl.bodies.size = tbl.numFields ∧
        (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
          b.hasFvar = false ∧
          b.allLevelParamsDefined tbl.levelParams = true ∧
          b.constsResolve env = true ∧
          b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
        (∀ i, i < tbl.numFields → Ix.Kernel.TowerHead env (tbl.entry i))) →
      (∀ tbl ∈ tables, ∀ i, NoProjEnv env tbl.structName i) →
      (∀ tbl ∈ tables, ∀ tbl' ∈ tables, tbl ≠ tbl' →
        ∀ j, j < tbl'.numFields → ∀ i, Expr.NoProjAt tbl.structName i (tbl'.bodies.getD j default)) →
      (∀ tbl ∈ tables, ∀ (cv : ConstantVal md) (v : Expr md),
        ConstantInfo.thmInfo cv v ∈ env.consts → ∀ i, Expr.NoProjAt tbl.structName i v) →
      (∀ (pre : List (ProjTable md)) (tbl : ProjTable md) (suf : List (ProjTable md)),
        tables = pre ++ tbl :: suf →
        let env₁ := consInfos env (pre.map ConstantInfo.projInfo)
        let ac₁ := acvalWithList u.mp.base2.acval
          (pre.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0))
        ∀ m₂ : EnvModel V ⟨.projInfo tbl :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) →
          ∀ (φ : LevelParam → Nat) (i : Nat), i < tbl.numFields →
            TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i)) →
      ∃ u₄ : EnvModelU V μ (consInfos env (tables.map ConstantInfo.projInfo)),
        u₄.mp.base2.acval =
          acvalWithList u.mp.base2.acval
            (tables.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0)) ∧
        ModelExt u.mp u₄.mp ∧
        u₄.lfpBlocks = u.lfpBlocks
  | _, u, [], _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, u, tbl :: rest, hfr, hnd, hnres, hwfT, hnp, hcrossT, hthm, hlaw => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? (ConstantInfo.projInfo tbl).name = none := hfr tbl (.head _)
    obtain ⟨hsz, hbodies, hhead0⟩ := hwfT tbl (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.projInfo tbl :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF rfl rfl rfl rfl
          (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun tbl' heq => by
            obtain rfl := ConstantInfo.projInfo.inj heq
            exact ⟨hsz, fun i b hb =>
              let ⟨b1, b2, b3, b4⟩ := hbodies i b hb
              ⟨b1, b2, Ix.Kernel.Expr.constsResolve_mono b3, b4⟩⟩)
          (fun _ _ h => nomatch h))
    have hkeep : ∀ n ci, env.find? n = some ci →
        (⟨.projInfo tbl :: env.consts⟩ : Env md).find? n = some ci :=
      fun _ _ hf => Ix.Kernel.Env.find?_cons_of_fresh hfr0 hf
    obtain ⟨u0, hac0, hext0, hbl0⟩ := stepUniformTable u
      hfr0 (hnres tbl (.head _)) hwf0 (hnp tbl (.head _))
      (fun i hi => towerHead_mono hkeep (hhead0 i hi))
      (hlaw [] tbl rest rfl)
      (hthm tbl (.head _))
    obtain ⟨u1, hac1, hext1, hbl1⟩ := stageUniformTables u0 rest
      (fun t ht => by
        rw [Ix.Kernel.Env.find?_cons, if_neg (fun heq => hnd.1 (by
          show (ConstantInfo.projInfo tbl).name ∈ _; rw [heq]; exact List.mem_map_of_mem ht))]
        exact hfr t (.tail _ ht))
      hnd.2
      (fun t ht => hnres t (.tail _ ht))
      (fun t ht => by
        obtain ⟨s1, b1, hd1⟩ := hwfT t (.tail _ ht)
        exact ⟨s1, fun i b hb =>
          let ⟨x1, x2, x3, x4⟩ := b1 i b hb
          ⟨x1, x2, Ix.Kernel.Expr.constsResolve_mono x3, x4⟩,
          fun i hi => towerHead_mono hkeep (hd1 i hi)⟩)
      (fun t ht i =>
        NoProjEnv.cons (hnp t (.tail _ ht) i)
          ⟨(by show Expr.NoProjAt t.structName i (.sort (.succ .zero)); simp),
            (fun _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h),
            (fun tbl' heq j hj => by
              obtain rfl := ConstantInfo.projInfo.inj heq
              have hne : t ≠ tbl := fun he =>
                hnd.1 (by subst he; exact List.mem_map_of_mem ht)
              exact hcrossT t (.tail _ ht) tbl (.head _) hne j hj i)⟩)
      (fun t ht t' ht' hne => hcrossT t (.tail _ ht) t' (.tail _ ht') hne)
      (fun t ht cv v hm => by
        rcases List.mem_cons.mp hm with h0 | h0
        · exact nomatch h0
        · exact hthm t (.tail _ ht) cv v h0)
      (fun pre t suf heq => by
        have h := hlaw (tbl :: pre) t suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, consInfos, acvalWithList] at h
        rwa [hac0])
    refine ⟨u1, ?_, hext0.trans hext1, hbl1.trans hbl0⟩
    rw [hac1, hac0]; rfl

/-- **Stage 4 (`stageUniformTablesNoExt`)**: folds `stepUniformTableNoExt` across all
optional projection tables (`envAfterRecs → envAfterTables`) without requiring `ThmValOk`
(`ThmValOk`-free host fold variant). -/
theorem stageUniformTablesNoExt :
    ∀ {env : Env md} (u : EnvModelU V μ env)
      (tables : List (ProjTable md)),
      (∀ tbl ∈ tables, env.find? (ConstantInfo.projInfo tbl).name = none) →
      ((tables.map fun tbl => (ConstantInfo.projInfo tbl).name).Nodup) →
      (∀ tbl ∈ tables, Ix.Kernel.reservedBasisNames.contains (ConstantInfo.projInfo tbl).name = false) →
      (∀ tbl ∈ tables,
        tbl.bodies.size = tbl.numFields ∧
        (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
          b.hasFvar = false ∧
          b.allLevelParamsDefined tbl.levelParams = true ∧
          b.constsResolve env = true ∧
          b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
        (∀ i, i < tbl.numFields → Ix.Kernel.TowerHead env (tbl.entry i))) →
      (∀ tbl ∈ tables, ∀ i, NoProjEnv env tbl.structName i) →
      (∀ tbl ∈ tables, ∀ tbl' ∈ tables, tbl ≠ tbl' →
        ∀ j, j < tbl'.numFields → ∀ i, Expr.NoProjAt tbl.structName i (tbl'.bodies.getD j default)) →
      (∀ (pre : List (ProjTable md)) (tbl : ProjTable md) (suf : List (ProjTable md)),
        tables = pre ++ tbl :: suf →
        let env₁ := consInfos env (pre.map ConstantInfo.projInfo)
        let ac₁ := acvalWithList u.mp.base2.acval
          (pre.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0))
        ∀ m₂ : EnvModel V ⟨.projInfo tbl :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) →
          ∀ (φ : LevelParam → Nat) (i : Nat), i < tbl.numFields →
            TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i)) →
      ∃ u₄ : EnvModelU V μ (consInfos env (tables.map ConstantInfo.projInfo)),
        u₄.mp.base2.acval =
          acvalWithList u.mp.base2.acval
            (tables.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0)) ∧
        u₄.lfpBlocks = u.lfpBlocks
  | _, u, [], _, _, _, _, _, _, _ => ⟨u, rfl, rfl⟩
  | env, u, tbl :: rest, hfr, hnd, hnres, hwfT, hnp, hcrossT, hlaw => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? (ConstantInfo.projInfo tbl).name = none := hfr tbl (.head _)
    obtain ⟨hsz, hbodies, hhead0⟩ := hwfT tbl (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.projInfo tbl :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF rfl rfl rfl rfl
          (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun tbl' heq => by
            obtain rfl := ConstantInfo.projInfo.inj heq
            exact ⟨hsz, fun i b hb =>
              let ⟨b1, b2, b3, b4⟩ := hbodies i b hb
              ⟨b1, b2, Ix.Kernel.Expr.constsResolve_mono b3, b4⟩⟩)
          (fun _ _ h => nomatch h))
    have hkeep : ∀ n ci, env.find? n = some ci →
        (⟨.projInfo tbl :: env.consts⟩ : Env md).find? n = some ci :=
      fun _ _ hf => Ix.Kernel.Env.find?_cons_of_fresh hfr0 hf
    obtain ⟨u0, hac0, hbl0⟩ := stepUniformTableNoExt u
      hfr0 (hnres tbl (.head _)) hwf0 (hnp tbl (.head _))
      (fun i hi => towerHead_mono hkeep (hhead0 i hi))
      (hlaw [] tbl rest rfl)
    obtain ⟨u1, hac1, hbl1⟩ := stageUniformTablesNoExt u0 rest
      (fun t ht => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by show (ConstantInfo.projInfo tbl).name ∈ _; rw [heq]; exact List.mem_map_of_mem ht) hnd.1
        · exact hfr t (.tail _ ht))
      hnd.2
      (fun t ht => hnres t (.tail _ ht))
      (fun t ht => by
        obtain ⟨s1, b1, hd1⟩ := hwfT t (.tail _ ht)
        exact ⟨s1, fun i b hb =>
          let ⟨x1, x2, x3, x4⟩ := b1 i b hb
          ⟨x1, x2, Ix.Kernel.Expr.constsResolve_mono x3, x4⟩,
          fun i hi => towerHead_mono hkeep (hd1 i hi)⟩)
      (fun t ht i =>
        NoProjEnv.cons (hnp t (.tail _ ht) i)
          ⟨(by show Expr.NoProjAt t.structName i (.sort (.succ .zero)); simp),
            (fun _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h),
            (fun tbl' heq j hj => by
              obtain rfl := ConstantInfo.projInfo.inj heq
              have hne : t ≠ tbl := fun he =>
                hnd.1 (by subst he; exact List.mem_map_of_mem ht)
              exact hcrossT t (.tail _ ht) tbl (.head _) hne j hj i)⟩)
      (fun t ht t' ht' hne => hcrossT t (.tail _ ht) t' (.tail _ ht') hne)
      (fun pre t suf heq => by
        have h := hlaw (tbl :: pre) t suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, consInfos, acvalWithList] at h
        rwa [hac0])
    refine ⟨u1, ?_, hbl1.trans hbl0⟩
    rw [hac1, hac0]; rfl

end Stages

/-! ## Section 4: Unified block semantic bundle & top-level ZFC model-extension theorems -/

section TopLevel

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **Semantic realization of a `UniformBlockRecord`** at a starting uniform model
`u : EnvModelU V μ env`: provides the closed `AnnotTerm` leaves for the block's
members (built via `uniformFormerAV`), constructors, and recursors (built via
`RecLeaf.blockRecAVI`), the block's `LfpDatum` + `FitAcc` positivity witnesses
(yielding the mutual fixed-point equations via `PosTeleAcc.fitAcc_lfpTuple_fixed`),
the block's own `CapsLawsAt` (via `Tower.uniform_{eta,unit}_of_lfpClause` or
vacuously), recursor ι-rules, and optional projection-table laws.

Wave W9-2 (`w9-k3b-installer` and `w9-k3c-ixvma`) instantiates this bundle once
for the uniform installer and invokes `declUniformBlockJ` / `declUniformBlock_rulesJW`
/ `declUniformBlock_rulesJNDW` / `blockModel_exists`. -/
structure UniformBlockSemantics (V : Type w) [SetTheory V] (μ : CheckMode)
    (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md) (env₂ : Env md)
    (u : EnvModelU V μ env) where
  /-- Closed member former leaves (e.g. from `uniformFormerBodyAV`). -/
  formerLeaves : UniformMemberSpec md → (LevelParam → Nat) → AnnotTerm
  /-- Closed constructor leaves. -/
  ctorLeaves : Nat × Nat × UniformCtorSpec md → (LevelParam → Nat) → AnnotTerm
  /-- Closed recursor leaves (e.g. from `RecLeaf.blockRecAVI`). -/
  recLeaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm
  /-- Semantic `LfpDatum` representing this block in `EnvModelU`. -/
  datum : LfpDatum V md
  /-- Former leaf closedness, level-parameter extensionality, and `WellDenotedV`. -/
  formerLeaf_ok : ∀ mem ∈ spec.members,
    (∀ ψ, Term.Closed (formerLeaves mem ψ).erase) ∧
    (∀ ψ₁ ψ₂, (∀ p ∈ mem.cv.levelParams, ψ₁ p = ψ₂ p) → formerLeaves mem ψ₁ = formerLeaves mem ψ₂) ∧
    (∀ ψ ρ, WellDenotedV V ρ (formerLeaves mem ψ))
  /-- Stage 1 per-former type membership and block-member `CapsLawsAt`. -/
  formerStep_ok : ∀ (pre : List (UniformMemberSpec md)) (mem : UniformMemberSpec md)
    (suf : List (UniformMemberSpec md)),
    spec.members = pre ++ mem :: suf →
    let env₁ := consInfos env (pre.map UniformBlockSpec.memberInfo)
    let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun m' => (m'.cv.name, formerLeaves m'))
    (∀ ψ, ∃ ta,
      denoteMeta (acvalWith ac₁ mem.cv.name (formerLeaves mem))
        ⟨.indInfo mem.cv mem.caps :: env₁.consts⟩ ψ 0 mem.cv.type = some ta ∧
      (∀ ρ, WellDenotedV V ρ ta) ∧
      (∀ ρ, interp V ρ (formerLeaves mem ψ) ∈ˢ interp V ρ ta)) ∧
    (∀ m₂ : EnvModel V ⟨.indInfo mem.cv mem.caps :: env₁.consts⟩,
      m₂.acval = acvalWith ac₁ mem.cv.name (formerLeaves mem) →
      ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
        T ∈ spec.memberNames →
        (⟨.indInfo mem.cv mem.caps :: env₁.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
        Ix.Kernel.reservedBasisNames.contains T = false →
        CapsLawsAt m₂ T cvT caps)
  /-- Constructor leaf closedness, level-parameter extensionality, and `WellDenotedV`. -/
  ctorLeaf_ok : ∀ e ∈ spec.flatCtors,
    (∀ ψ, Term.Closed (ctorLeaves e ψ).erase) ∧
    (∀ ψ₁ ψ₂, (∀ p ∈ e.2.2.cv.levelParams, ψ₁ p = ψ₂ p) → ctorLeaves e ψ₁ = ctorLeaves e ψ₂) ∧
    (∀ ψ ρ, WellDenotedV V ρ (ctorLeaves e ψ))
  /-- Stage 2 per-constructor type membership and block-member `CapsLawsAt`. -/
  ctorStep_ok :
    let envF := envAfterFormers spec env
    let acF := acvalWithList u.mp.base2.acval (spec.members.map fun m' => (m'.cv.name, formerLeaves m'))
    ∀ (pre : List (Nat × Nat × UniformCtorSpec md)) (e : Nat × Nat × UniformCtorSpec md)
      (suf : List (Nat × Nat × UniformCtorSpec md)),
      spec.flatCtors = pre ++ e :: suf →
      let env₁ := consInfos envF (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)
      let ac₁ := acvalWithList acF (pre.map fun x => (x.2.2.cv.name, ctorLeaves x))
      (∀ ψ, ∃ ta,
        denoteMeta (acvalWith ac₁ e.2.2.cv.name (ctorLeaves e))
          ⟨.ctorInfo e.2.2.cv spec.nP e.2.2.nF :: env₁.consts⟩ ψ 0 e.2.2.cv.type = some ta ∧
        (∀ ρ, WellDenotedV V ρ ta) ∧
        (∀ ρ, interp V ρ (ctorLeaves e ψ) ∈ˢ interp V ρ ta)) ∧
      (∀ m₂ : EnvModel V ⟨.ctorInfo e.2.2.cv spec.nP e.2.2.nF :: env₁.consts⟩,
        m₂.acval = acvalWith ac₁ e.2.2.cv.name (ctorLeaves e) →
        ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
          T ∈ spec.memberNames →
          (⟨.ctorInfo e.2.2.cv spec.nP e.2.2.nF :: env₁.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
          Ix.Kernel.reservedBasisNames.contains T = false →
          CapsLawsAt m₂ T cvT caps)
  /-- Every block constructor only targets members of `spec.memberNames` (never a prior block). -/
  ctorTargets_ok : ∀ e ∈ spec.flatCtors, ∀ T : Key md, T ∉ spec.memberNames →
    uCtorEntry T (UniformBlockSpec.ctorInfo spec.nP e.2.2) = none
  /-- Stage 2 fixed-point accessibility & `LfpClause` witness (discharged directly
  by `PosTeleAcc.fitAcc_lfpTuple_fixed` from `hrec.ctors_pos` + `fitAcc_of_per_ctor`). -/
  lfp_ok :
    let acF := acvalWithList u.mp.base2.acval (spec.members.map fun m' => (m'.cv.name, formerLeaves m'))
    let acC := acvalWithList acF (spec.flatCtors.map fun x => (x.2.2.cv.name, ctorLeaves x))
    LfpClause acC datum ∧
    LfpStored (envAfterCtors spec env) datum ∧
    LfpReads acC (envAfterCtors spec env) datum ∧
    LfpCtorReads acC (envAfterCtors spec env) datum ∧
    datum.names.Nodup ∧
    datum.names.length = datum.k ∧
    (∀ mm, mm < datum.k → ∀ cv caps,
      (envAfterCtors spec env).find? (datum.member mm) = some (.indInfo cv caps) →
      caps.all = datum.names) ∧
    LfpOwn (envAfterCtors spec env) datum ∧
    datum.N = datum.k ∧
    (∀ n ∈ spec.memberNames, n ∈ datum.names)
  /-- Recursor leaf closedness, level-parameter extensionality, and `WellDenotedV`. -/
  recLeaf_ok : ∀ r ∈ spec.recs,
    (∀ ψ, Term.Closed (recLeaves r ψ).erase) ∧
    (∀ ψ₁ ψ₂, (∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) → recLeaves r ψ₁ = recLeaves r ψ₂) ∧
    (∀ ψ ρ, WellDenotedV V ρ (recLeaves r ψ))
  /-- Stage 3 bare-provision type membership and atomic bare-env ι-rule laws (`RecRuleLaw`). -/
  recStep_ok :
    let envC := envAfterCtors spec env
    let acF := acvalWithList u.mp.base2.acval (spec.members.map fun m' => (m'.cv.name, formerLeaves m'))
    let acC := acvalWithList acF (spec.flatCtors.map fun x => (x.2.2.cv.name, ctorLeaves x))
    let envBare := consInfos envC (spec.recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })
    let acR := acvalWithList acC (spec.recs.map fun r' => (r'.cv.name, recLeaves r'))
    (∀ (pre : List (UniformRecSpec md)) (r : UniformRecSpec md) (suf : List (UniformRecSpec md)),
      spec.recs = pre ++ r :: suf →
      let env₁ := consInfos envC (pre.map fun r' => UniformBlockSpec.recInfo { r' with rules := [] })
      let ac₁ := acvalWithList acC (pre.map fun r' => (r'.cv.name, recLeaves r'))
      ∀ ψ, ∃ ta,
        denoteMeta (acvalWith ac₁ r.cv.name (recLeaves r))
          ⟨.recInfo r.cv r.majorIdx r.numRecParams [] :: env₁.consts⟩ ψ 0 r.cv.type = some ta ∧
        (∀ ρ, WellDenotedV V ρ ta) ∧
        (∀ ρ, interp V ρ (recLeaves r ψ) ∈ˢ interp V ρ ta)) ∧
    (∀ mBare : EnvModel V envBare, mBare.acval = acR →
      ∀ r ∈ spec.recs, ∀ rl ∈ r.rules, Ix.Kernel.RecRule.fire rl ≠ .inert →
        ∀ φ : LevelParam → Nat, RecRuleLaw mBare φ r.cv.name r.cv r.majorIdx r.numRecParams rl)
  /-- Stage 4 optional projection-table crossing (`NoProjEnv`) and `TowerEntryLaw`
  (all vacuously satisfied whenever `spec.tables = []`). -/
  tableStep_ok :
    let envR := envAfterRecs spec env
    let acF := acvalWithList u.mp.base2.acval (spec.members.map fun m' => (m'.cv.name, formerLeaves m'))
    let acC := acvalWithList acF (spec.flatCtors.map fun x => (x.2.2.cv.name, ctorLeaves x))
    let acR := acvalWithList acC (spec.recs.map fun r' => (r'.cv.name, recLeaves r'))
    (∀ tbl ∈ spec.tables, ∀ i, NoProjEnv envR tbl.structName i) ∧
    (∀ tbl ∈ spec.tables, ∀ tbl' ∈ spec.tables, tbl ≠ tbl' →
      ∀ j, j < tbl'.numFields → ∀ i, Expr.NoProjAt tbl.structName i (tbl'.bodies.getD j default)) ∧
    (∀ (pre : List (ProjTable md)) (tbl : ProjTable md) (suf : List (ProjTable md)),
      spec.tables = pre ++ tbl :: suf →
      let env₁ := consInfos envR (pre.map ConstantInfo.projInfo)
      let ac₁ := acvalWithList acR
        (pre.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0))
      ∀ m₂ : EnvModel V ⟨.projInfo tbl :: env₁.consts⟩,
        m₂.acval = acvalWith ac₁ (ConstantInfo.projInfo tbl).name (fun _ => .sort 0) →
        ∀ (φ : LevelParam → Nat) (i : Nat), i < tbl.numFields →
          TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i))

private theorem nodup_append_left {α : Type _} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup :=
  (List.nodup_append.mp h).1

private theorem nodup_append_right {α : Type _} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    l₂.Nodup :=
  (List.nodup_append.mp h).2.1

private theorem disjoint_of_nodup_append {α : Type _} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    ∀ x ∈ l₁, x ∉ l₂ :=
  fun x hx hx2 => (List.nodup_append.mp h).2.2 x hx x hx2 rfl

private theorem thmInfo_mem_consInfos_nonThm {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {cv : ConstantVal md} {v : Expr md},
      (∀ c ∈ cs, ∀ cv' v', c ≠ .thmInfo cv' v') →
      ConstantInfo.thmInfo cv v ∈ (consInfos env cs).consts →
      ConstantInfo.thmInfo cv v ∈ env.consts
  | [], _, _, _, hm => hm
  | c :: cs, cv, v, hnt, hm => by
    have hm' := thmInfo_mem_consInfos_nonThm (fun c' hc' => hnt c' (.tail _ hc')) hm
    rcases List.mem_cons.mp hm' with heq | hm''
    · exact absurd heq.symm (hnt c (.head _) cv v)
    · exact hm''

private theorem find?_consInfos_ind_or {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {T : Key md} {cvT : ConstantVal md} {caps : IndCaps md},
      (consInfos env cs).find? T = some (.indInfo cvT caps) →
      (∃ c ∈ cs, c = .indInfo cvT caps ∧ c.name = T) ∨ env.find? T = some (.indInfo cvT caps)
  | [], _, _, _, hf => Or.inr hf
  | c :: cs, T, cvT, caps, hf => by
    rcases find?_consInfos_ind_or (env := ⟨c :: env.consts⟩) (cs := cs) hf with ⟨c', hc', heq, hn⟩ | hf'
    · exact Or.inl ⟨c', .tail _ hc', heq, hn⟩
    · rw [Ix.Kernel.Env.find?_cons] at hf'
      split at hf'
      · next heq => exact Or.inl ⟨c, .head _, Option.some.inj hf', heq⟩
      · exact Or.inr hf'

private theorem find?_consInfos_fresh_of {env : Env md} {cs : List (ConstantInfo md)}
    {n : Key md} {ci : ConstantInfo md}
    (hfr : ∀ c ∈ cs, env.find? c.name = none)
    (hf : env.find? n = some ci) :
    (consInfos env cs).find? n = some ci := by
  rw [consInfos_eq_append, EnvExt.find?_append_of_fresh]
  · exact hf
  · intro c hc heq
    have h0 := hfr c (List.mem_reverse.mp hc)
    rw [heq, hf] at h0
    exact nomatch h0

private theorem constantValRunJ_typeWF {J : Judgements md} {env : Env md}
    (hfr : JudgeFrames J env) {cv : ConstantVal md} {ty : Expr md}
    (h : ConstantValRunJ J env cv ty) :
    ty.hasFvar = false ∧
    ty.allLevelParamsDefined cv.levelParams = true ∧
    ty.constsResolve env = true ∧
    ty.looseBVarsBounded 0 = true := by
  obtain ⟨-, -, -, -, hlb, hfv, hann, hlps, hres, -⟩ := h
  obtain ⟨hfv', hlb'⟩ := hfr.annot_syntax hann hfv hlb
  exact ⟨hfv', hlps, hres, hlb'⟩

/-- **Full ZFC model-extension theorem for an arbitrary `k`-member uniform
inductive block** over ANY judgement package `J : JudgementsW md`
(`rulesJW`, `rulesJNDW`, `runJW`).

Extends `u : EnvModelU V μ env` across all four stages (`env → envAfterFormers
→ envAfterCtors → envAfterRecs → envAfterTables = env₂`), preserving every
existing leaf, chaining `ModelExt`, recording the new block's `LfpDatum` +
`LfpClause` in `u₂.lfpBlocks`, and guaranteeing `ThmValOk u₂.mp` via
`ThmValOk.of_ext`. -/
theorem declUniformBlockJ {J : JudgementsW md}
    (hfr : ∀ e : Env md, JudgeFrames J.toJudgements e)
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hthm : ThmValOk u.mp)
    (hrec : UniformBlockRecord J env spec env₂)
    (hsem : UniformBlockSemantics V μ J env spec env₂ u) :
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧
      hsem.datum ∈ u₂.lfpBlocks ∧
      LfpClause u₂.mp.base2.acval hsem.datum := by
  -- Extract Nodup and cross-stage disjointness from `hrec.names_nodup`.
  have hndAll :
      ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name ++
       (spec.flatCtors.map fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2).map ConstantInfo.name ++
       (spec.recs.map UniformBlockSpec.recInfo).map ConstantInfo.name ++
       (spec.tables.map ConstantInfo.projInfo).map ConstantInfo.name).Nodup := by
    have h := hrec.names_nodup
    unfold blockInfos at h
    simpa only [List.map_append] using h
  have hndFCR := nodup_append_left hndAll
  have hndT := nodup_append_right hndAll
  have hdisjFCR_T := disjoint_of_nodup_append hndAll
  have hndFC := nodup_append_left hndFCR
  have hndR := nodup_append_right hndFCR
  have hdisjFC_R := disjoint_of_nodup_append hndFCR
  have hndF := nodup_append_left hndFC
  have hndC := nodup_append_right hndFC
  have hdisjF_C := disjoint_of_nodup_append hndFC
  have hmemInfo : ∀ mem ∈ spec.members, UniformBlockSpec.memberInfo mem ∈ blockInfos spec :=
    fun mem hmem => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem hmem)))
  have hctorInfo : ∀ e ∈ spec.flatCtors,
      UniformBlockSpec.ctorInfo spec.nP e.2.2 ∈ blockInfos spec :=
    fun e he => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem he)))
  have hrecInfo : ∀ r ∈ spec.recs, UniformBlockSpec.recInfo r ∈ blockInfos spec :=
    fun r hr => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  have htblInfo : ∀ tbl ∈ spec.tables, ConstantInfo.projInfo tbl ∈ blockInfos spec :=
    fun tbl htbl => List.mem_append_right _ (List.mem_map_of_mem htbl)
  -- Helper: any pre-block inductive stored in an intermediate env has its etaCtor stored.
  have hotherAt : ∀ {cs : List (ConstantInfo md)},
      (∀ c ∈ cs, env.find? c.name = none) →
      (∀ c ∈ cs, ∀ cvT caps, c = .indInfo cvT caps → c.name ∈ spec.memberNames) →
      ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
        (consInfos env cs).find? T' = some (.indInfo cvT' caps') →
        T' ∉ spec.memberNames →
        Ix.Kernel.reservedBasisNames.contains T' = false →
        caps'.eta = true →
        ∃ C cvC', caps'.etaCtor = some C ∧
          (consInfos env cs).find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields) := by
    intro cs hcsFr hcsInd T' cvT' caps' hf hnb hres heta
    rcases find?_consInfos_ind_or hf with ⟨c, hc, heq, hn⟩ | hf0
    · exfalso
      exact hnb (hn ▸ hcsInd c hc cvT' caps' heq)
    · obtain ⟨C, cvC', hC, hfC⟩ := hE T' cvT' caps' hf0 heta hres
      exact ⟨C, cvC', hC, find?_consInfos_fresh_of hcsFr hfC⟩
  -- STAGE 1: member formers (`env → envAfterFormers`)
  have hndF' : (spec.members.map fun mem => mem.cv.name).Nodup := by
    simpa only [List.map_map, Function.comp_def, UniformBlockSpec.memberInfo,
      ConstantInfo.name, ConstantInfo.toConstantVal] using hndF
  obtain ⟨u1, hac1, hext1, -⟩ := stageUniformFormersEx u (· ∈ spec.memberNames)
    spec.members hsem.formerLeaves
    (fun mem hmem => List.mem_map_of_mem hmem)
    (fun mem hmem => hrec.names_fresh _ (hmemInfo mem hmem))
    hndF'
    (fun mem hmem => hrec.names_notReserved _ (hmemInfo mem hmem))
    (fun mem hmem => (hrec.formers_check mem hmem).2.2.1)
    (fun T' cvT' caps' hf _ hres heta => hE T' cvT' caps' hf heta hres)
    (fun mem hmem =>
      let ⟨a, b, c, d⟩ := constantValRunJ_typeWF (hfr env) (hrec.formers_check mem hmem)
      ⟨a, b, c, d, hrec.members_capsWF mem hmem⟩)
    hsem.formerLeaf_ok
    hsem.formerStep_ok
  -- STAGE 2: constructors (`envAfterFormers → envAfterCtors`) + record `LfpDatum`
  have hndC' : (spec.flatCtors.map fun e => e.2.2.cv.name).Nodup := by
    simpa only [List.map_map, Function.comp_def, UniformBlockSpec.ctorInfo,
      ConstantInfo.name, ConstantInfo.toConstantVal] using hndC
  have hmemFrList : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo, env.find? c.name = none := by
    intro c hc
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
    exact hrec.names_fresh _ (hmemInfo m' hm')
  have hmemIndList : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo,
      ∀ cvT caps, c = .indInfo cvT caps → c.name ∈ spec.memberNames := by
    intro c hc _ _ _
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
    exact List.mem_map_of_mem hm'
  obtain ⟨u2Raw, hac2, hext2, -⟩ := stageUniformCtorsLoopEx (env := envAfterFormers spec env)
    u1 (· ∈ spec.memberNames) spec.flatCtors spec.nP hsem.ctorLeaves
    (fun e he => consInfos_find?_fresh env _ _ (hrec.names_fresh _ (hctorInfo e he)) fun c hc heq =>
      hdisjF_C c.name (List.mem_map_of_mem hc)
        (heq ▸ List.mem_map_of_mem (f := ConstantInfo.name)
          (List.mem_map_of_mem (f := fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2) he)))
    hndC'
    (fun e he => hrec.names_notReserved _ (hctorInfo e he))
    (fun e he => (hrec.ctors_check e he).2.2.1)
    (fun e he T hT => hsem.ctorTargets_ok e he T (fun hm =>
      hT (by simp only [List.append_nil, List.mem_reverse]; exact hm)))
    (hotherAt hmemFrList hmemIndList)
    (fun e he =>
      let ⟨a, b, c, d⟩ := constantValRunJ_typeWF (hfr (envAfterFormers spec env)) (hrec.ctors_check e he)
      ⟨a, b, c, d⟩)
    hsem.ctorLeaf_ok
    (fun pre e suf heq => by
      have h := hsem.ctorStep_ok pre e suf heq
      simpa only [hac1] using h)
  -- Record the block's `LfpDatum` / `LfpClause` in `EnvModelU` via `EnvModelUEx.addLfpEx`.
  obtain ⟨hLfpC, hLfpSt, hLfpRd, hLfpRdC, hDnd, hDlen, hDall, hDown, hDwid, hDsub⟩ := hsem.lfp_ok
  have hLfpC' : LfpClause u2Raw.mp.base2.acval hsem.datum := by
    rwa [hac2, hac1]
  have hLfpRd' : LfpReads u2Raw.mp.base2.acval (envAfterCtors spec env) hsem.datum := by
    rwa [hac2, hac1]
  have hLfpRdC' : LfpCtorReads u2Raw.mp.base2.acval (envAfterCtors spec env) hsem.datum := by
    rwa [hac2, hac1]
  have hexClear : ((spec.members.map fun mem : UniformMemberSpec md => mem.cv.name).reverse ++ []).filter
      (fun n => !hsem.datum.names.contains n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    simp only [List.append_nil, List.mem_reverse] at hn
    have hmem : n ∈ hsem.datum.names := hDsub n hn
    simp [hmem]
  let u2 : EnvModelU V μ (envAfterCtors spec env) :=
    u2Raw.addLfpEx hsem.datum hLfpC' hLfpSt hLfpRd' hLfpRdC' hDnd hDlen hDall hDown hDwid hexClear
  have hmemD2 : hsem.datum ∈ u2.lfpBlocks := List.mem_cons_self
  -- STAGE 3: recursors (`envAfterCtors → envAfterRecs`) via atomic bare-provision + swap
  have hndR' : (spec.recs.map fun r => r.cv.name).Nodup := by
    simpa only [List.map_map, Function.comp_def, UniformBlockSpec.recInfo,
      ConstantInfo.name, ConstantInfo.toConstantVal] using hndR
  have hfcInfos : envAfterCtors spec env =
      consInfos env (spec.members.map UniformBlockSpec.memberInfo ++
        spec.flatCtors.map fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) := by
    unfold envAfterCtors envAfterFormers
    rw [consInfos_append]
  have hrecsFreshC : ∀ r ∈ spec.recs, (envAfterCtors spec env).find? r.cv.name = none := by
    intro r hr
    rw [hfcInfos]
    refine consInfos_find?_fresh env _ _ (hrec.names_fresh _ (hrecInfo r hr)) fun c hc heq => ?_
    have hcMem : c.name ∈
        (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name ++
        (spec.flatCtors.map fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2).map ConstantInfo.name := by
      rw [← List.map_append]; exact List.mem_map_of_mem hc
    exact hdisjFC_R c.name hcMem
      (heq ▸ List.mem_map_of_mem (f := ConstantInfo.name)
        (List.mem_map_of_mem (f := UniformBlockSpec.recInfo) hr))
  have hkeepBare : ∀ n ci, (envAfterCtors spec env).find? n = some ci →
      (consInfos (envAfterCtors spec env)
        (spec.recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })).find? n = some ci := by
    intro n ci hf
    refine find?_consInfos_fresh_of ?_ hf
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact hrecsFreshC r hr
  have hswBareFull : Ix.Kernel.SwapShList
      (consInfos (envAfterCtors spec env)
        (spec.recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })).consts
      (envAfterRecs spec env).consts :=
    swapShList_consInfos_recs spec.recs _ _ (Ix.Kernel.SwapShList.of_eq _)
  have hcgBareFull := Ix.Kernel.SwapShList.congr hswBareFull
  have hu2ac : u2.mp.base2.acval =
      acvalWithList (acvalWithList u.mp.base2.acval
        (spec.members.map fun m' => (m'.cv.name, hsem.formerLeaves m')))
        (spec.flatCtors.map fun x => (x.2.2.cv.name, hsem.ctorLeaves x)) := by
    show u2Raw.mp.base2.acval = _; rw [hac2, hac1]
  obtain ⟨u3, hac3, hext3, hlfp3⟩ := stageUniformRecsBareSwap (env := envAfterCtors spec env)
    u2 spec.recs hsem.recLeaves
    hrecsFreshC hndR'
    (fun r hr => hrec.names_notReserved _ (hrecInfo r hr))
    (fun r hr => (hrec.recs_check r hr).2.2.1)
    (fun r hr =>
      let ⟨a, b, c, d⟩ := constantValRunJ_typeWF (hfr (envAfterCtors spec env)) (hrec.recs_check r hr)
      ⟨a, b, c, d⟩)
    hsem.recLeaf_ok
    (fun pre r suf heq => by
      have h := hsem.recStep_ok.1 pre r suf heq
      simpa only [hu2ac] using h)
    (fun r hr rl hrl => by
      obtain ⟨h1, h2, h3, h4, hnest⟩ := hrec.recs_wf r hr rl hrl
      refine ⟨h1, h2, (Ix.Kernel.Expr.constsResolve_congr hcgBareFull.isSomeEq rl.rhs).trans h3, h4,
        fun lvls pins hfire => ?_⟩
      obtain ⟨y1, y2, y3, y4⟩ := hnest lvls pins hfire
      exact ⟨y1, y2, fun pin hp =>
        let ⟨p1, p2, p3, p4⟩ := y3 pin hp
        ⟨p1, p2, Ix.Kernel.Expr.constsResolve_of_find
          (fun n hn => by
            cases hf : (envAfterCtors spec env).find? n with
            | none => rw [hf] at hn; exact nomatch hn
            | some ci => rw [hkeepBare n ci hf]; rfl) p3, p4⟩, y4⟩)
    (fun r hr rl hrl => by
      obtain ⟨hc1, hc2, hc3⟩ := hrec.recs_rules_ok r hr rl hrl
      exact ⟨hc1.mono (fun _ _ _ hf => hkeepBare _ _ hf),
        fun hk => recRuleKOf_mono hkeepBare (hc2 hk),
        fun he => recRuleEtaOf_mono hkeepBare (hc3 he)⟩)
    (fun mBare hmBare => hsem.recStep_ok.2 mBare (by simpa only [hu2ac] using hmBare))
  -- STAGE 4: optional projection tables (`envAfterRecs → envAfterTables = env₂`)
  have hfcrInfos : envAfterRecs spec env =
      consInfos env (spec.members.map UniformBlockSpec.memberInfo ++
        spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
        spec.recs.map UniformBlockSpec.recInfo) := by
    unfold envAfterRecs consRecs envAfterCtors envAfterFormers
    simp [consInfos_append]
  have hfcrNonThm : ∀ c ∈
      spec.members.map UniformBlockSpec.memberInfo ++
      spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
      spec.recs.map UniformBlockSpec.recInfo,
      ∀ cv' v', c ≠ .thmInfo cv' v' := by
    intro c hc cv' v' heq
    rcases List.mem_append.mp hc with h1 | h3
    · rcases List.mem_append.mp h1 with h1a | h1b
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1a; exact nomatch heq
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1b; exact nomatch heq
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; exact nomatch heq
  obtain ⟨htblNp, htblCross, htblLaw⟩ := hsem.tableStep_ok
  obtain ⟨u4, -, hext4, hlfp4⟩ := stageUniformTables (env := envAfterRecs spec env)
    u3 spec.tables
    (fun tbl htbl => by
      rw [hfcrInfos]
      refine consInfos_find?_fresh env _ _ (hrec.names_fresh _ (htblInfo tbl htbl)) fun c hc heq => ?_
      have hcMem : c.name ∈
          (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name ++
          (spec.flatCtors.map fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2).map ConstantInfo.name ++
          (spec.recs.map UniformBlockSpec.recInfo).map ConstantInfo.name := by
        simp only [← List.map_append]; exact List.mem_map_of_mem hc
      exact hdisjFCR_T c.name hcMem
        (heq ▸ List.mem_map_of_mem (f := ConstantInfo.name)
          (List.mem_map_of_mem (f := ConstantInfo.projInfo) htbl)))
    (by simpa only [List.map_map, Function.comp_def] using hndT)
    (fun tbl htbl => hrec.names_notReserved _ (htblInfo tbl htbl))
    (fun tbl htbl =>
      let ⟨_, hsz, hbod, hhd⟩ := hrec.tables_ok tbl htbl
      ⟨hsz, hbod, fun i hi => (hhd i hi).1⟩)
    htblNp
    htblCross
    (fun tbl htbl cv v hm i => by
      rw [hfcrInfos] at hm
      have hm0 := thmInfo_mem_consInfos_nonThm hfcrNonThm hm
      exact Ix.Kernel.Expr.noProjAt_of_constsResolve (hrec.tables_ok tbl htbl).1 v (hthm.resolve cv v hm0))
    (fun pre tbl suf heq => by
      have h := htblLaw pre tbl suf heq
      have hu3ac : u3.mp.base2.acval =
          acvalWithList
            (acvalWithList
              (acvalWithList u.mp.base2.acval
                (spec.members.map fun m' => (m'.cv.name, hsem.formerLeaves m')))
              (spec.flatCtors.map fun x => (x.2.2.cv.name, hsem.ctorLeaves x)))
            (spec.recs.map fun r' => (r'.cv.name, hsem.recLeaves r')) := by
        rw [hac3]; show acvalWithList u2Raw.mp.base2.acval _ = _; rw [hac2, hac1]
      simpa only [hu3ac] using h)
  -- Final assembly at `env₂ = envAfterTables spec env`.
  have hmemD4 : hsem.datum ∈ u4.lfpBlocks := by
    rw [hlfp4, hlfp3]; exact hmemD2
  have hextAll : ModelExt u.mp u4.mp := ((hext1.trans hext2).trans hext3).trans hext4
  have hLfp4 : LfpClause u4.mp.base2.acval hsem.datum := u4.lfpClause_of_mem hmemD4
  rcases hrec.env_eq with rfl
  exact ⟨u4, hextAll, hmemD4, hLfp4⟩

/-- **Rules-tier ZFC model-extension theorem (`rulesJW`)** for any `k`-member
uniform inductive block. -/
theorem declUniformBlock_rulesJW
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hthm : ThmValOk u.mp)
    (hrec : UniformBlockRecord (rulesJW (md := md)) env spec env₂)
    (hsem : UniformBlockSemantics V μ (rulesJW (md := md)) env spec env₂ u) :
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧
      hsem.datum ∈ u₂.lfpBlocks ∧
      LfpClause u₂.mp.base2.acval hsem.datum :=
  declUniformBlockJ judgeFrames_rulesJ u hE hthm hrec hsem

/-- **Theorem-blind rules-tier ZFC model-extension theorem (`rulesJNDW`)** for
any `k`-member uniform inductive block (routes through `of_rulesJNDW`, ready
for `CoreFastThmBlind` / `IxVM-C`). -/
theorem declUniformBlock_rulesJNDW
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hthm : ThmValOk u.mp)
    (hrec : UniformBlockRecord (rulesJNDW (md := md)) env spec env₂)
    (hsem : UniformBlockSemantics V μ (rulesJW (md := md)) env spec env₂ u) :
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧
      hsem.datum ∈ u₂.lfpBlocks ∧
      LfpClause u₂.mp.base2.acval hsem.datum :=
  declUniformBlock_rulesJW u hE hthm hrec.of_rulesJNDW hsem

/-- **Host-kernel fueled-run ZFC model-extension theorem (`runJW .verified F`)**
for any `k`-member uniform inductive block (routes through `of_runJW`). -/
theorem declUniformBlock_runJW {F : Nat}
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hthm : ThmValOk u.mp)
    (hrec : UniformBlockRecord (runJW (md := md) .verified F) env spec env₂)
    (hsem : UniformBlockSemantics V μ (rulesJW (md := md)) env spec env₂ u) :
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧
      hsem.datum ∈ u₂.lfpBlocks ∧
      LfpClause u₂.mp.base2.acval hsem.datum :=
  declUniformBlock_rulesJW u hE hthm hrec.of_runJW hsem

/-- **Block model existence theorem (`blockModel_exists`)**: extending any
`EnvModelU V μ env` across a `UniformBlockRecord` yields a full `EnvModelM V μ env₂`
related by `ModelExt` (hence preserving `ThmValOk` via `ThmValOk.of_ext`). -/
theorem blockModel_exists {J : JudgementsW md}
    (hfr : ∀ e : Env md, JudgeFrames J.toJudgements e)
    {env env₂ : Env md} {spec : UniformBlockSpec md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (hthm : ThmValOk u.mp)
    (hrec : UniformBlockRecord J env spec env₂)
    (hsem : UniformBlockSemantics V μ J env spec env₂ u) :
    ∃ mp₂ : EnvModelM V μ env₂, ModelExt u.mp mp₂ ∧ ThmValOk mp₂ := by
  obtain ⟨u₂, hext, -, -⟩ := declUniformBlockJ hfr u hE hthm hrec hsem
  exact ⟨u₂.mp, hext, hthm.of_ext hext⟩

end TopLevel

end Ix.Kernel.Model.Uniform

