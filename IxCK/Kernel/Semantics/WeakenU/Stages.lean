module

public import IxCK.Kernel.Semantics.WeakenU.Core
import IxCK.Kernel.Semantics.DeclWeaken
import IxCK.Kernel.Verify.EnvWF

@[expose] public section

/-!
# Uniform block weakening: the installer stages (`WeakenU/Stages`)

Transport of the formers (`BlockIndsRunJ`), constructors (`BlockCtorsRunJ`), index sorts
(`BlockIdxSortsRunJ`) and projection tables (`BlockTablesRunJ`) of a uniform block record
along an abstract extension relation `R` (`EnvRelU`, `JudgeRelU`), together with the
installer environments' list shapes (`consBlockInds_consts`, `consBlockCtors_consts`) and
`UniformBlockFresh`, the freshness of everything a uniform block installs.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level LevelParam ConstantInfo ConstantVal IndCaps
  BlockShape BlockParts MemberShape blockParts? consBlockInds consBlockCtors consSumCtors
  blockCapsAt projTableName projFnName)

/-- Freshness in `X` of every constant a uniform block installs or guards: the formers,
their projection tables and projection functions, the constructors and the recursors. -/
structure UniformBlockFresh (X : Env md) (block : List (ConstantInfo md)) (nP : Nat) : Prop where
  members : ∀ p₀, blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members, X.find? ms.cvT.name = none
  projTables : ∀ p₀, blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members,
    X.find? (projTableName ms.cvT.name) = none
  projFns : ∀ p₀, blockParts? nP block = some p₀ → ∀ ms ∈ p₀.members, ∀ j,
    X.find? (projFnName ms.cvT.name j) = none
  ctors : ∀ p₀, blockParts? nP block = some p₀ → ∀ c ∈ p₀.allCtors, X.find? c.1.name = none
  recs : ∀ p₀, blockParts? nP block = some p₀ → ∀ rc ∈ p₀.recs, X.find? rc.cvR.name = none

/-! ## Installer environments as list extensions -/

theorem consBlockInds_consts_gen (p : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (L : List (ConstantInfo md)) (E : Env md),
      (consBlockInds p isRec cvTas i ⟨L ++ E.consts⟩).consts =
        (consBlockInds p isRec cvTas i ⟨L⟩).consts ++ E.consts
  | [], _, _, _ => rfl
  | cvTa :: rest, i, L, E =>
    consBlockInds_consts_gen p isRec rest (i + 1) (.indInfo cvTa (blockCapsAt p i isRec) :: L) E

theorem consBlockInds_consts (p : BlockShape md) (isRec : Bool) (cvTas : List (ConstantVal md))
    (i : Nat) (E : Env md) :
    (consBlockInds p isRec cvTas i E).consts =
      (consBlockInds p isRec cvTas i ⟨[]⟩).consts ++ E.consts :=
  consBlockInds_consts_gen p isRec cvTas i [] E

theorem consBlockCtors_consts_gen (nP : Nat) :
    ∀ (ctorss : List (List (ConstantVal md × Nat))) (L : List (ConstantInfo md)) (E : Env md),
      (consBlockCtors nP ctorss ⟨L ++ E.consts⟩).consts =
        (consBlockCtors nP ctorss ⟨L⟩).consts ++ E.consts
  | [], _, _ => rfl
  | cA :: rest, L, E => by
    show (consBlockCtors nP rest (consSumCtors nP cA ⟨L ++ E.consts⟩)).consts =
      (consBlockCtors nP rest (consSumCtors nP cA ⟨L⟩)).consts ++ E.consts
    rw [consSumCtors_eq_append, consSumCtors_eq_append]
    have h := consBlockCtors_consts_gen nP rest (sumCtorInfos nP cA ++ L) E
    simp only [List.append_assoc] at h
    exact h

theorem consBlockCtors_consts (nP : Nat) (ctorss : List (List (ConstantVal md × Nat)))
    (E : Env md) :
    (consBlockCtors nP ctorss E).consts = (consBlockCtors nP ctorss ⟨[]⟩).consts ++ E.consts :=
  consBlockCtors_consts_gen nP ctorss [] E

section Stages

variable {R : Env md → Env md → Prop} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop}

/-! ## Relation along the installer environments -/

theorem EnvRelU.consBlockInds (hR : EnvRelU R) (p : BlockShape md) (isRec : Bool) :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {E XE : Env md}, R E XE →
      (∀ cvTa ∈ cvTas, XE.find? (projTableName cvTa.name) = none) →
      (∀ cvTa ∈ cvTas, cvTa.name.isProjFnShape = false) →
      R (consBlockInds p isRec cvTas i E) (consBlockInds p isRec cvTas i XE)
  | [], _, _, _, hx, _, _ => hx
  | cvTa :: rest, i, E, XE, hx, hpt, hsh => by
    refine EnvRelU.consBlockInds hR p isRec (i := i + 1) (hR.cons hx ?_) ?_
      (fun c hc => hsh c (List.mem_cons_of_mem _ hc))
    · intro cv caps hc
      cases hc
      exact hpt cvTa List.mem_cons_self
    · intro c hc
      show Env.find? ⟨_ :: XE.consts⟩ _ = none
      rw [Ix.Kernel.Env.find?_cons, if_neg]
      · exact hpt c (List.mem_cons_of_mem _ hc)
      · intro heq
        have h1 := hsh cvTa List.mem_cons_self
        have h2 : (projTableName c.name).isProjFnShape = true := rfl
        change cvTa.name = projTableName c.name at heq
        rw [heq, h2] at h1
        exact nomatch h1

theorem EnvRelU.consSumCtors (hR : EnvRelU R) (nP : Nat) :
    ∀ {cs : List (ConstantVal md × Nat)} {E XE : Env md}, R E XE →
      R (consSumCtors nP cs E) (consSumCtors nP cs XE)
  | [], _, _, hx => hx
  | _ :: rest, _, _, hx =>
    EnvRelU.consSumCtors hR nP (cs := rest) (hR.cons hx (fun _ _ h => nomatch h))

theorem EnvRelU.consBlockCtors (hR : EnvRelU R) (nP : Nat) :
    ∀ {ctorss : List (List (ConstantVal md × Nat))} {E XE : Env md}, R E XE →
      R (consBlockCtors nP ctorss E) (consBlockCtors nP ctorss XE)
  | [], _, _, hx => hx
  | cA :: rest, _, _, hx =>
    EnvRelU.consBlockCtors hR nP (ctorss := rest) (hR.consSumCtors nP (cs := cA) hx)

/-! ## Judgement-level stage pieces -/

theorem ConstantValRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {cv : ConstantVal md} {type' : Expr md} (hf : XE.find? cv.name = none)
    (h : ConstantValRunJ J E cv type') : ConstantValRunJ J XE cv type' := by
  obtain ⟨_, hres, hsh, hnd, hbv, hfv, hann, hlp, hcr, stype, u, hinf, hsort⟩ := h
  exact ⟨by rw [hf]; rfl, hres, hsh, hnd, hbv, hfv, hJ.annot hx hann, hlp,
    hR.constsResolve hx hcr, stype, u, hJ.infer hx hinf, hJ.sort hx hsort⟩

theorem ConstantValCheckJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {cv cv' : ConstantVal md} (hf : XE.find? cv.name = none)
    (h : ConstantValCheckJ J E cv cv') : ConstantValCheckJ J XE cv cv' := by
  obtain ⟨t, hr, rfl⟩ := h
  exact ⟨t, hr.weakenU hR hJ hx hf, rfl⟩

theorem StructDomsJ.weakenU (hJ : JudgeRelU R J W) {E XE : Env md} (hx : R E XE)
    {off n : Nat} {fvs doms : List (Expr md)} (h : StructDomsJ J E off fvs doms n) :
    StructDomsJ J XE off fvs doms n := fun i hi =>
  let ⟨a, b, ha, hb, hd⟩ := h i hi
  ⟨a, b, ha, hb, hJ.defeq hx hd⟩

theorem FieldSortsJ.weakenU (hJ : JudgeRelU R J W) {E XE : Env md} (hx : R E XE)
    {isProp large : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat}
    {sorts : List Level} (h : FieldSortsJ J E isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ J XE isProp large s nP fvs idxArgs n sorts := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsort, hle, hsub⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hs, hJ.infer hx hinf, hJ.sort hx hsort, hle, hsub⟩

theorem BlockFieldSortsJ.weakenU (hJ : JudgeRelU R J W) {E XE : Env md} (hx : R E XE)
    {isProp : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat}
    {sorts : List Level} {sub : Bool} (h : BlockFieldSortsJ J E isProp s nP fvs idxArgs n sorts sub) :
    BlockFieldSortsJ J XE isProp s nP fvs idxArgs n sorts sub := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsort, hle, hsub⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hs, hJ.infer hx hinf, hJ.sort hx hsort, hle, hsub⟩

/-! ## Stage 1: formers -/

/-- Every checked former is named after its member and is not projection-shaped. -/
theorem BlockIndsRunJ.cvTa_mem {E env₁ : Env md} {p₀ : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {sorts : List Level} {p₁ : BlockShape md}
    (h : BlockIndsRunJ J E p₀ isRec env₁ cvTas sorts p₁) {cvTa : ConstantVal md}
    (hc : cvTa ∈ cvTas) :
    ∃ ms ∈ p₀.members, cvTa.name = ms.cvT.name ∧ cvTa.name.isProjFnShape = false := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hm : i < p₀.members.length := h.len_eq ▸ hi
  have hs : i < sorts.length := by rw [h.sorts_len]; exact hm
  obtain ⟨rawTy, bs, ⟨t, hrun, heq⟩, -, -⟩ :=
    h.members_ok i p₀.members[i] cvTas[i] sorts[i] (List.getElem?_eq_getElem hm)
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hs)
  refine ⟨p₀.members[i], List.getElem_mem hm, ?_, ?_⟩
  · rw [heq]
  · rw [heq]; exact hrun.2.2.1

theorem BlockIndsRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE env₁ : Env md}
    (hx : R E XE) {p₀ : BlockParts md} {isRec : Bool} {cvTas : List (ConstantVal md)}
    {sorts : List Level} {p₁ : BlockShape md}
    (hfresh : ∀ ms ∈ p₀.members, XE.find? ms.cvT.name = none)
    (h : BlockIndsRunJ J E p₀ isRec env₁ cvTas sorts p₁) :
    BlockIndsRunJ J XE p₀ isRec (consBlockInds p₁ isRec cvTas 0 XE) cvTas sorts p₁ where
  k_pos := h.k_pos
  len_eq := h.len_eq
  sorts_len := h.sorts_len
  head_sort := h.head_sort
  members_ok := fun i ms cvTa s hm hc hs =>
    let ⟨rawTy, bs, hccv, hst, hev⟩ := h.members_ok i ms cvTa s hm hc hs
    ⟨rawTy, bs, hccv.weakenU hR hJ hx (hfresh ms (List.mem_of_getElem? hm)), hst, hev⟩
  agree_doms := fun i a b h0 hi hpos =>
    let ⟨tq0, tq, hq0, hq, hlen, hdoms⟩ := h.agree_doms i a b h0 hi hpos
    ⟨tq0, tq, hq0, hq, hlen, hdoms.weakenU hJ hx⟩
  env_eq := rfl

/-! ## Stage 1b: constructors -/

theorem BlockCtorRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W)
    {E XE E₁ X₁ : Env md} (hx0 : R E XE) (hx1 : R E₁ X₁) {p : BlockShape md}
    {ms : MemberShape md} {cvTa cvC cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    {sub : Bool} (hnone : E₁.find? cvC.name = none → X₁.find? cvC.name = none)
    (h : BlockCtorRunJ J E E₁ p ms cvTa cvC nF cvCa sorts sub) :
    BlockCtorRunJ J XE X₁ p ms cvTa cvC nF cvCa sorts sub := by
  obtain ⟨hccv, hres, cq, tq, xq, hcq, htq, hdoms, hxq, hfn, htk, hlen, hfd, hidx, hsorts⟩ := h
  have hf : X₁.find? cvC.name = none := by
    obtain ⟨_, hrun, _⟩ := hccv
    exact hnone (Option.isNone_iff_eq_none.mp hrun.1)
  exact ⟨hccv.weakenU hR hJ hx1 hf, hres, cq, tq, xq, hcq, htq, hdoms.weakenU hJ hx1, hxq, hfn,
    htk, hlen, fun x hxm => hR.constsResolve hx1 (hfd x hxm),
    fun e hem => ⟨hR.constsResolve hx0 (hidx e hem).1, (hidx e hem).2⟩,
    hsorts.weakenU hJ hx1⟩

theorem BlockCtorsRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W)
    {E XE E₁ X₁ : Env md} (hx0 : R E XE) (hx1 : R E₁ X₁) {p : BlockShape md}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))} {allSub : Bool}
    (hnone : ∀ ms ∈ p.members, ∀ c ∈ ms.ctors,
      E₁.find? c.1.name = none → X₁.find? c.1.name = none)
    (h : BlockCtorsRunJ J E E₁ p cvTas ctorsAs sortsss allSub) :
    BlockCtorsRunJ J XE X₁ p cvTas ctorsAs sortsss allSub := by
  refine ⟨h.1, h.2.1, fun mi ms cvTa csA ss hm ht hc hs => ?_⟩
  obtain ⟨hl1, hl2, hall⟩ := h.2.2 mi ms cvTa csA ss hm ht hc hs
  refine ⟨hl1, hl2, fun ci c cA sorts hmc hcc hsc => ?_⟩
  obtain ⟨hnf, sub, hsub, hcr⟩ := hall ci c cA sorts hmc hcc hsc
  exact ⟨hnf, sub, hsub, hcr.weakenU hR hJ hx0 hx1
    (hnone ms (List.mem_of_getElem? hm) c (List.mem_of_getElem? hmc))⟩

/-! ## Stage 2a: index sorts -/

theorem BlockIdxSortsRunJ.weakenU (hJ : JudgeRelU R J W) {E₁ X₁ : Env md} (hx1 : R E₁ X₁)
    {p : BlockShape md} {cvTas : List (ConstantVal md)} {isortss : List (List Level)}
    (h : BlockIdxSortsRunJ J E₁ p cvTas isortss) : BlockIdxSortsRunJ J X₁ p cvTas isortss := by
  refine ⟨h.1, fun mi ms cvTa isorts hm ht hi => ?_⟩
  obtain ⟨tq, hq, hfs⟩ := h.2 mi ms cvTa isorts hm ht hi
  exact ⟨tq, hq, hfs.weakenU hJ hx1⟩

/-! ## Stage 2c: projection tables -/

/-- A key absent from `A ++ B` is absent from `B`. -/
private theorem find?_append_none_right_st {A : List (ConstantInfo md)} {B : Env md} {k : Key md}
    (h : (⟨A ++ B.consts⟩ : Env md).find? k = none) : B.find? k = none := by
  unfold Env.find? at h ⊢
  rw [List.find?_append] at h
  cases hA : A.find? (·.name == k) with
  | some _ => rw [hA] at h; exact nomatch h
  | none => rw [hA] at h; exact h

/-- The projection tables transport over a common prefix `A`, adding the same tables. -/
theorem BlockTablesRunJ.weakenU (hR : EnvRelU R) {p : BlockShape md} {B XB : Env md}
    (hpt : ∀ ms ∈ p.members, B.find? (projTableName ms.cvT.name) = none →
      XB.find? (projTableName ms.cvT.name) = none)
    (hpf : ∀ ms ∈ p.members, ∀ j, B.find? (projFnName ms.cvT.name j) = none →
      XB.find? (projFnName ms.cvT.name j) = none)
    {L : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {E E' : Env md} (h : BlockTablesRunJ p L E E') :
    ∀ (A : List (ConstantInfo md)), E = ⟨A ++ B.consts⟩ → (∀ q ∈ L, q.1 ∈ p.members) →
      R ⟨A ++ B.consts⟩ ⟨A ++ XB.consts⟩ →
      ∃ added, E' = ⟨added ++ (A ++ B.consts)⟩ ∧
        BlockTablesRunJ p L ⟨A ++ XB.consts⟩ ⟨added ++ (A ++ XB.consts)⟩ := by
  induction h with
  | nil =>
    intro A hE _ _
    subst hE
    exact ⟨[], rfl, .nil⟩
  | @cons_table ms cA sorts rest env env' bodies hidx hbod hsz hbs hpfE hptE _ ih =>
    intro A hE hL hx
    subst hE
    have hms : ms ∈ p.members := hL _ List.mem_cons_self
    let tbl : ConstantInfo md := .projInfo ⟨ms.cvT.name, p.lps, p.nP, cA.1.name, cA.2,
      p.resSort, bodies, Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩
    obtain ⟨added, hE', hX⟩ := ih (tbl :: A) rfl (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      (hR.cons hx (fun _ _ h => nomatch h))
    refine ⟨added ++ [tbl], ?_, ?_⟩
    · rw [hE', List.append_assoc]; rfl
    · rw [List.append_assoc]
      exact .cons_table hidx hbod hsz
        (fun b hb => ⟨(hbs b hb).1, (hbs b hb).2.1, hR.constsResolve hx (hbs b hb).2.2.1,
          (hbs b hb).2.2.2⟩)
        (fun j hj => find?_append_none_of_base (hpfE j hj)
          (hpf ms hms j (find?_append_none_right_st (hpfE j hj))))
        (find?_append_none_of_base hptE (hpt ms hms (find?_append_none_right_st hptE))) hX
  | cons_skip hne _ ih =>
    intro A hE hL hx
    obtain ⟨added, hE', hX⟩ := ih A hE (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hx
    exact ⟨added, hE', .cons_skip hne hX⟩

end Stages

end Ix.Kernel.Semantics
