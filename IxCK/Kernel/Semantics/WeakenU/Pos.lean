module

public import IxCK.Kernel.Semantics.WeakenU.Core

@[expose] public section

/-!
# Uniform block weakening: the positivity half (`WeakenU/Pos`)

Transport of the positivity facts of a uniform block record from a leaf
environment `E` to an extension `XE` along an abstract relation `R`
(`EnvRelU R`, `JudgeRelU R J W`, `R E XE`):

* `nestHoles_weakenU` / `nestUniformOk_nestCtx` / `nestCtorNf_withFind`: the walk
  context's data functions under the swap `ctx.find? := XE.find?`;
* `PosFieldRunJ.weakenU` / `PosContCtorRunJ.weakenU` / `PosTeleRunJ.weakenU`: the
  carried positivity derivations, given every hole key is a stored inductive;
* `TblEntryOk.weakenU`: walked normal-form table entries, with the walk context
  switched from `p.nestCtx params E.find?` to `p.nestCtx params XE.find?`.

Side hypothesis: every block member is stored in `E` as an inductive.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level ConstantInfo ConstantVal IndCaps
  BlockShape NestCtx NestHole NestCtorNf nestHoles nestUniformOk nestCtorNf nestHoleImg
  nestCtorEntry)

/-! ## Side conditions -/

/-- Every hole key is a stored inductive of `E`. -/
def KeysIndU (E : Env md) (ks : List (Key md × Nat)) : Prop :=
  ∀ k ∈ ks, ∃ cv caps, E.find? k.1 = some (.indInfo cv caps)

section Transport

variable {R : Env md → Env md → Prop} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop}

mutual

theorem PosFieldRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : PosCtxJ md}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {dep : Nat} {e nf : Expr md} :
    PosFieldRunJ J W E ctx rootImgs inTbl holeKeys holeImgs dep e nf → KeysIndU E holeKeys →
    PosFieldRunJ J W XE ctx rootImgs inTbl holeKeys holeImgs dep e nf
  | .const hw hmf hnf, _ =>
    .const (hw.imp_right (hJ.whnf hx)) hmf hnf
  | .pi hw hmf hnf hb, hk =>
    .pi (hJ.whnf hx hw) hmf hnf (PosFieldRunJ.weakenU hR hJ hx hmem hb hk)
  | .hole (C := C) hw hlo hkey hlen hargs, hk => by
    obtain ⟨cv, caps, hE⟩ : ∃ cv caps, E.find? C = some (.indInfo cv caps) :=
      hk _ (List.mem_of_getElem? hkey)
    refine .hole (hJ.whnf hx hw) hlo hkey ?_ hargs
    rw [hR.find_indInfo hx hE]
    rw [hE] at hlen
    exact hlen
  | .cont (C := C) (wpKeys := wpKeys) (wpImgs := wpImgs) (nPc := nPc) (grp := grp) (ctors := ctors)
      hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm hct hnpc har hinf, hk => by
    have hgs : ∀ g ∈ grp, ∃ cv caps, E.find? g.1 = some (.indInfo cv caps) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      obtain ⟨cvM, capsM, _, _, hfM, _⟩ := hgm i hi
      exact ⟨cvM, capsM, hfM⟩
    have hwk : KeysIndU E wpKeys := by
      rcases hwp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hk
      · intro k hk'
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk'
        exact hmem n hn
    obtain ⟨csC, hmapM, hmatch, hall⟩ := hnpc
    refine .cont (grp := grp) (ctors := ctors) (hJ.whnf hx hw) (hR.find_indInfo hx hf) hnq hnc hnp hl hiargs hpargs hwp hpf
      ?_ ?_ ?_ ?_ ?_ har ?_
    · obtain ⟨C₀, cvC₀, caps₀, h0, hC, heq⟩ := hgrp
      exact ⟨C₀, cvC₀, caps₀, hR.find_indInfo hx h0, hC, heq⟩
    · intro i hi
      obtain ⟨cvM, capsM, sM, ibs, hfM, r⟩ := hgm i hi
      exact ⟨cvM, capsM, sM, ibs, hR.find_indInfo hx hfM, r⟩
    · intro g hg cn hcn cvCj nFj hfc hent
      obtain ⟨cvM, capsM, hEg⟩ := hgs g hg
      rw [hR.find_indInfo hx hEg] at hcn
      obtain ⟨cvCj', nPc', nFj', hEc, _⟩ := hall g hg cvM capsM hEg cn hcn
      have hXc := hR.find_ctorInfo hx hEc
      rw [hfc] at hXc
      cases hXc
      exact hcm g hg cn (by rw [hEg]; exact hcn) cvCj nFj hEc hent
    · intro c hc
      exact PosContCtorRunJ.weakenU hR hJ hx hmem (hct c hc) hwk hgs
    · refine ⟨csC, hR.mapM_ctorEntry hx C hmapM, hmatch, ?_⟩
      intro g hg cvM capsM hXg cn hcn
      obtain ⟨cvM', capsM', hEg⟩ := hgs g hg
      have hXg' := hR.find_indInfo hx hEg
      rw [hXg] at hXg'
      cases hXg'
      obtain ⟨cvCj, nPc', nFj, hEc, hent⟩ := hall g hg cvM capsM hEg cn hcn
      exact ⟨cvCj, nPc', nFj, hR.find_ctorInfo hx hEc, hent⟩
    · obtain ⟨t, ht⟩ := hinf
      exact ⟨t, hJ.infer hx ht⟩

theorem PosContCtorRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : PosCtxJ md}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)}
    {grp : List (Key md × Expr md)} {c : ConstantVal md × Nat} :
    PosContCtorRunJ J W E ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c → KeysIndU E wpKeys →
    (∀ g ∈ grp, ∃ cv caps, E.find? g.1 = some (.indInfo cv caps)) →
    PosContCtorRunJ J W XE ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c
  | .mk hcr hinf hsr hpt hdm hrm hbl htbl, hw, hg => by
    have hk : KeysIndU E (wpKeys ++ grp.map fun g => (g.1, nPc)) := by
      intro k hk
      rcases List.mem_append.mp hk with h | h
      · exact hw k h
      · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp h
        exact hg g hg'
    exact .mk hcr (hJ.infer hx hinf) (hJ.sort hx hsr)
      (PosTeleRunJ.weakenU hR hJ hx hmem hpt hk) hdm hrm hbl htbl

theorem PosTeleRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : PosCtxJ md}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {base nF j i : Nat}
    {cur hty : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)} :
    PosTeleRunJ J W E ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs →
    KeysIndU E holeKeys →
    PosTeleRunJ J W XE ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs
  | .nil heq hargs, _ => .nil heq hargs
  | .cons hcur hfd hord hnu hrest, hk =>
    .cons hcur (PosFieldRunJ.weakenU hR hJ hx hmem hfd hk) hord hnu
      (PosTeleRunJ.weakenU hR hJ hx hmem hrest hk)

end

/-- Root-frame form: hole keys are the members themselves. -/
theorem PosTeleRunJ.weakenU_root (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : PosCtxJ md}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop} {holeImgs : List (Expr md)}
    {base nF j i : Nat} {cur hty : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)}
    (h : PosTeleRunJ J W E ctx rootImgs inTbl (ctx.names.map (·, ctx.nP)) holeImgs
      base nF j cur ords domNfs i hty resArgs) :
    PosTeleRunJ J W XE ctx rootImgs inTbl (ctx.names.map (·, ctx.nP)) holeImgs
      base nF j cur ords domNfs i hty resArgs :=
  PosTeleRunJ.weakenU hR hJ hx hmem h (fun k hk => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
    exact hmem n hn)

/-! ## Walk-context data under the `find?` swap -/

theorem nestHoleImg_withFind (ctx : NestCtx md) (f : Key md → Option (ConstantInfo md)) :
    ∀ prog : List (NestHole md), nestHoleImg { ctx with find? := f } prog = nestHoleImg ctx prog
  | [] => rfl
  | h :: prog => by
    funext i
    simp only [nestHoleImg]
    rw [nestHoleImg_withFind ctx f prog]
    rfl

theorem nestCtorNf_withFind (ctx : NestCtx md) (f : Key md → Option (ConstantInfo md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (cv : ConstantVal md) (nds : List (Expr md × Ix.Kernel.BinderMeta)) (cur : Expr md) :
    nestCtorNf { ctx with find? := f } prog hi us ds cv nds cur =
      nestCtorNf ctx prog hi us ds cv nds cur := by
  unfold nestCtorNf
  rw [nestHoleImg_withFind ctx f prog]

theorem progHoleImgs_withFind (ctx : NestCtx md) (f : Key md → Option (ConstantInfo md))
    (prog : List (NestHole md)) :
    progHoleImgs { ctx with find? := f } prog = progHoleImgs ctx prog := by
  simp only [progHoleImgs, nestHoleImg_withFind]

theorem nestSeedOf_withFind (ctx : NestCtx md) (f : Key md → Option (ConstantInfo md))
    (holes : List (Expr md)) (I : Key md) (us : List Level) (ds : List (Expr md)) (nPc : Nat) :
    Ix.Kernel.nestSeedOf { ctx with find? := f } holes I us ds nPc =
      Ix.Kernel.nestSeedOf ctx holes I us ds nPc := rfl

theorem nestUniformOk_withFind (ctx : NestCtx md) (f : Key md → Option (ConstantInfo md))
    (cv : ConstantVal md) : nestUniformOk { ctx with find? := f } cv = nestUniformOk ctx cv :=
  rfl

theorem nestUniformOk_nestCtx (p : BlockShape md) (params : List (Expr md))
    (f g : Key md → Option (ConstantInfo md)) (cv : ConstantVal md) :
    nestUniformOk (p.nestCtx params f) cv = nestUniformOk (p.nestCtx params g) cv :=
  rfl

private theorem option_mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
      option_mapM_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem nestHoles_withFind (ctx : NestCtx md) (f : Key md → Option (ConstantInfo md))
    (h : ∀ n ∈ ctx.names, f n = ctx.find? n) :
    nestHoles { ctx with find? := f } = nestHoles ctx := by
  unfold nestHoles
  apply option_mapM_congr
  intro mm hmm
  have hlt : mm < ctx.names.length := List.mem_range.mp hmm
  have hin : ctx.names.getD mm default ∈ ctx.names := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  show (match f (ctx.names.getD mm default) with
    | some (.indInfo cv _) => _
    | _ => none) = _
  rw [h _ hin]
  rfl

theorem nestHoles_weakenU (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {p : BlockShape md}
    {params : List (Expr md)}
    (hmem : ∀ n ∈ p.memberNames, ∃ cv caps, E.find? n = some (.indInfo cv caps)) :
    nestHoles (p.nestCtx params XE.find?) = nestHoles (p.nestCtx params E.find?) :=
  nestHoles_withFind (p.nestCtx params E.find?) XE.find? (fun n hn => by
    obtain ⟨cv, caps, hE⟩ := hmem n hn
    exact (hR.find_indInfo hx hE).trans hE.symm)

/-! ## Table entries -/

theorem NestGroupJ.weakenU (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {ctxJ : PosCtxJ md}
    {bound : Nat} {us : List Level} {ds : List (Expr md)} {grp : List (Key md × Expr md)}
    (h : NestGroupJ E ctxJ bound us ds grp) : NestGroupJ XE ctxJ bound us ds grp := by
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨C₀, cv, caps, h0, heq⟩ := h.1
    exact ⟨C₀, cv, caps, hR.find_indInfo hx h0, heq⟩
  · obtain ⟨cvM, capsM, sM, ibs, hfM, r⟩ := h.2 i hi
    exact ⟨cvM, capsM, sM, ibs, hR.find_indInfo hx hfM, r⟩

theorem NestCtorOriginJ.weakenU (hR : EnvRelU R) {E XE : Env md} (hx : R E XE)
    {grp : List (Key md × Expr md)} {c : ConstantVal md × Nat}
    (h : NestCtorOriginJ E grp c) : NestCtorOriginJ XE grp c := by
  obtain ⟨g, hg, cvG, capsG, hfG, cn, hcn, nPc', hfc, hent⟩ := h
  exact ⟨g, hg, cvG, capsG, hR.find_indInfo hx hfG, cn, hcn, nPc', hR.find_ctorInfo hx hfc, hent⟩

theorem NestProgOk.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : NestCtx md} (f : Key md → Option (ConstantInfo md))
    {prog : List (NestHole md)} (h : NestProgOk J E ctx prog) :
    NestProgOk J XE { ctx with find? := f } prog := by
  induction h with
  | nil => exact .nil
  | frame _ hds hg hinf ih => exact .frame ih hds (hg.weakenU hR hx) (hJ.infer hx hinf)

/-- Every frame hole of a walked stack is a stored inductive. -/
theorem NestProgOk.keys_ind {E : Env md} {ctx : NestCtx md} {prog : List (NestHole md)}
    (h : NestProgOk J E ctx prog) :
    ∀ hh ∈ prog, ∃ cv caps, E.find? hh.key.cname = some (.indInfo cv caps) := by
  induction h with
  | nil => intro hh hm; exact absurd hm List.not_mem_nil
  | @frame wp grp us ds _ _ _ hg _ ih =>
    intro hh hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [List.mem_reverse, List.mem_mapIdx] at hm
      obtain ⟨i, hi, hhi⟩ := hm
      obtain ⟨cvM, capsM, _, _, hfM, _⟩ := hg.2 i hi
      subst hhi
      revert hfM
      rcases grp[i] with ⟨a, b⟩
      intro hfM
      exact ⟨cvM, capsM, hfM⟩
    · exact ih hh hm

theorem progHoleKeys_ind {E : Env md} {ctx : NestCtx md} {prog : List (NestHole md)}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    (h : NestProgOk J E ctx prog) : KeysIndU E (progHoleKeys ctx prog) := by
  intro k hk
  simp only [progHoleKeys, List.mem_append, List.mem_map, List.mem_reverse] at hk
  rcases hk with ⟨n, hn, rfl⟩ | ⟨hh, hm, rfl⟩
  · exact hmem n hn
  · exact h.keys_ind hh hm

theorem NestFrameOk.weakenU (hR : EnvRelU R) {E XE : Env md} (hx : R E XE) {ctx : NestCtx md}
    (f : Key md → Option (ConstantInfo md)) {holes0 : List (Expr md)}
    {ctorss : List (List (ConstantVal md × Nat))} {prog : List (NestHole md)} {us : List Level}
    {ds : List (Expr md)} {names : List (Key md)} {holes : List (Expr md)}
    {c : ConstantVal md × Nat} (h : NestFrameOk E ctx holes0 ctorss prog us ds names holes c) :
    NestFrameOk XE { ctx with find? := f } holes0 ctorss prog us ds names holes c := by
  rcases h with h | ⟨wp, grp, h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨wp, grp, h1, h2, h3, h4.weakenU hR hx, h5.weakenU hR hx⟩

theorem WalkedJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : NestCtx md}
    (f : Key md → Option (ConstantInfo md))
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {inTbl : NestCtorNf md → Prop}
    {prog : List (NestHole md)} {us : List Level} {ds : List (Expr md)} {names : List (Key md)}
    {holes : List (Expr md)} {c : ConstantVal md × Nat} {crest tyC : Expr md} {sC : Level}
    {ords : List Bool} {nds : List (Expr md × Ix.Kernel.BinderMeta)} {idx : Nat} {hty : Expr md}
    {resArgs : List (Expr md)} (hprog : NestProgOk J E ctx prog)
    (h : WalkedJ J W E ctx inTbl prog us ds names holes c crest tyC sC ords nds idx hty resArgs) :
    WalkedJ J W XE { ctx with find? := f } inTbl prog us ds names holes c crest tyC sC ords nds idx
      hty resArgs := by
  obtain ⟨hcr, hinf, hsr, hpt, hdm, hrm⟩ := h
  have hpt' := PosTeleRunJ.weakenU hR hJ hx hmem hpt (progHoleKeys_ind hmem hprog)
  refine ⟨hcr, hJ.infer hx hinf, hJ.sort hx hsr, ?_, hdm, hrm⟩
  rw [progHoleImgs_withFind]
  exact hpt'

theorem TblEntryOk.weakenU_withFind (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : NestCtx md}
    (f : Key md → Option (ConstantInfo md))
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))}
    {inTbl : NestCtorNf md → Prop} {e : NestCtorNf md}
    (h : TblEntryOk J W E ctx holes0 ctorss inTbl e) :
    TblEntryOk J W XE { ctx with find? := f } holes0 ctorss inTbl e := by
  obtain ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
    hprog, hfr, hw, he⟩ := h
  refine ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
    hprog.weakenU hR hJ hx f, hfr.weakenU hR hx f, hw.weakenU hR hJ hx f hmem hprog, ?_⟩
  rw [nestCtorNf_withFind]
  exact he

/-- **Table-entry transport** with the walk context switched to `XE.find?`. -/
theorem TblEntryOk.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {p : BlockShape md}
    {params : List (Expr md)}
    (hmem : ∀ n ∈ p.memberNames, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {holes0 : List (Expr md)} {ctorss : List (List (ConstantVal md × Nat))}
    {inTbl : NestCtorNf md → Prop} {e : NestCtorNf md}
    (h : TblEntryOk J W E (p.nestCtx params E.find?) holes0 ctorss inTbl e) :
    TblEntryOk J W XE (p.nestCtx params XE.find?) holes0 ctorss inTbl e :=
  TblEntryOk.weakenU_withFind hR hJ hx XE.find? hmem h

theorem ContFrameJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : PosCtxJ md}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {us : List Level}
    {ds : List (Expr md)} {grp : List (Key md × Expr md)} {ctors : List (ConstantVal md × Nat)}
    (h : ContFrameJ J W E ctx rootImgs inTbl wpKeys wpImgs us ds grp ctors)
    (hwk : KeysIndU E wpKeys) :
    ContFrameJ J W XE ctx rootImgs inTbl wpKeys wpImgs us ds grp ctors := by
  obtain ⟨hgrp, hcov, hct, ⟨tyF, hinf⟩, hall⟩ := h
  have hgs : ∀ g ∈ grp, ∃ cv caps, E.find? g.1 = some (.indInfo cv caps) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨cvM, capsM, _, _, hfM, _⟩ := hgrp.2 i hi
    exact ⟨cvM, capsM, hfM⟩
  refine ⟨hgrp.weakenU hR hx, ?_, fun c hc => (hct c hc).weakenU hR hJ hx hmem hwk hgs,
    ⟨tyF, hJ.infer hx hinf⟩, ?_⟩
  · intro g hg cn hcn cvCj nFj hfc hent
    obtain ⟨cvM, capsM, hEg⟩ := hgs g hg
    rw [hR.find_indInfo hx hEg] at hcn
    obtain ⟨cvCj', nPc', nFj', hEc, _⟩ := hall g hg cvM capsM hEg cn hcn
    have hXc := hR.find_ctorInfo hx hEc
    rw [hfc] at hXc
    cases hXc
    exact hcov g hg cn (by rw [hEg]; exact hcn) cvCj nFj hEc hent
  · intro g hg cvM capsM hXg cn hcn
    obtain ⟨cvM', capsM', hEg⟩ := hgs g hg
    have hXg' := hR.find_indInfo hx hEg
    rw [hXg] at hXg'
    cases hXg'
    obtain ⟨cvCj, nPc', nFj, hEc, hent⟩ := hall g hg cvM capsM hEg cn hcn
    exact ⟨cvCj, nPc', nFj, hR.find_ctorInfo hx hEc, hent⟩

theorem ContKeyPayload.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) {ctx : PosCtxJ md}
    (hmem : ∀ n ∈ ctx.names, ∃ cv caps, E.find? n = some (.indInfo cv caps))
    {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop} {key : Ix.Kernel.NestKey md}
    (h : ContKeyPayload J W E ctx rootImgs inTbl key) :
    ContKeyPayload J W XE ctx rootImgs inTbl key := by
  obtain ⟨grp, ctors, hnm, hfr⟩ := h
  refine ⟨grp, ctors, hnm, hfr.weakenU hR hJ hx hmem fun k hk => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
  exact hmem n hn

end Transport

end Ix.Kernel.Semantics
