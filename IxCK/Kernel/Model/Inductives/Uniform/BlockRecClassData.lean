module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecDefs
import IxCK.Kernel.Model.Open.Sound
import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.Inductives.StructRead
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Iota

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w

section BlockClassData
variable {V : Type w} [SetTheory V] {md : Mode}

/-- Extract `RootBlockData` from any `EnvModelU` and `UniformRecsProof rulesJW`. -/
theorem rootBlock_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) : Nonempty (RootBlockData u h φ) := by
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  obtain ⟨mem0, hmem0, hneQ0, hall0, hnP0, _, hf0, _⟩ := h.members_stored 0 h.k_pos
  obtain ⟨D₀, mm0, hD₀Canon0, hD₀in, hAllD₀, hmm0, hmemD0⟩ :=
    findLfpFor_exists u hf0 hneQ0
  have hD₀Canon : u.lfpBlocks.find? (fun D' => D'.names == spec.memberNames) = some D₀ :=
    hall0 ▸ hD₀Canon0
  obtain ⟨hClause₀, hStored₀, hReads₀, hCtorReads₀⟩ := u.lfp_ok D₀ hD₀in
  have hOwn₀ : LfpOwn env D₀ := u.lfpCover.own D₀ hD₀in
  have hD₀len : D₀.names.length = D₀.k := u.lfpCover.len D₀ hD₀in
  have hD₀wid : D₀.N = D₀.k := u.lfpCover.wid D₀ hD₀in
  have hNames : D₀.names = spec.memberNames := hAllD₀.trans hall0
  have hK : D₀.k = spec.members.length := by
    rw [← hD₀len, hNames]; simp [UniformBlockSpec.memberNames]
  have hParamsLen : (D₀.params φ).length = spec.nP := by
    have h0 := (hOwn₀.capsCtors mm0 hmm0 mem0.cv mem0.caps (hmemD0.symm ▸ hf0)).2.2 φ
    exact h0.trans hnP0
  have hMemberKey : ∀ c, c < spec.members.length → ∀ mem, spec.members[c]? = some mem →
      D₀.member c = mem.cv.name := by
    intro c hc mem hmem
    unfold LfpDatum.member
    rw [hNames, UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map, hmem]
    rfl
  -- Per-member syntactic former reading (handles both direct and alias formers!)
  have hSynOk : ∀ idx, idx < spec.members.length →
      ∃ (mem : UniformMemberSpec md) (synTy : Expr md) (abSyn : List (Nat × Nat × AnnotTerm)),
      spec.members[idx]? = some mem ∧
      w.memberSynTys[idx]? = some synTy ∧
      synTy.hasFvar = false ∧
      synTy.looseBVarsBounded 0 = true ∧
      abSyn.length = spec.nP + mem.nIdx ∧
      (∀ d ∈ abSyn, d.2.1 ≠ 0) ∧
      denoteMeta m.acval env φ 0 synTy = some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ)))) ∧
      (∀ ρ : Nat → V,
        interp V ρ (m.acval mem.cv.name φ) ∈ˢ
          interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ)))) ∧
      (∀ ρ : Nat → V, ∀ ps : List V,
        SpineFit ρ ((abSyn.take spec.nP).map (·.2.2)) ps ↔ SpineFit ρ (D₀.params φ) ps) ∧
      (∀ ρ : Nat → V, ∀ ps : List V, SpineFit ρ (D₀.params φ) ps →
        (∀ is : List V,
          SpineFit (consList ps ρ) ((abSyn.drop spec.nP).map (·.2.2)) is ↔
            SpineFit (consList ps ρ) (D₀.ids idx φ) is) ∧
        (∀ is : List V, SpineFit (consList ps ρ) (D₀.ids idx φ) is →
          mem.nIdx = (D₀.ids idx φ).length ∧ D₀.w φ = spec.resSort.eval φ)) := by
    intro idx hidx
    obtain ⟨mem, hmem, _, _, _, _, hfm, _⟩ := h.members_stored idx hidx
    obtain ⟨mem', synTy, bs, s, hmem', hsyn, hstrip, hsEv, hdisj⟩ := h.member_syn_ok idx hidx
    rw [hmem] at hmem'; cases hmem'
    have hidxK : idx < D₀.k := hK ▸ hidx
    obtain ⟨cvR, capsR, hfR, hψR⟩ := hReads₀ idx hidxK
    rw [hMemberKey idx hidx mem hmem] at hfR
    rw [hfm] at hfR; cases hfR
    obtain ⟨taMem, abD, htaMem, htaEq, habMap, habPos, htaSyn⟩ := hψR φ
    have hwfMem := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfm)
    have hMemWd : ∀ ρ, WellDenotedV V ρ taMem :=
      u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfm) φ taMem htaMem
    have hMemIn : ∀ ρ, interp V ρ (m.acval mem.cv.name φ) ∈ˢ interp V ρ taMem :=
      u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfm) φ taMem htaMem
    -- Helper: read `e.stripPis n = some (bs', .sort s')` through `denoteMeta`
    have hstripSort : ∀ {n d : Nat} {e : Expr md} {bs' : List (Expr md × BinderMeta)}
        {s' : Level} {ea : AnnotTerm},
        e.stripPis n = some (bs', .sort s') →
        denoteMeta m.acval env φ d e = some ea →
        ∃ ab', ea = mkPisAV ab' (.sort (s'.eval φ)) ∧ ab'.length = n ∧ bs'.length = n ∧
          ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
            bs'[i]? = some b → ab'[i]? = some p → p.2.1 = pwBit φ b.2.pw := by
      intro n
      induction n with
      | zero =>
        intro d e bs' s' ea hst hdn
        cases e with
        | sort u0 =>
          simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, hu⟩ := hst
          obtain rfl := Expr.sort.inj hu
          simp only [denoteMeta, Option.some.injEq] at hdn
          subst hdn
          exact ⟨[], rfl, rfl, rfl, fun _ _ _ h0 _ => nomatch h0⟩
        | _ => simp [Ix.Kernel.Expr.stripPis] at hst
      | succ n ih =>
        intro d e bs' s' ea hst hdn
        cases e with
        | forallE dom bd mb =>
          simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hst
          obtain ⟨⟨bs0, bd0⟩, hst0, heq0⟩ := hst
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
          simp only [denoteMeta, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hdn
          obtain ⟨ta0, hta0, ba0, hba0, rfl⟩ := hdn
          have hstInst := stripPis_instantiate1_exact (k := 0) (v := .fvar d dom) hst0
          simp only [Expr.instantiate1] at hstInst
          obtain ⟨ab0, hbaEq, hab0Len, hbs0Len, hpw0⟩ := ih hstInst hba0
          subst hbaEq
          have hbs0Len' : bs0.length = n := by simpa using hbs0Len
          refine ⟨(0, pwBit φ mb.pw, ta0) :: ab0, rfl, by simp [hab0Len], by simp [hbs0Len'],
            fun i b p hb hp => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hp
            subst hb; subst hp; rfl
          | succ i' =>
            simp only [List.getElem?_cons_succ] at hb hp
            have hi' : i' < bs0.length := (List.getElem?_eq_some_iff.mp hb).1
            have hbi : bs0[i'] = b :=
              Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hb)
            have hb' : (bs0.zipIdx.map fun x =>
                (x.1.1.instantiate1 (.fvar d dom) x.2, x.1.2))[i']? =
                some (b.1.instantiate1 (.fvar d dom) i', b.2) := by
              simp [hi', hbi]
            exact hpw0 i' (b.1.instantiate1 (.fvar d dom) i', b.2) p hb' hp
        | _ => simp [Ix.Kernel.Expr.stripPis] at hst
    -- Obtain `synTy` scoping, reading, `WellDenotedV`, and equality with `taMem`
    have hSynCore : synTy.hasFvar = false ∧ synTy.looseBVarsBounded 0 = true ∧
        ∃ (abSyn : List (Nat × Nat × AnnotTerm)),
          abSyn.length = spec.nP + mem.nIdx ∧
          (∀ d ∈ abSyn, d.2.1 ≠ 0) ∧
          denoteMeta m.acval env φ 0 synTy = some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) ∧
          (∀ ρ, WellDenotedV V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ)))) ∧
          (∀ ρ, interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) = interp V ρ taMem) := by
      rcases hdisj with hEq | ⟨synRaw, stype, uS, hlbRaw, hnfRaw, han, _, _, hinf, _, hde⟩
      · subst hEq
        have htaEqSyn : taMem = mkPisAV abD (.sort (D₀.w φ)) := htaSyn _ _ _ hstrip
        obtain ⟨abSyn, htaStrip, habSynLen, _, _⟩ := hstripSort hstrip htaMem
        rw [hsEv φ] at htaStrip
        -- Prove `∀ d ∈ abSyn, d.2.1 ≠ 0` by comparing `mkPisAV abSyn (.sort _) = mkPisAV abD (.sort (D₀.w φ))`!
        have hEqD : mkPisAV abSyn (.sort (spec.resSort.eval φ)) = mkPisAV abD (.sort (D₀.w φ)) :=
          htaStrip.symm.trans htaEqSyn
        have habSynPos : ∀ d ∈ abSyn, d.2.1 ≠ 0 := by
          have hgoPos : ∀ (xs ys : List (Nat × Nat × AnnotTerm)) (w₁ w₂ : Nat),
              mkPisAV xs (.sort w₁) = mkPisAV ys (.sort w₂) → (∀ d ∈ ys, d.2.1 ≠ 0) →
              ∀ d ∈ xs, d.2.1 ≠ 0 := by
            intro xs
            induction xs with
            | nil => intro _ _ _ _ _ _ hx; exact nomatch hx
            | cons x xs ihx =>
              intro ys w₁ w₂ heq hy
              cases ys with
              | nil => simp [mkPisAV] at heq
              | cons y ys =>
                rcases x with ⟨x1, x2, x3⟩
                rcases y with ⟨y1, y2, y3⟩
                simp only [mkPisAV, AnnotTerm.pi.injEq] at heq
                obtain ⟨rfl, rfl, rfl, hrest⟩ := heq
                intro d hd
                rcases List.mem_cons.mp hd with rfl | hd
                · exact hy _ (.head _)
                · exact ihx ys w₁ w₂ hrest (fun d' hd' => hy d' (.tail _ hd')) d hd
          exact hgoPos abSyn abD _ _ hEqD habPos
        refine ⟨hwfMem.1, hwfMem.2.2.2.1, abSyn, habSynLen, habSynPos, htaStrip ▸ htaMem,
          fun ρ => htaStrip ▸ hMemWd ρ, fun ρ => by rw [← htaStrip]⟩
      · -- Alias former branch!
        have hnfMem : mem.cv.type.hasFvar = false := hwfMem.1
        have hlbMem : mem.cv.type.looseBVarsBounded 0 = true := hwfMem.2.2.2.1
        have hwsRaw : Expr.WScoped 0 synRaw := Expr.WScoped.of_not_hasFvar hnfRaw
        have hwsSyn : Expr.WScoped 0 synTy := Ix.Kernel.Model.annot_wscoped han hwsRaw
        have hnfSyn : synTy.hasFvar = false := Expr.not_hasFvar_of_fvarsBelow_zero hwsSyn.fvarsBelow
        have hlbSyn : synTy.looseBVarsBounded 0 = true :=
          Ix.Kernel.Model.annot_bounded han hlbRaw
        have hLbSyn : Expr.LeavesBounded synTy := fun l hl => by
          rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfSyn] at hl; exact nomatch hl
        have hCtxSyn : CtxOk m φ 0 [] synTy := CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfSyn)
        have hCtxMem : CtxOk m φ 0 [] mem.cv.type :=
          CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfMem)
        obtain ⟨synA, hsynDen⟩ := hJ.accepted φ hinf hwsSyn hlbSyn hLbSyn
        obtain ⟨stA, hstDen⟩ := hJ.reads φ hinf hwsSyn hlbSyn hLbSyn hCtxSyn hsynDen
        obtain ⟨hsynWd, _, _⟩ := hJ.infer φ hinf hwsSyn hlbSyn hLbSyn hCtxSyn hsynDen hstDen
        have hdeEq := hJ.defeq φ hde
          (Expr.WScoped.of_not_hasFvar hnfMem) hlbMem
          (fun l hl => by rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfMem] at hl; exact nomatch hl)
          hwsSyn hlbSyn hLbSyn hCtxMem hCtxSyn htaMem hsynDen
          (fun ρ _ => hMemWd ρ) hsynWd
        obtain ⟨abSyn, hsynEq, habSynLen, hbsLen, hpwSyn⟩ := hstripSort hstrip hsynDen
        rw [hsEv φ] at hsynEq
        obtain ⟨os, hos⟩ := openPisAtFvars_of_stripPis_sort (d := 0) hstrip
        have hpwAll := (infer_openPisAtFvars_pw_iff (u := .succ s) hinf hos hstrip
          (fun ty' hi' => Ix.Kernel.Rules.Infer.sort_inv hi')).2
        have habSynPos : ∀ d ∈ abSyn, d.2.1 ≠ 0 := by
          intro d hd
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
          have hbGet : bs[i]? = some bs[i] := List.getElem?_eq_getElem (by omega)
          rw [hpwSyn i bs[i] abSyn[i] hbGet (List.getElem?_eq_getElem hi)]
          intro hz
          have h0 := (hpwAll bs[i] (List.getElem_mem (by omega)) φ).mp hz
          simp [Level.eval] at h0
        refine ⟨hnfSyn, hlbSyn, abSyn, habSynLen, habSynPos, hsynEq ▸ hsynDen,
          fun ρ => hsynEq ▸ hsynWd ρ (by simp [Sat]),
          fun ρ => (hsynEq ▸ (hdeEq ρ (by simp [Sat])).symm)⟩
    obtain ⟨hnfSyn, hlbSyn, abSyn, habSynLen, habSynPos, hsynDen, hsynWd, hsynEqMem⟩ := hSynCore
    have hInterpEq : ∀ ρ, interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) =
        interp V ρ (mkPisAV abD (.sort (D₀.w φ))) := fun ρ =>
      (hsynEqMem ρ).trans (htaEq ρ)
    have habDlen : abD.length = spec.nP + (D₀.ids idx φ).length := by
      have h1 : (abD.map (·.2.2)).length = (D₀.pars idx φ ++ D₀.ids idx φ).length :=
        congrArg List.length habMap
      simp only [List.length_map, List.length_append, hClause₀.parsLen idx hidxK φ, hParamsLen] at h1
      exact h1
    have hTakeEq : ∀ (ρ : Nat → V) (ps : List V),
        SpineFit ρ ((abSyn.take spec.nP).map (·.2.2)) ps ↔ SpineFit ρ (D₀.params φ) ps := by
      intro ρ ps
      have htk := (mkPisAV_sort_eq_inv_take (n := spec.nP) (by omega) (by omega)
        habSynPos habPos (hInterpEq ρ)).1 ps
      have hDtake : (abD.take spec.nP).map (·.2.2) = D₀.pars idx φ := by
        rw [List.map_take, habMap,
          List.take_append_of_le_length (by rw [hClause₀.parsLen idx hidxK φ, hParamsLen]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [hClause₀.parsLen idx hidxK φ, hParamsLen]; exact Nat.le_refl _)]
      rw [hDtake] at htk
      refine htk.trans ⟨fun hps => ?_, fun hps => ?_⟩
      · have hsat : Sat V (D₀.pars idx φ).reverse (consList ps ρ) := sat_reverse_of_spineFit hps
        have hsat' : Sat V (D₀.params φ).reverse (consList ps ρ) := hClause₀.parsSatInv idx hidxK φ _ hsat
        exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hps, hClause₀.parsLen idx hidxK φ]) hsat'
      · have hsat : Sat V (D₀.params φ).reverse (consList ps ρ) := sat_reverse_of_spineFit hps
        have hsat' : Sat V (D₀.pars idx φ).reverse (consList ps ρ) := hClause₀.parsSat idx hidxK φ _ hsat
        exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hps, ← hClause₀.parsLen idx hidxK φ]) hsat'
    refine ⟨mem, synTy, abSyn, hmem, hsyn, hnfSyn, hlbSyn, habSynLen, habSynPos, hsynDen, hsynWd,
      fun ρ => by rw [hsynEqMem ρ]; exact hMemIn ρ, hTakeEq, fun ρ ps hps => ?_⟩
    have hpsSyn : SpineFit ρ ((abSyn.take spec.nP).map (·.2.2)) ps := (hTakeEq ρ ps).mpr hps
    have hDropEq := (mkPisAV_sort_eq_inv_take (n := spec.nP) (by omega) (by omega)
      habSynPos habPos (hInterpEq ρ)).2 ps hpsSyn
    have hDdrop : (abD.drop spec.nP).map (·.2.2) = D₀.ids idx φ := by
      rw [List.map_drop, habMap,
        List.drop_append_of_le_length (by rw [hClause₀.parsLen idx hidxK φ, hParamsLen]; exact Nat.le_refl _)]
      simp [hClause₀.parsLen idx hidxK φ, hParamsLen]
    have hgen := mkPisAV_sort_eq_inv_gen
      (fun d hd => habSynPos d (List.mem_of_mem_drop hd))
      (fun d hd => habPos d (List.mem_of_mem_drop hd)) hDropEq
    refine ⟨fun is => by rw [← hDdrop]; exact hgen.1 is, fun is his => ?_⟩
    have hisSyn : SpineFit (consList ps ρ) ((abSyn.drop spec.nP).map (·.2.2)) is :=
      (hgen.1 is).mpr (by rwa [hDdrop])
    obtain ⟨hlenD, hwD⟩ := hgen.2 is hisSyn
    simp only [List.length_drop, habSynLen, habDlen] at hlenD
    exact ⟨by omega, hwD.symm⟩
  have hSynDropPi : ∀ (idx : Nat) (hidx : idx < spec.members.length)
      {synTy : Expr md} {abSyn : List (Nat × Nat × AnnotTerm)},
      w.memberSynTys[idx]? = some synTy →
      denoteMeta m.acval env φ 0 synTy = some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) →
      ∀ (ρ : Nat → V) (ps : List V), SpineFit ρ (D₀.params φ) ps →
        interp V (consList ps ρ) (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) =
          piTeleR 1 (teleOfFields (consList ps ρ) (D₀.ids idx φ)) (fun _ => (univ (D₀.w φ) : V)) := by
    intro idx hidx synTy abSyn hsyn hden ρ ps hps
    have hidxK : idx < D₀.k := hK ▸ hidx
    obtain ⟨mem, synTy0, abSyn0, hmem0, hsyn0, hnfSyn, hlbSyn, habSynLen, habSynPos, hsynDen0, hsynWd, _, hTakeEq, _⟩ :=
      hSynOk idx hidx
    rw [hsyn0] at hsyn; cases hsyn
    have hAbEq : abSyn = abSyn0 := by
      have h1 : mkPisAV abSyn (.sort (spec.resSort.eval φ)) = mkPisAV abSyn0 (.sort (spec.resSort.eval φ)) :=
        Option.some.inj (hden.symm.trans hsynDen0)
      have hgo : ∀ (as bs : List (Nat × Nat × AnnotTerm)) (w₁ w₂ : Nat),
          mkPisAV as (.sort w₁) = mkPisAV bs (.sort w₂) → as = bs := by
        intro as; induction as with
        | nil => intro bs _ _ heq; cases bs with | nil => rfl | cons _ _ => simp [mkPisAV] at heq
        | cons a as ih =>
          intro bs w₁ w₂ heq; cases bs with
          | nil => simp [mkPisAV] at heq
          | cons b bs =>
            rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
            simp only [mkPisAV, AnnotTerm.pi.injEq] at heq
            obtain ⟨rfl, rfl, rfl, hrest⟩ := heq
            exact congrArg _ (ih bs w₁ w₂ hrest)
      exact hgo abSyn abSyn0 _ _ h1
    subst hAbEq
    obtain ⟨mem1, hmem1, _, _, _, _, hfm, _⟩ := h.members_stored idx hidx
    rw [hmem0] at hmem1; cases hmem1
    obtain ⟨cvR, capsR, hfR, hψR⟩ := hReads₀ idx hidxK
    rw [hMemberKey idx hidx mem hmem0] at hfR
    rw [hfm] at hfR; cases hfR
    obtain ⟨taMem, abD, htaMem, htaEq, habMap, habPos, _⟩ := hψR φ
    have hInterpEq : interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) =
        interp V ρ (mkPisAV abD (.sort (D₀.w φ))) := by
      rw [← htaEq ρ]
      obtain ⟨mem2, syn2, _, _, hmem2, hsyn2, _, _, hdisj⟩ := h.member_syn_ok idx hidx
      rw [hmem0] at hmem2; cases hmem2
      rw [hsyn0] at hsyn2; cases hsyn2
      rcases hdisj with hEq | ⟨synRaw, stype, uS, _, _, _, _, _, _, _, hde⟩
      · rw [hEq] at htaMem; rw [Option.some.inj (hsynDen0.symm.trans htaMem)]
      · have hwfMem := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfm)
        have hnfMem : mem.cv.type.hasFvar = false := hwfMem.1
        have hlbMem : mem.cv.type.looseBVarsBounded 0 = true := hwfMem.2.2.2.1
        have hMemWd : ∀ σ, WellDenotedV V σ taMem :=
          u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfm) φ taMem htaMem
        have hfa : Rules.Frame 0 mem.cv.type := ⟨Expr.WScoped.of_not_hasFvar hnfMem, hlbMem,
          fun l hl => by rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfMem] at hl; exact nomatch hl⟩
        have hfb : Rules.Frame 0 synTy := ⟨Expr.WScoped.of_not_hasFvar hnfSyn, hlbSyn,
          fun l hl => by rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfSyn] at hl; exact nomatch hl⟩
        have hdeEq := defeq_pointwise_of_envModelM u.mp (σ := fun _ => pt) hde hfa hfb htaMem hsynDen0
          (hMemWd _) (hsynWd _) (fun l hl => by
            rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfMem,
                Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfSyn] at hl; exact nomatch hl)
        have hbvM := denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hnfMem) hlbMem htaMem
        have hbvS := denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hnfSyn) hlbSyn hsynDen0
        have h1 := interp_fvar_frame_eq_consList hbvM (fun _ => pt) ρ
        have h2 := interp_fvar_frame_eq_consList hbvS (fun _ => pt) ρ
        simp only [List.range_zero, List.map_nil, consList_nil] at h1 h2
        exact h2.symm.trans (hdeEq.symm.trans h1)
    have habDlen : abD.length = spec.nP + (D₀.ids idx φ).length := by
      have h1 := congrArg List.length habMap
      simp only [List.length_map, List.length_append, hClause₀.parsLen idx hidxK φ, hParamsLen] at h1
      exact h1
    have hpsSyn : SpineFit ρ ((abSyn.take spec.nP).map (·.2.2)) ps := (hTakeEq ρ ps).mpr hps
    have hDropEq := (mkPisAV_sort_eq_inv_take (n := spec.nP) (by omega) (by omega)
      habSynPos habPos hInterpEq).2 ps hpsSyn
    have hDdrop : (abD.drop spec.nP).map (·.2.2) = D₀.ids idx φ := by
      rw [List.map_drop, habMap,
        List.drop_append_of_le_length (by rw [hClause₀.parsLen idx hidxK φ, hParamsLen]; exact Nat.le_refl _)]
      simp [hClause₀.parsLen idx hidxK φ, hParamsLen]
    rw [hDropEq, ← piTeleR_teleOfFields_eq_mkPisAV (ℓ := 1)
      (fun d hd => ⟨fun h0 => absurd h0 (habPos d (List.mem_of_mem_drop hd)), fun h0 => nomatch h0⟩), hDdrop]
    rfl
  -- Parameter telescope from `syn0` via `h.g_params_open`
  obtain ⟨mem0', syn0, abSyn0, _, hsyn0, hnf0, hlb0, hab0Len, _, hden0, hwd0, _, hTake0, _⟩ :=
    hSynOk 0 h.k_pos
  obtain ⟨rest0, hop0⟩ := h.g_params_open syn0 hsyn0
  obtain ⟨pBs0, restA0, hpBs0Len, hEq0, _, hpDoms0⟩ := openPisAtFvars_denoteMeta hop0 hden0
  have hTakeAb0 : pBs0 = abSyn0.take spec.nP := by
    have hgo : ∀ (n : Nat) (as bs : List (Nat × Nat × AnnotTerm)) (ra rb : AnnotTerm),
        as.length = n → n ≤ bs.length → mkPisAV as ra = mkPisAV bs rb → as = bs.take n := by
      intro n
      induction n with
      | zero => intro as _ _ _ hl _ _; exact List.eq_nil_of_length_eq_zero hl
      | succ n ih =>
        intro as bs ra rb hl hle heq
        cases as with
        | nil => simp at hl
        | cons a as =>
          cases bs with
          | nil => simp at hle
          | cons b bs =>
            obtain ⟨au, av, aA⟩ := a
            obtain ⟨bu, bv, bA⟩ := b
            simp only [mkPisAV, AnnotTerm.pi.injEq] at heq
            obtain ⟨rfl, rfl, rfl, hrest⟩ := heq
            simp only [List.take_succ_cons, List.cons.injEq, true_and]
            exact ih as bs ra rb (by simpa using hl) (by simpa using hle) hrest
    exact hgo spec.nP pBs0 abSyn0 restA0 _ hpBs0Len (by omega) hEq0.symm
  let paramAs : List AnnotTerm := pBs0.map (·.2.2)
  have hParamAsLen : paramAs.length = spec.nP := by simp [paramAs, hpBs0Len]
  have hParamFit : ∀ (ρ : Nat → V) (ps : List V),
      SpineFit ρ paramAs ps ↔ SpineFit ρ (D₀.params φ) ps := by
    intro ρ ps
    simp only [paramAs, hTakeAb0]
    exact hTake0 ρ ps
  have hFvsMatch0 := (fvarLeavesMatch_openPisAtFvars (base := []) hop0
    (fvarLeavesMatch_of_hasFvar_false hnf0)).1
  have hFvsWs0 := openPisAtFvars_WScoped hop0 (Expr.WScoped.of_not_hasFvar hnf0)
  have hFvsLb0 := (openPisAtFvars_looseBVarsBounded hop0 hlb0).1
  have hParamWd : ∀ (i : Nat) (pA : AnnotTerm), paramAs[i]? = some pA →
      ∀ σ : Nat → V, Sat V (paramAs.take i).reverse σ → WellDenotedV V σ pA := by
    have hgo : ∀ (xs : List (Nat × Nat × AnnotTerm)) (r : AnnotTerm) (ρ : Nat → V),
        WellDenotedV V ρ (mkPisAV xs r) →
        ∀ (i : Nat) (A : AnnotTerm), (xs.map (·.2.2))[i]? = some A →
          ∀ pre : List V, SpineFit ρ ((xs.map (·.2.2)).take i) pre →
            WellDenotedV V (consList pre ρ) A := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ h; exact nomatch h
      | cons x xs ih =>
        obtain ⟨u0, v0, D0⟩ := x
        intro r ρ hwd i A hA pre hsp
        cases i with
        | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hA
          subst hA
          cases pre with
          | nil =>
            simp only [consList]
            simp only [WellDenotedV, mkPisAV, WellDenoted_pi, AnnotValid_pi] at hwd
            exact ⟨hwd.1.1, hwd.2.1⟩
          | cons _ _ => exact hsp.elim
        | succ i' =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hA
          cases pre with
          | nil => exact hsp.elim
          | cons a pre' =>
            obtain ⟨ha, hrest⟩ := hsp
            have hwdNext : WellDenotedV V (cons a ρ) (mkPisAV xs r) := by
              simp only [WellDenotedV, mkPisAV, WellDenoted_pi, AnnotValid_pi] at hwd
              exact ⟨hwd.1.2 a ha, hwd.2.2.1 a ha⟩
            simpa [consList] using ih r (cons a ρ) hwdNext i' A hA pre' hrest
    intro i pA hpA σ hsat
    have hsp := spineFit_frameIdx_of_sat hsat
    have hwdA := hgo pBs0 restA0 (shiftE (paramAs.take i).length 0 σ) (hEq0 ▸ hwd0 _) i pA hpA
      (Ix.Kernel.Semantics.frameIdx (paramAs.take i).length σ) hsp
    rwa [consList_frameIdx] at hwdA
  refine ⟨⟨D₀, hD₀Canon, hD₀in, hClause₀, hStored₀, hReads₀, hCtorReads₀, hOwn₀, hNames, hK, hD₀wid,
    hParamsLen, hSynOk, hSynDropPi, paramAs, hParamAsLen, ?_, hParamFit⟩⟩
  intro i fv pA hfv hpA
  have hfv' : ∃ dom, fv = .fvar i dom := by
    obtain ⟨dom, heq⟩ := openPisAtFvars_getElem? hop0 hfv
    exact ⟨dom, by simpa using heq⟩
  have hws : Expr.WScoped i fv.fvarTypeD := by
    have h1 := openPisAtFvars_typeWScoped spec.nP hop0 (Expr.WScoped.of_not_hasFvar hnf0) i fv hfv
    simpa using h1
  have hlb : fv.fvarTypeD.looseBVarsBounded 0 = true := hFvsLb0 fv (List.mem_of_getElem? hfv)
  have hfm : FvarLeavesMatch w.g.params fv.fvarTypeD := by
    have h1 := hFvsMatch0 i fv hfv
    simp only [List.nil_append] at h1
    intro l hl
    obtain ⟨fv', hget', hty'⟩ := h1 l hl
    have hlt : l.1 < (w.g.params.take i).length := (List.getElem?_eq_some_iff.mp hget').1
    rw [List.getElem?_take_of_lt (by rw [List.length_take] at hlt; omega)] at hget'
    exact ⟨fv', hget', hty'⟩
  have hden : denoteMeta m.acval env φ i fv.fvarTypeD = some pA := by
    simp only [paramAs, List.getElem?_map] at hpA
    cases hpb : pBs0[i]? with
    | none => simp [hpb] at hpA
    | some p =>
      simp only [hpb, Option.map_some, Option.some.injEq] at hpA
      subst hpA
      simpa using (hpDoms0 i fv p hfv hpb).2
  exact ⟨hfv', hws, hlb, hfm, hden, hParamWd i pA hpA⟩

/-! ### 5.1.5: `RecClassMatchJ` pointwise equality & per-class `ClassDatum` -/


/-- Construct `CtorDatum` for every constructor `(c, j)`. -/
theorem ctorDatum_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (hc : c < w.g.cls.length) (cd : ClassDatum u h φ rb c)
    (hj : j < cd.ci.ctors.length) :
    Nonempty (CtorDatum u h φ rb cd j) := by
  let m := u.mp.base2
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  obtain ⟨ci', xs, hci', hxs, hxsLen, hxsAll⟩ := h.ctors_ok c hc
  rw [cd.hci] at hci'; cases hci'
  have hjXs : j < xs.length := by rw [hxsLen]; exact hj
  obtain ⟨cA, x, hcA, hx, hcvEq, hnFEq, hRecChecked⟩ := hxsAll j hjXs
  obtain ⟨cA', hcA', hCtorName0, hCtorFind0⟩ := cd.hCtorsAlign j hj
  rw [hcA] at hcA'; cases hcA'
  have hCtorName : x.cv.name = cd.D.ctorName cd.mc j := by rw [hcvEq]; exact hCtorName0
  have hCtorFind : env.find? x.cv.name = some (.ctorInfo x.cv cd.ci.nPc x.nF) := by
    rw [hcvEq, hnFEq]; exact hCtorFind0
  have hxGet : (w.g.ctors.getD c [])[j]? = some x := by
    simp [List.getD_eq_getElem?_getD, hxs, hx]
  have hjD : j < cd.D.nctors cd.mc := cd.hCtorsLen ▸ hj
  obtain ⟨_, hCtorR⟩ := cd.hCtorReads
  obtain ⟨cvL, nPcL, nFL, hFindL, hcvNf, hLpsAll, hParSatL, A, hCanonA, hOccA, hAψ⟩ :=
    hCtorR cd.mc cd.hmc j hjD
  rw [← hCtorName, hCtorFind] at hFindL
  cases hFindL
  obtain ⟨cvmC, capsmC, hFindM, hlpsEq⟩ := hLpsAll cd.mc cd.hmc
  rw [cd.hInd, cd.hFind] at hFindM; cases hFindM
  have hlpsNd : x.cv.levelParams.Nodup := by
    obtain ⟨cvmN, capsmN, hFindN, hndN⟩ := cd.hOwn.lvlNodup cd.mc cd.hmc
    rw [cd.hInd, cd.hFind] at hFindN; cases hFindN
    exact hlpsEq ▸ hndN
  obtain ⟨hDparLen, hDfieldsLen, abC, Tys, hADen, habCLen, hTysLen, hTysOk, hFieldsEq⟩ := hAψ ψ
  -- Extract `RecCtorCheckedJ` fields (keeping `hRecChecked` intact for the structure)
  have hRecUnf := hRecChecked
  unfold RecCtorCheckedJ at hRecUnf
  obtain ⟨_, hTyD0, _, dfvs, dres, ws, hopD, hws, hwsLen, hdresFn, hdresLen, _, _, _, _⟩ := hRecUnf
  have hTyD : uInstPisWith cd.ci.ds (x.cv.type.instantiateLevelParams x.cv.levelParams cd.ci.lvls) = some x.tyD := by
    by_cases hck : c < spec.members.length
    · obtain ⟨mem, _, ci0, hmem0, _, hci0, hmemC, hind0, hlvls0, _, _, _, _, _⟩ := h.member_classes c hck
      rw [cd.hci] at hci0; cases hci0
      obtain ⟨mem', hmem', _, _, _, _, hFindM', _⟩ := h.members_stored c hck
      rw [hmem0] at hmem'; cases hmem'
      rw [← hind0, cd.hFind] at hFindM'
      have hcvMEq : mem.cv = cd.cvC := by
        simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFindM'
        exact hFindM'.1.symm
      have hlpsSpec : x.cv.levelParams = spec.lps :=
        hlpsEq.symm.trans (hcvMEq ▸ h.member_lps mem (List.mem_of_getElem? hmem0))
      rw [hlvls0, ← hlpsSpec, Ix.Kernel.Expr.instantiateLevelParams_self]
      simpa [Ix.Kernel.targetCtorAt, hmemC] using hTyD0
    · obtain ⟨ci0, _, _, _, _, _, hci0, hmemNone, _⟩ := h.aux_classes c (by omega) hc
      rw [cd.hci] at hci0; cases hci0
      simpa [Ix.Kernel.targetCtorAt, hmemNone] using hTyD0
  -- Scoping and reading of `x.tyD` via `x.cv.type`
  have hwfX := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hCtorFind)
  have hlbX : x.cv.type.looseBVarsBounded 0 = true := hwfX.2.2.2.1
  have hnfX : x.cv.type.hasFvar = false := hwfX.1
  have hnfXInst : (x.cv.type.instantiateLevelParams x.cv.levelParams cd.ci.lvls).hasFvar = false := by
    have go : ∀ e : Expr md, e.hasFvar = false →
        (e.instantiateLevelParams x.cv.levelParams cd.ci.lvls).hasFvar = false := by
      intro e; induction e with
      | bvar _ => intro _; rfl
      | sort _ => intro _; rfl
      | const _ _ => intro _; rfl
      | lit _ => intro _; rfl
      | fvar _ _ _ => intro h; simp [Expr.hasFvar] at h
      | app f a ihf iha =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, ihf h.1, iha h.2]
      | lam t b _ iht ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1, ihb h.2]
      | forallE t b _ iht ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1, ihb h.2]
      | letE t v b _ iht ihv ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1.1, ihv h.1.2, ihb h.2]
      | proj _ _ s ihs =>
        intro h; exact ihs h
    exact go _ hnfX
  have hlbXInst : (x.cv.type.instantiateLevelParams x.cv.levelParams cd.ci.lvls).looseBVarsBounded 0 = true :=
    looseBVarsBounded_instantiateLevelParams hlbX
  have hLbOfFm : ∀ {e : Expr md}, FvarLeavesMatch w.g.params e → Expr.LeavesBounded e :=
    fun hfm => fvarLeavesMatch_leavesBounded (fun i fv hfv => by
      have hi : i < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp hfv).1
      exact (rb.hParamsFvs i fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi))).2.2.1) hfm
  have hTyDFr := uInstPisWith_frame (d := spec.nP) cd.ci.ds hTyD
    ⟨Expr.WScoped.of_not_hasFvar hnfXInst, hlbXInst, fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfXInst] at hl; exact nomatch hl⟩
    (fun a ha => ⟨(cd.hDsW a ha).1, (cd.hDsW a ha).2.1, hLbOfFm (cd.hDsW a ha).2.2⟩)
  have hTyDW : Expr.WScoped spec.nP x.tyD := hTyDFr.1
  have hTyDLb : x.tyD.looseBVarsBounded 0 = true := hTyDFr.2.1
  -- Read `x.cv.type` at `ψ` via `u.mp.type_reads`, then peel `ci.ds` via `denoteMeta_instPisAt_peel`
  obtain ⟨cvTyA, hcvTyDen⟩ := u.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem hCtorFind) ψ
  have hcvTyWd : ∀ ρ, WellDenotedV V ρ cvTyA :=
    u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hCtorFind) ψ cvTyA hcvTyDen
  have hcvTyInst0 : denoteMeta m.acval env φ 0
      (x.cv.type.instantiateLevelParams x.cv.levelParams cd.ci.lvls) = some cvTyA := by
    rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 x.cv.type, ← hlpsEq]
    exact hcvTyDen
  have hcvTyInstD : denoteMeta m.acval env φ spec.nP
      (x.cv.type.instantiateLevelParams x.cv.levelParams cd.ci.lvls) = some cvTyA :=
    denoteMeta_depth_of_closed m.acval_closed hnfXInst
      (fun k => denoteMeta_closed m.acval_erase m.cval_closed hnfXInst hlbXInst hcvTyInst0 1 k)
      hcvTyInst0 spec.nP
  obtain ⟨dsPis, hinstAt⟩ := uInstPisWith_eq_instPisAt cd.ci.ds hTyD
  obtain ⟨tyDA, hTyDDen0, hpeel⟩ :=
    Rules.denoteMeta_instPisAt_peel m.acval_closed (acval_inst_self_of m) cd.ci.ds hinstAt
      (Expr.WScoped.of_not_hasFvar hnfXInst)
      (fun a ha => ⟨(cd.hDsW a ha).1, (cd.hDsW a ha).2.1⟩)
      hcvTyInstD cd.hDsSp
  -- Decompose `cvTyA = mkPisAV pBsC bodyC` via `stripPis` on `x.cv.type` (from `cd.hOwn.ctorConcl`)
  have hTyDWd : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      WellDenotedV V (consList pVals ρ) tyDA := by
    obtain ⟨cvO, nPcO, nFO, hFindO, bsO, argsO, hStripO, _⟩ := cd.hOwn.ctorConcl cd.mc cd.hmc j hjD
    rw [← hCtorName, hCtorFind] at hFindO; cases hFindO
    obtain ⟨abO, bodyO, hcvEqO, habOLen, _⟩ := denoteMeta_stripPis hStripO hcvTyDen
    have hsplitO : abO = abO.take cd.ci.nPc ++ abO.drop cd.ci.nPc := (List.take_append_drop _ _).symm
    have hteleO : PiTeleAV cd.ci.nPc (mkPisAV abO bodyO)
        (((abO.take cd.ci.nPc).map (·.2.2)).reverse) (mkPisAV (abO.drop cd.ci.nPc) bodyO) := by
      have h1 := piTeleAV_mkPisAV (abO.take cd.ci.nPc) (mkPisAV (abO.drop cd.ci.nPc) bodyO)
      rw [← mkPisAV_append, ← hsplitO, List.length_take, habOLen,
        show min cd.ci.nPc (cd.ci.nPc + x.nF) = cd.ci.nPc by omega] at h1
      exact h1
    have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by
      rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
    have hpeel' := peelPis_of_piTeleAV cd.ci.nPc hteleO hdsAsLen
    rw [← hcvEqO, hpeel] at hpeel'
    have htyDAEq : tyDA = Ix.Kernel.Model.AnnotTerm.instSeq cd.dsAs (cd.dsAs.length - 1)
        (mkPisAV (abO.drop cd.ci.nPc) bodyO) := by
      rw [hdsAsLen]; exact Option.some.inj hpeel'
    intro ρ pVals hfit
    obtain ⟨hpaWd, hpsFit⟩ := cd.hDsFit ρ pVals hfit
    have hpsFit' : SpineFit (consList pVals ρ) (cd.D.params ψ) (cd.dsAs.map (interp V (consList pVals ρ))) :=
      ((lfp_closed_params_ids m cd.hReads cd.hClause cd.hmc ψ).1 ρ (consList pVals ρ) _).mp hpsFit
    have hSatC : Sat V ((abO.take cd.ci.nPc).map (·.2.2)).reverse
        (consList (cd.dsAs.map (interp V (consList pVals ρ))) (consList pVals ρ)) :=
      hParSatL ψ abO bodyO (hcvEqO ▸ hcvTyDen) (by omega) _ (sat_reverse_of_spineFit hpsFit')
    have hSpC : SpineFit (consList pVals ρ) ((abO.take cd.ci.nPc).map (·.2.2))
        (cd.dsAs.map (interp V (consList pVals ρ))) :=
      spineFit_of_sat_reverse (by simp [hdsAsLen, habOLen]) hSatC
    have hWdDrop : WellDenotedV V (chain V (consList pVals ρ) cd.dsAs)
        (mkPisAV (abO.drop cd.ci.nPc) bodyO) := by
      rw [chain_eq_consList]
      have hlenVal : (cd.dsAs.map (interp V (consList pVals ρ))).length = cd.ci.nPc := by
        simp [hdsAsLen]
      have h1 := wellDenotedV_mkPisAV_drop (as := cd.dsAs.map (interp V (consList pVals ρ)))
        (by rw [hlenVal, habOLen]; omega) (hcvEqO ▸ hcvTyWd (consList pVals ρ)) (by rw [hlenVal]; exact hSpC)
      rwa [hlenVal] at h1
    rw [htyDAEq]
    exact wellDenotedV_instSeq cd.dsAs hpaWd hWdDrop
  -- Open `x.nF` field binders via `openPisAtFvars_denoteMeta`
  obtain ⟨fBs, resA, hfBsLen, htyDAEq, hdresDen, hfDoms0⟩ := openPisAtFvars_denoteMeta hopD hTyDDen0
  obtain ⟨hdfvsLb, _⟩ := openPisAtFvars_looseBVarsBounded hopD hTyDLb
  have hdresDen' : denoteMeta m.acval env φ (spec.nP + x.nF)
      (Expr.mkAppN dres.getAppFn dres.getAppArgs) = some resA := by
    rwa [Ix.Kernel.Expr.mkAppN_getApp]
  obtain ⟨hdA, resArgAs, hhdDen, hResArgsSp0, hresAEq⟩ := denoteMeta_mkAppN_inv hdresDen'
  have hhdEq : hdA = m.acval cd.ci.ind ψ := by
    rw [hdresFn] at hhdDen
    simp only [denoteMeta, cd.hFind, ConstantInfo.toConstantVal, cd.hLvlsLen, ↓reduceIte,
      Option.some.injEq] at hhdDen
    exact hhdDen.symm
  subst hhdEq
  have hresArgsLen : resArgAs.length = cd.ci.nPc + cd.ci.nIdx := by
    rw [← denoteMetaSpine_length_eq hResArgsSp0, hdresLen]
  let resParAs : List AnnotTerm := resArgAs.take cd.ci.nPc
  let resIdxAs : List AnnotTerm := resArgAs.drop cd.ci.nPc
  have hResParLen : resParAs.length = cd.ci.nPc := by simp [resParAs, hresArgsLen]
  have hResIdxLen : resIdxAs.length = cd.ci.nIdx := by simp [resIdxAs, hresArgsLen]
  have hResSplit : resParAs ++ resIdxAs = resArgAs := List.take_append_drop _ _
  have hTyDDen : denoteMeta m.acval env φ spec.nP x.tyD =
      some (mkPisAV fBs (AnnotTerm.mkAppN (m.acval cd.ci.ind ψ) (resParAs ++ resIdxAs))) := by
    rw [hResSplit, ← hresAEq, ← htyDAEq]; exact hTyDDen0
  have hResArgsSp : DenoteMetaSpine m.acval env φ (spec.nP + x.nF)
      dres.getAppArgs (resParAs ++ resIdxAs) := by
    rw [hResSplit]; exact hResArgsSp0
  have hfDoms : ∀ (i : Nat) (fv : Expr md) (p : Nat × Nat × AnnotTerm),
      dfvs[i]? = some fv → fBs[i]? = some p →
      (∃ dom, fv = .fvar (spec.nP + i) dom) ∧
      p.1 = 0 ∧ fv.fvarTypeD.looseBVarsBounded 0 = true ∧
      Expr.WScoped (spec.nP + i) fv.fvarTypeD ∧
      denoteMeta m.acval env φ (spec.nP + i) fv.fvarTypeD = some p.2.2 := by
    intro i fv p hfv hp
    obtain ⟨h0, hden⟩ := hfDoms0 i fv p hfv hp
    exact ⟨openPisAtFvars_getElem? hopD hfv, h0, hdfvsLb fv (List.mem_of_getElem? hfv),
      openPisAtFvars_typeWScoped x.nF hopD hTyDW i fv hfv, hden⟩
  -- Canonical crest equality `x.tyD = uReplaceFVars (uNestKeyMap ci.ds holes) (A.instantiateLevelParams ...)`
  let holes : List (Expr md) := (List.range cd.D.k).map fun mm =>
    Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds
  have hHolesEq : holes = (List.range cd.D.names.length).map fun mm =>
      Expr.mkAppN (.const (cd.D.names.getD mm default) cd.ci.lvls) cd.ci.ds := by
    rw [cd.hDlen]; rfl
  have hTyDCanon : x.tyD = uReplaceFVars (uNestKeyMap cd.ci.ds holes)
      (A.instantiateLevelParams x.cv.levelParams cd.ci.lvls) := by
    rw [hHolesEq]
    exact tyD_eq_uReplaceFVars_canon hlpsNd (hlpsEq ▸ cd.hLvlsLen) hnfX
      (fun d hd => (cd.hDsW d hd).2.1) (cd.hDsLen.symm ▸ hCanonA) hTyD
  -- Check `A`'s fvars are `< ci.nPc + D.k`
  have hAfv : ∀ i ty, (i, ty) ∈ A.fvarLeaves → i < cd.ci.nPc + cd.D.k := by
    simp only [uNestCanonCrest, Option.map_eq_some_iff] at hCanonA
    obtain ⟨e0, he0, rfl⟩ := hCanonA
    have hfv0 : ∀ i ty, (i, ty) ∈ e0.fvarLeaves → i < cd.ci.nPc := by
      intro i ty hm
      rcases uInstPisWith_fvarLeaves (uNestPhs cd.ci.nPc) he0 (i, ty) hm with h1 | ⟨a, ha, h1⟩
      · rw [fvarLeaves_eq_nil_of_not_hasFvar hnfX] at h1; exact nomatch h1
      · exact uNestPhs_fvarLeaves_lt a ha i ty h1
    have go : ∀ e : Expr md, (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < cd.ci.nPc) →
        ∀ i ty, (i, ty) ∈ (uReplaceApps (uNestCanonSub cd.D.names (x.cv.levelParams.map .param) cd.ci.nPc)
          0 cd.ci.nPc e).fvarLeaves → i < cd.ci.nPc + cd.D.k := by
      intro e
      induction e with
      | bvar _ => intro _ _ _ hm; simp [uReplaceApps, Expr.fvarLeaves] at hm
      | sort _ => intro _ _ _ hm; simp [uReplaceApps, Expr.fvarLeaves] at hm
      | lit _ => intro _ _ _ hm; simp [uReplaceApps, Expr.fvarLeaves] at hm
      | fvar i ty _ =>
        intro hf i' t' hm
        simp only [uReplaceApps, Expr.fvarLeaves, List.mem_cons] at hm
        rcases hm with h0 | h0
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
          exact Nat.lt_of_lt_of_le (hf i' t' (by simp [Expr.fvarLeaves])) (Nat.le_add_right _ _)
        · exact Nat.lt_of_lt_of_le (hf i' t' (by simp [Expr.fvarLeaves, h0])) (Nat.le_add_right _ _)
      | const c vs =>
        intro _ i' t' hm
        simp only [uReplaceApps] at hm
        cases h1 : uAppHole? (uNestCanonSub cd.D.names (x.cv.levelParams.map .param) cd.ci.nPc) 0 cd.ci.nPc (.const c vs) with
        | none => simp [h1, Expr.fvarLeaves] at hm
        | some r =>
          rw [h1] at hm
          simp only [uAppHole?, Option.bind_eq_some_iff] at h1
          obtain ⟨⟨_, _⟩, _, hsub⟩ := h1
          simp only [uNestCanonSub] at hsub
          split at hsub
          · simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨m, hmIdx, rfl⟩ := hsub
            have hmLt := (findIdx?_eq_some_getElem hmIdx).1
            simp only [Option.getD_some, Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
            obtain ⟨rfl, _⟩ := Prod.mk.inj hm
            rw [cd.hDlen] at hmLt; omega
          · exact nomatch hsub
      | app fn arg ihf iha =>
        intro hf i' t' hm
        simp only [uReplaceApps] at hm
        cases h1 : uAppHole? (uNestCanonSub cd.D.names (x.cv.levelParams.map .param) cd.ci.nPc) 0 cd.ci.nPc (.app fn arg) with
        | none =>
          rw [h1] at hm
          simp only [Option.getD_none, Expr.fvarLeaves, List.mem_append] at hm
          rcases hm with h2 | h2
          · exact ihf (fun i t h' => hf i t (by simp [Expr.fvarLeaves, h'])) i' t' h2
          · exact iha (fun i t h' => hf i t (by simp [Expr.fvarLeaves, h'])) i' t' h2
        | some r =>
          rw [h1] at hm
          simp only [uAppHole?, Option.bind_eq_some_iff] at h1
          obtain ⟨⟨_, _⟩, _, hsub⟩ := h1
          simp only [uNestCanonSub] at hsub
          split at hsub
          · simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨m, hmIdx, rfl⟩ := hsub
            have hmLt := (findIdx?_eq_some_getElem hmIdx).1
            simp only [Option.getD_some, Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
            obtain ⟨rfl, _⟩ := Prod.mk.inj hm
            rw [cd.hDlen] at hmLt; omega
          · exact nomatch hsub
      | lam t b _ iht ihb =>
        intro hf i' t' hm
        simp only [uReplaceApps, Expr.fvarLeaves, List.mem_append] at hm
        rcases hm with h2 | h2
        · exact iht (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
        · exact ihb (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
      | forallE t b _ iht ihb =>
        intro hf i' t' hm
        simp only [uReplaceApps, Expr.fvarLeaves, List.mem_append] at hm
        rcases hm with h2 | h2
        · exact iht (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
        · exact ihb (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
      | letE t v b _ iht ihv ihb =>
        intro hf i' t' hm
        simp only [uReplaceApps, Expr.fvarLeaves, List.mem_append] at hm
        rcases hm with (h2 | h2) | h2
        · exact iht (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
        · exact ihv (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
        · exact ihb (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' h2
      | proj _ _ s ihs =>
        intro hf i' t' hm
        simp only [uReplaceApps, Expr.fvarLeaves] at hm
        exact ihs (fun i ty h' => hf i ty (by simp [Expr.fvarLeaves, h'])) i' t' hm
    exact go e0 hfv0
  -- Prepare `ra` for `uNestKeyMap cd.ci.ds holes`
  let ra : Nat → AnnotTerm := fun i =>
    if i < cd.ci.nPc then cd.dsAs.getD i default
    else AnnotTerm.mkAppN (m.acval (cd.D.member (i - cd.ci.nPc)) ψ) cd.dsAs
  have hHolesWsLb : ∀ mm, mm < cd.D.k →
      Expr.WScoped spec.nP (Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds) ∧
      (Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds).looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ spec.nP (Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds) =
        some (AnnotTerm.mkAppN (m.acval (cd.D.member mm) ψ) cd.dsAs) := by
    intro mm hmm
    obtain ⟨cvm, capsm, hfm, hlpsM⟩ := hLpsAll mm hmm
    have hwsE : Expr.WScoped spec.nP (Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds) := by
      have go : ∀ (fn : Expr md) (ys : List (Expr md)), Expr.WScoped spec.nP fn →
          (∀ a ∈ ys, Expr.WScoped spec.nP a) → Expr.WScoped spec.nP (Expr.mkAppN fn ys) := by
        intro fn ys; induction ys generalizing fn with
        | nil => intro h _; exact h
        | cons y ys ih => intro hfn hys; exact ih (.app fn y) (by simp [Expr.WScoped, hfn, hys y (.head _)]) (fun a ha => hys a (.tail _ ha))
      exact go _ cd.ci.ds (by simp [Expr.WScoped]) (fun d hd => (cd.hDsW d hd).1)
    have hlbE : (Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds).looseBVarsBounded 0 = true := by
      have go : ∀ (fn : Expr md) (ys : List (Expr md)), fn.looseBVarsBounded 0 = true →
          (∀ a ∈ ys, a.looseBVarsBounded 0 = true) → (Expr.mkAppN fn ys).looseBVarsBounded 0 = true := by
        intro fn ys; induction ys generalizing fn with
        | nil => intro h _; exact h
        | cons y ys ih => intro hfn hys; exact ih (.app fn y) (by simp [Expr.looseBVarsBounded, hfn, hys y (.head _)]) (fun a ha => hys a (.tail _ ha))
      exact go _ cd.ci.ds rfl (fun d hd => (cd.hDsW d hd).2.1)
    have hdenE : denoteMeta m.acval env φ spec.nP (Expr.mkAppN (.const (cd.D.member mm) cd.ci.lvls) cd.ci.ds) =
        some (AnnotTerm.mkAppN (m.acval (cd.D.member mm) ψ) cd.dsAs) := by
      refine denoteMeta_mkAppN (denoteMetaSpine_length_eq cd.hDsSp) ?_ (fun i a aa ha haa => ?_)
      · simp [denoteMeta, hfm, ConstantInfo.toConstantVal, hlpsM, hlpsEq, cd.hLvlsLen, ψ]
      · obtain ⟨aa', haa', hden⟩ := denoteMetaSpine_getElem? cd.hDsSp i a ha
        have hEq : aa' = aa := Option.some.inj (haa'.symm.trans haa)
        exact hEq ▸ hden
    exact ⟨hwsE, hlbE, hdenE⟩
  have hfAll : ∀ i r, uNestKeyMap cd.ci.ds holes i = some r →
      Expr.WScoped spec.nP r ∧ r.looseBVarsBounded 0 = true := by
    intro i r hfi
    simp only [uNestKeyMap, cd.hDsLen] at hfi
    split at hfi
    · exact ⟨(cd.hDsW r (List.mem_of_getElem? hfi)).1, (cd.hDsW r (List.mem_of_getElem? hfi)).2.1⟩
    · have hlt : i - cd.ci.nPc < cd.D.k := by
        have h1 := (List.getElem?_eq_some_iff.mp hfi).1
        simp [holes] at h1; exact h1
      simp only [holes, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at hfi
      subst hfi
      exact ⟨(hHolesWsLb _ hlt).1, (hHolesWsLb _ hlt).2.1⟩
  have hfMap : ∀ i, i < cd.ci.nPc + cd.D.k →
      ∃ r, uNestKeyMap cd.ci.ds holes i = some r ∧ Expr.WScoped spec.nP r ∧
        r.looseBVarsBounded 0 = true ∧ denoteMeta m.acval env φ spec.nP r = some (ra i) := by
    intro i hi
    by_cases hip : i < cd.ci.nPc
    · have hiDs : i < cd.ci.ds.length := cd.hDsLen.symm ▸ hip
      have hgetD : cd.ci.ds[i]? = some cd.ci.ds[i] := List.getElem?_eq_getElem hiDs
      obtain ⟨aa, haa, hden⟩ := denoteMetaSpine_getElem? cd.hDsSp i cd.ci.ds[i] hgetD
      have hraEq : ra i = aa := by
        simp only [ra, hip, ↓reduceIte, List.getD_eq_getElem?_getD, haa, Option.getD_some]
      exact ⟨cd.ci.ds[i], by simp [uNestKeyMap, cd.hDsLen, hip],
        (cd.hDsW _ (List.getElem_mem hiDs)).1, (cd.hDsW _ (List.getElem_mem hiDs)).2.1,
        hraEq ▸ hden⟩
    · have hmm : i - cd.ci.nPc < cd.D.k := by omega
      obtain ⟨hwsE, hlbE, hdenE⟩ := hHolesWsLb (i - cd.ci.nPc) hmm
      refine ⟨Expr.mkAppN (.const (cd.D.member (i - cd.ci.nPc)) cd.ci.lvls) cd.ci.ds, ?_,
        hwsE, hlbE, by simp only [ra, hip, ↓reduceIte]; exact hdenE⟩
      simp [uNestKeyMap, cd.hDsLen, hip, holes, List.getElem?_map, List.getElem?_range hmm]
  -- Apply `denoteMeta_uReplaceFVars_pis_agree`!
  obtain ⟨hPisAgree, ares, fEnd, raEnd, hfvE, hfE, hfallE, hEqE, hAE, hBE, hσE⟩ :=
    denoteMeta_uReplaceFVars_pis_agree m (n := x.nF) (M := cd.ci.nPc + cd.D.k) (d := spec.nP)
      (lps := x.cv.levelParams) (us := cd.ci.lvls)
      habCLen hfBsLen hopD hAfv hfMap hfAll hTyDCanon.symm
      (by simpa [ψ, hlpsEq] using hADen) hTyDDen
  -- Build `hSem`!
  refine ⟨⟨x, hxGet, hRecChecked, hCtorName, hCtorFind, hTyDW, hTyDLb, dfvs, dres, ws,
    hopD, hws, hwsLen, fBs, hfBsLen, resParAs, resIdxAs, hResParLen, hResIdxLen,
    hTyDDen, hResArgsSp, hfDoms, ?_⟩⟩
  intro ρ pVals hfit
  dsimp only
  let psC := cd.dsAs.map (interp V (consList pVals ρ))
  let ρc := consList psC ρ
  let σB := consList pVals ρ
  let σA := cd.D.frame ψ ρc (cd.D.carrier ψ ρc)
  obtain ⟨hpaWd, hpsFit⟩ := cd.hDsFit ρ pVals hfit
  have hpsLen : psC.length = cd.ci.nPc := by
    simp [psC, ← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
  -- Match frames `(σA, σB)` on `0 ..< cd.ci.nPc + cd.D.k`
  have hσMatch : ∀ i, i < cd.ci.nPc + cd.D.k → σA (cd.ci.nPc + cd.D.k - 1 - i) = interp V σB (ra i) := by
    intro i hi
    have hσAUnfold : σA = consList ((List.range cd.D.k).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) ρc := rfl
    by_cases hip : i < cd.ci.nPc
    · have hiAs : i < cd.dsAs.length := by rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]; exact hip
      simp only [ra, hip, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiAs, Option.getD_some]
      rw [hσAUnfold, consList_get_ge _ ρc _ (by simp; omega)]
      simp only [List.length_map, List.length_range]
      show consList psC ρ (cd.ci.nPc + cd.D.k - 1 - i - cd.D.k) = interp V σB cd.dsAs[i]
      rw [show cd.ci.nPc + cd.D.k - 1 - i - cd.D.k = psC.length - 1 - i by omega,
          consList_getElem psC ρ i (by omega)]
      simp [psC, σB]
    · have hmm : i - cd.ci.nPc < cd.D.k := by omega
      simp only [ra, hip, ↓reduceIte]
      rw [hσAUnfold]
      have hidxEq : cd.ci.nPc + cd.D.k - 1 - i =
          ((List.range cd.D.k).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))).length - 1 - (i - cd.ci.nPc) := by
        simp; omega
      rw [hidxEq, consList_getElem _ ρc (i - cd.ci.nPc) (by simp; exact hmm)]
      simp only [List.getElem_map, List.getElem_range]
      rw [interp_mkAppN, ← List.foldl_map (f := interp V σB) (g := app),
          interp_eq_of_closed (m.cval_closed _ _) σB ρ]
      exact (lfpClause_foldl_leaf_eq_holeVal u cd.hDin hmm ψ ρ psC hpsFit).symm
  -- `Sat V (cd.D.params ψ ++ Tys).reverse σA` for `FieldsEqOn`
  have hSatA : Sat V (cd.D.params ψ ++ Tys).reverse σA := by
    have hSatPar : Sat V (cd.D.params ψ).reverse ρc := sat_reverse_of_spineFit hpsFit
    have hCarMem : InTupleSpace (cd.D.w ψ) cd.D.N (cd.D.idx ψ ρc) (cd.D.carrier ψ ρc) :=
      lfpTuple_mem _ _ _ _
    have hSpHoles : SpineFit ρc Tys ((List.range cd.D.k).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) := by
      have hgo : ∀ (k0 : Nat), k0 ≤ cd.D.k →
          SpineFit (consList ((List.range (cd.D.k - k0)).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) ρc)
            (Tys.drop (cd.D.k - k0))
            (((List.range cd.D.k).drop (cd.D.k - k0)).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) := by
        intro k0
        induction k0 with
        | zero =>
          intro _
          rw [Nat.sub_zero, List.drop_of_length_le (by rw [hTysLen]; exact Nat.le_refl _),
              List.drop_of_length_le (by simp)]
          trivial
        | succ k0 ih =>
          intro hle
          have hmm : cd.D.k - (k0 + 1) < cd.D.k := by omega
          have hdropR : (List.range cd.D.k).drop (cd.D.k - (k0 + 1)) =
              (cd.D.k - (k0 + 1)) :: (List.range cd.D.k).drop (cd.D.k - (k0 + 1) + 1) := by
            rw [List.drop_eq_getElem_cons (by rw [List.length_range]; exact hmm), List.getElem_range]
          rw [List.drop_eq_getElem_cons (by rw [hTysLen]; exact hmm), hdropR, List.map_cons]
          refine ⟨?_, ?_⟩
          · obtain ⟨_, _, _, _, hMem⟩ := hTysOk (cd.D.k - (k0 + 1)) hmm
            have hTget : Tys.getD (cd.D.k - (k0 + 1)) default = Tys[cd.D.k - (k0 + 1)]'(by rw [hTysLen]; exact hmm) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hTysLen]; exact hmm)]
            rw [← hTget]
            exact hMem ρc (cd.D.carrier ψ ρc) hSatPar hCarMem
          · have hsub : cd.D.k - (k0 + 1) + 1 = cd.D.k - k0 := by omega
            have hsnoc : cons (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc) (cd.D.k - (k0 + 1)))
                (consList ((List.range (cd.D.k - (k0 + 1))).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) ρc) =
                consList ((List.range (cd.D.k - k0)).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) ρc := by
              rw [← hsub, List.range_succ, List.map_append, List.map_singleton, consList_append]; rfl
            rw [hsub, hsnoc]
            exact ih (by omega)
      simpa [consList] using hgo cd.D.k (Nat.le_refl _)
    have hSpFull : SpineFit ρ (cd.D.params ψ ++ Tys)
        (psC ++ (List.range cd.D.k).map (cd.D.holeVal ψ ρc (cd.D.carrier ψ ρc))) :=
      hpsFit.append hSpHoles
    have hsatFull := sat_reverse_of_spineFit hSpFull
    rwa [consList_append] at hsatFull
  have hSpAB : ∀ fs : List V, SpineFit σB (fBs.map (·.2.2)) fs ↔ SpineFit σA (cd.D.fields ψ cd.mc j) fs := by
    intro fs
    exact ((hPisAgree hσMatch).1 fs).symm.trans (hFieldsEq.spineFit_iff hSatA fs)
  have hDomEq : ∀ i F_B F_D, (fBs.map (·.2.2))[i]? = some F_B → (cd.D.fields ψ cd.mc j)[i]? = some F_D →
      ∀ vs : List V, SpineFit σB ((fBs.take i).map (·.2.2)) vs →
        interp V (consList vs σB) F_B = interp V (consList vs σA) F_D := by
    intro i F_B F_D hFB hFD vs hvs
    have hi : i < x.nF := by
      have h1 := (List.getElem?_eq_some_iff.mp hFB).1; simp [hfBsLen] at h1; exact h1
    have hvsLen : vs.length = i := by
      rw [SpineFit.length_eq hvs, List.length_map, List.length_take, hfBsLen]; omega
    have hFAget : (abC.map (·.2.2))[i]? = some ((abC.map (·.2.2))[i]'(by simp [habCLen]; exact hi)) :=
      List.getElem?_eq_getElem (by simp [habCLen]; exact hi)
    have h1 := ((hPisAgree hσMatch).2 i _ F_B hFAget hFB vs hvsLen).symm
    have hvsFitA : SpineFit σA ((abC.map (·.2.2)).take i) vs := by
      have hgo : ∀ (k : Nat) (as bs : List AnnotTerm) (pre xs : List V),
          as.length = bs.length →
          (∀ r A B, as[r]? = some A → bs[r]? = some B → ∀ q : List V, q.length = r →
            interp V (consList (pre ++ q) σA) A = interp V (consList (pre ++ q) σB) B) →
          SpineFit (consList pre σB) (bs.take k) xs →
          SpineFit (consList pre σA) (as.take k) xs := by
        intro k
        induction k with
        | zero => intro _ _ _ xs _ _ h; cases xs with | nil => trivial | cons _ _ => exact h.elim
        | succ k ih =>
          intro as bs pre xs hlen hag h
          cases as with
          | nil =>
            cases bs with
            | nil => cases xs with | nil => trivial | cons _ _ => exact h.elim
            | cons _ _ => simp at hlen
          | cons a as =>
            cases bs with
            | nil => simp at hlen
            | cons b bs =>
              cases xs with
              | nil => exact h.elim
              | cons x xs =>
                obtain ⟨hx, hrest⟩ := h
                have h0 : interp V (consList pre σA) a = interp V (consList pre σB) b := by
                  simpa using hag 0 a b rfl rfl [] rfl
                refine ⟨h0.symm ▸ hx, ?_⟩
                have hnext := ih as bs (pre ++ [x]) xs (by simpa using hlen) (fun r A B hA hB q hq => by
                  have h1 := hag (r + 1) A B (by simpa using hA) (by simpa using hB) (x :: q) (by simp [hq])
                  simpa [List.append_assoc] using h1)
                  (by rw [consList_append]; exact hrest)
                rwa [consList_append] at hnext
      have h1 := hgo i (abC.map (·.2.2)) (fBs.map (·.2.2)) [] vs (by simp [habCLen, hfBsLen])
        (fun r A B hA hB q hq => by simpa using (hPisAgree hσMatch).2 r A B hA hB q hq)
        (by simpa [List.map_take] using hvs)
      simpa [consList] using h1
    rw [h1]
    have hEqD := hFieldsEq.getD_eq hSatA i vs (by simp [habCLen]; exact hi) hvsFitA
    have hAgetD : (abC.map (·.2.2)).getD i default = (abC.map (·.2.2))[i]'(by simp [habCLen]; exact hi) := by
      simp [List.getD_eq_getElem?_getD, hFAget]
    have hDgetD : (cd.D.fields ψ cd.mc j).getD i default = F_D := by
      simp [List.getD_eq_getElem?_getD, hFD]
    rwa [hAgetD, hDgetD] at hEqD
  have hResEq : ∀ fs : List V, SpineFit σB (fBs.map (·.2.2)) fs →
      resIdxAs.map (interp V (consList fs σB)) =
        (cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA)) := by
    intro fs hfs
    have hfsD : SpineFit σA (cd.D.fields ψ cd.mc j) fs := (hSpAB fs).mp hfs
    have hfsLen : fs.length = x.nF := by
      rw [SpineFit.length_eq hfs, List.length_map, hfBsLen]
    have hResFitD : SpineFit ρc (cd.D.ids cd.mc ψ) ((cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA))) :=
      cd.hClause.resIdxFit ψ ρc (sat_reverse_of_spineFit hpsFit) cd.mc (Nat.lt_of_lt_of_le cd.hmc cd.hClause.kN) j hjD fs hfsD
    have hNIdxEq : cd.ci.nIdx = (cd.D.ids cd.mc ψ).length :=
      ((cd.hIdxOk ρ pVals hfit).2.2 _ hResFitD).1
    have hResDLen : (cd.D.resIdx ψ cd.mc j).length = cd.ci.nIdx := by
      have h1 := SpineFit.length_eq hResFitD
      simp only [List.length_map] at h1
      omega
    have hdresSplit : dres = Expr.mkAppN
        (Expr.mkAppN dres.getAppFn (dres.getAppArgs.take cd.ci.nPc))
        (dres.getAppArgs.drop cd.ci.nPc) := by
      have hApp : ∀ (fn : Expr md) (as bs : List (Expr md)),
          Expr.mkAppN (Expr.mkAppN fn as) bs = Expr.mkAppN fn (as ++ bs) := by
        intro fn as bs; induction as generalizing fn with
        | nil => rfl
        | cons a as ih => exact ih (.app fn a)
      rw [hApp, List.take_append_drop, Ix.Kernel.Expr.mkAppN_getApp]
    have hSpSplit : DenoteMetaSpine m.acval env φ (spec.nP + x.nF)
        (dres.getAppArgs.take cd.ci.nPc ++ dres.getAppArgs.drop cd.ci.nPc) (resParAs ++ resIdxAs) := by
      rwa [List.take_append_drop]
    obtain ⟨xas, yas, hcatEq, hSpPar, hSpIdx⟩ := denoteMetaSpine_append_inv hSpSplit
    have hxLen : xas.length = resParAs.length := by
      rw [← denoteMetaSpine_length_eq hSpPar, List.length_take, hdresLen, hResParLen]; omega
    have hParEq : xas = resParAs := by
      have h1 := congrArg (List.take resParAs.length) hcatEq
      rw [List.take_left, ← hxLen, List.take_left] at h1
      exact h1.symm
    have hIdxEq : yas = resIdxAs := by
      have h1 := congrArg (List.drop resParAs.length) hcatEq
      rw [List.drop_left, ← hxLen, List.drop_left] at h1
      exact h1.symm
    subst hParEq; subst hIdxEq
    have hfnBDen : denoteMeta m.acval env φ (spec.nP + x.nF)
        (Expr.mkAppN dres.getAppFn (dres.getAppArgs.take cd.ci.nPc)) =
        some (AnnotTerm.mkAppN (m.acval cd.ci.ind ψ) resParAs) := by
      refine denoteMeta_mkAppN (denoteMetaSpine_length_eq hSpPar) ?_ (fun i a aa ha haa => ?_)
      · rw [hdresFn]; simp [denoteMeta, cd.hFind, ConstantInfo.toConstantVal, cd.hLvlsLen, ψ]
      · obtain ⟨aa', haa', hden⟩ := denoteMetaSpine_getElem? hSpPar i a ha
        have hEq : aa' = aa := Option.some.inj (haa'.symm.trans haa)
        exact hEq ▸ hden
    have hAE' : denoteMeta m.acval env (Level.substFn φ x.cv.levelParams cd.ci.lvls)
        (cd.ci.nPc + cd.D.k + x.nF) ares =
        some (AnnotTerm.mkAppN (.bvar (x.nF + (cd.D.k - 1 - cd.mc))) (cd.D.resIdx ψ cd.mc j)) := by
      simpa [ψ, ← hlpsEq] using hAE
    exact (denoteMeta_uReplaceFVars_resIdx_agree m (n := cd.ci.nIdx)
      hResDLen hResIdxLen (by rw [List.length_drop, hdresLen]; omega)
      hfvE hfE hfallE (hEqE.trans hdresSplit) hAE' hfnBDen hSpIdx
      (hσE σA σB fs hfsLen hσMatch)).symm
  have hIdxOkC : IdxOk (cd.D.u cd.mc ψ) ρc (cd.D.ids cd.mc ψ) :=
    cd.hClause.idxOk ψ ρc (sat_reverse_of_spineFit hpsFit) cd.mc (Nat.lt_of_lt_of_le cd.hmc cd.hClause.kN)
  refine ⟨by rw [hResSplit, ← hresAEq, ← htyDAEq]; exact hTyDWd ρ pVals hfit,
    hSpAB, hDomEq, fun fs hfs => ?_, fun t ht fs => ?_⟩
  · have hEqR := hResEq fs hfs
    have hfsD : SpineFit σA (cd.D.fields ψ cd.mc j) fs := (hSpAB fs).mp hfs
    have hResFitD : SpineFit ρc (cd.D.ids cd.mc ψ) ((cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA))) :=
      cd.hClause.resIdxFit ψ ρc (sat_reverse_of_spineFit hpsFit) cd.mc
        (Nat.lt_of_lt_of_le cd.hmc cd.hClause.kN) j hjD fs hfsD
    have hResFitB : SpineFit ρc (cd.D.ids cd.mc ψ) (resIdxAs.map (interp V (consList fs σB))) :=
      hEqR.symm ▸ hResFitD
    have htMem : tupW (cd.D.u cd.mc ψ) (resIdxAs.map (interp V (consList fs σB))) ∈ˢ cd.D.idx ψ ρc cd.mc :=
      tupW_mem hResFitB
    have hProj := (t_eq_tupW_iff_projS hIdxOkC hResFitD htMem).mpr (congrArg (tupW (cd.D.u cd.mc ψ)) hEqR)
    have hHF : cd.D.HFits ψ ρc (cd.D.carrier ψ ρc)
        (tupW (cd.D.u cd.mc ψ) (resIdxAs.map (interp V (consList fs σB)))) cd.mc j fs := by
      refine ⟨hjD, hfsD, fun l hl => ?_⟩
      have hpl := hProj l hl
      rw [List.getElem?_map] at hpl
      cases he : (cd.D.resIdx ψ cd.mc j)[l]? with
      | none => simp [he] at hpl
      | some e =>
        simp only [he, Option.map_some, Option.some.injEq] at hpl
        exact ⟨e, rfl, hpl⟩
    have hCtorEq := cd.hClause.ctor cd.mc (Nat.lt_of_lt_of_le cd.hmc cd.hClause.kN) j ψ ρ psC fs _
      hpsFit htMem hHF
    rw [← hCtorName] at hCtorEq
    exact ⟨hEqR, hResFitB, hHF, hCtorEq⟩
  · constructor
    · rintro ⟨_, hfsD, hproj⟩
      have hfsB : SpineFit σB (fBs.map (·.2.2)) fs := (hSpAB fs).mpr hfsD
      have hEqR := hResEq fs hfsB
      have hResFitD : SpineFit ρc (cd.D.ids cd.mc ψ) ((cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA))) :=
        cd.hClause.resIdxFit ψ ρc (sat_reverse_of_spineFit hpsFit) cd.mc
          (Nat.lt_of_lt_of_le cd.hmc cd.hClause.kN) j hjD fs hfsD
      have hEqT : t = tupW (cd.D.u cd.mc ψ) ((cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA))) := by
        refine (t_eq_tupW_iff_projS hIdxOkC hResFitD ht).mp fun l hl => ?_
        obtain ⟨e, he, hval⟩ := hproj l hl
        rw [List.getElem?_map, he, Option.map_some, hval]
      exact ⟨hfsB, by rw [hEqR]; exact hEqT⟩
    · rintro ⟨hfsB, htEq⟩
      have hfsD : SpineFit σA (cd.D.fields ψ cd.mc j) fs := (hSpAB fs).mp hfsB
      have hEqR := hResEq fs hfsB
      have hResFitD : SpineFit ρc (cd.D.ids cd.mc ψ) ((cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA))) :=
        cd.hClause.resIdxFit ψ ρc (sat_reverse_of_spineFit hpsFit) cd.mc
          (Nat.lt_of_lt_of_le cd.hmc cd.hClause.kN) j hjD fs hfsD
      have hProj := (t_eq_tupW_iff_projS hIdxOkC hResFitD ht).mpr (by rw [← hEqR]; exact htEq)
      refine ⟨hjD, hfsD, fun l hl => ?_⟩
      have hpl := hProj l hl
      rw [List.getElem?_map] at hpl
      cases he : (cd.D.resIdx ψ cd.mc j)[l]? with
      | none => simp [he] at hpl
      | some e =>
        simp only [he, Option.map_some, Option.some.injEq] at hpl
        exact ⟨e, rfl, hpl⟩


end BlockClassData

end Ix.Kernel.Model.Uniform
