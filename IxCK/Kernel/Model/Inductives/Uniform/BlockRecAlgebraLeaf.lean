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

section BlockAlgebraSection
variable {V : Type w} [SetTheory V] {md : Mode}

theorem ctor_inj_mem_carrier {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {c j : Nat} {cd : ClassDatum u h φ rb c} (ctd : CtorDatum u h φ rb cd j)
    {ρ : Nat → V} {pVals fs : List V}
    (hpFit : SpineFit ρ rb.paramAs pVals)
    (hFsFit : SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs) :
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let σB := consList pVals ρ
    let psC := cd.dsAs.map (interp V σB)
    cd.D.inj ψ cd.mc j fs ∈ˢ
      app (cd.D.carrier ψ (consList psC ρ) cd.mc)
        (tupW (cd.D.u cd.mc ψ) (ctd.resIdxAs.map (interp V (consList fs σB)))) := by
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let σB := consList pVals ρ
  let psC := cd.dsAs.map (interp V σB)
  have hSem := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
  have hSatPC : Sat V (cd.D.params ψ).reverse (consList psC ρ) :=
    sat_reverse_of_spineFit (cd.hDsFit ρ pVals hpFit).2
  have hEqLfp := lfpTuple_eq (cd.hClause.closed hSatPC) (cd.hClause.mono hSatPC)
    (cd.hClause.maps ψ _ hSatPC) (cd.hDwid ▸ cd.hmc)
  have hInSp := lfpTuple_mem (cd.D.w ψ) cd.D.N (cd.D.idx ψ (consList psC ρ)) (cd.D.Φ ψ (consList psC ρ))
  have htMem : tupW (cd.D.u cd.mc ψ) (ctd.resIdxAs.map (interp V (consList fs σB))) ∈ˢ
      cd.D.idx ψ (consList psC ρ) cd.mc := tupW_mem hSem.2.1
  change cd.D.inj ψ cd.mc j fs ∈ˢ app (lfpTuple _ _ _ _ cd.mc) _
  rw [← hEqLfp]
  exact (cd.hClause.fibre ψ _ hSatPC _ hInSp cd.mc (cd.hDwid ▸ cd.hmc) _ htMem _).mpr
    ⟨j, fs, hSem.2.2.1, rfl⟩

/-- **Gate G5 subsingleton field equality** (shared between `Algebra.Sound.unique` and
`RecRuleLaw` Regime 3): when `spec.resSort.eval φ = 0` and `spec.largeElim = true`,
any two field spines `fs₁, fs₂` fitting the unique constructor's field domains (even under
DIFFERENT fitting parameter spines `pVals₁, pVals₂`) with equal result-index tuples are EQUAL. -/
theorem subsingleton_fields_eq {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (hresZ : spec.resSort.eval φ = 0)
    (hLarge : spec.largeElim = true)
    (hc0 : 0 < w.g.cls.length) (hj0 : 0 < (w.g.ctors.getD 0 []).length) :
    let ctd := pr.ctdOf 0 hc0 0 hj0
    ∃ abC resC,
      denoteMeta u.mp.base2.acval env φ 0 ctd.x.cv.type = some (mkPisAV abC resC) ∧
      abC.length = spec.nP + ctd.x.nF ∧
      (∀ (q : Nat) (p1 p2 : Nat × Nat × AnnotTerm),
        (abC.drop spec.nP)[q]? = some p1 → ctd.fBs[q]? = some p2 → p1.2.2 = p2.2.2) ∧
      (∀ {ρ : Nat → V} {pVals₁ pVals₂ fs₁ fs₂ : List V},
        SpineFit ρ ((abC.take spec.nP).map (·.2.2)) pVals₁ →
        SpineFit ρ ((abC.take spec.nP).map (·.2.2)) pVals₂ →
        SpineFit (consList pVals₁ ρ) (ctd.fBs.map (·.2.2)) fs₁ →
        SpineFit (consList pVals₂ ρ) (ctd.fBs.map (·.2.2)) fs₂ →
        ctd.resIdxAs.map (interp V (consList fs₁ (consList pVals₁ ρ))) =
          ctd.resIdxAs.map (interp V (consList fs₂ (consList pVals₂ ρ))) →
        fs₁ = fs₂) := by
  let m := u.mp.base2
  let cd := pr.cdOf 0 hc0
  let ctd := pr.ctdOf 0 hc0 0 hj0
  rcases h.elim_ok with ⟨hFalse, _, _⟩ | ⟨_, _, _, _, _, _, hSub⟩
  · rw [hLarge] at hFalse; exact nomatch hFalse
  obtain ⟨hM1, _, hMem0Sub⟩ := hSub ⟨φ, hresZ⟩
  obtain ⟨mem0, _, ci0, hmem0, _, hci0, _, _, hlvls0, hds0, hnPc0, _, hctors0, _⟩ :=
    h.member_classes 0 (by omega)
  rw [cd.hci] at hci0; cases hci0
  obtain ⟨hCtLenLe, hSubC0⟩ := hMem0Sub mem0 hmem0
  obtain ⟨ci1, xs1, hci1, hxs1, hxs1Len, hCtOk1⟩ := h.ctors_ok 0 hc0
  rw [cd.hci] at hci1; cases hci1
  have hxsLenPos : 0 < xs1.length := by
    have : w.g.ctors.getD 0 [] = xs1 := by rw [List.getD_eq_getElem?_getD, hxs1]; rfl
    rwa [this] at hj0
  have hMemCtLen : mem0.ctors.length = 1 := by
    rw [hctors0, List.length_map] at hxs1Len; omega
  obtain ⟨c0, hMemCtEq⟩ : ∃ c0, mem0.ctors = [c0] := by
    cases hmc : mem0.ctors with
    | nil => simp [hmc] at hMemCtLen
    | cons a tl =>
      cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp [hmc] at hMemCtLen
  obtain ⟨cA0, x0, hcA0, hx0, hxcv0, hxnF0, _⟩ := hCtOk1 0 hxsLenPos
  have hxEq : x0 = ctd.x := by
    have h1 := ctd.hx
    rw [List.getD_eq_getElem?_getD, hxs1, Option.getD_some, hx0] at h1
    exact Option.some.inj h1
  have hcA0Eq : cA0 = (c0.cv, c0.nF) := by
    rw [hctors0, hMemCtEq] at hcA0
    exact (Option.some.inj hcA0).symm
  have hcvEq : ctd.x.cv = c0.cv := by rw [← hxEq, hxcv0, hcA0Eq]
  have hnFEq : ctd.x.nF = c0.nF := by rw [← hxEq, hxnF0, hcA0Eq]
  obtain ⟨cq, xq, sorts, hopP, hopF, hSorts⟩ := hSubC0 c0 hMemCtEq
  have hwfC := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind)
  have hnfC : c0.cv.type.hasFvar = false := hcvEq ▸ hwfC.1
  have hlbC : c0.cv.type.looseBVarsBounded 0 = true := hcvEq ▸ hwfC.2.2.2.1
  obtain ⟨cvTyA, hcvTyDen⟩ := u.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) φ
  rw [hcvEq] at hcvTyDen
  have hcvTyWd : ∀ ρ : Nat → V, WellDenotedV V ρ cvTyA :=
    u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) φ cvTyA (hcvEq ▸ hcvTyDen)
  have hopAll : openPisAtFvars (spec.nP + c0.nF) c0.cv.type 0 = some (cq.1 ++ xq.1, xq.2) :=
    openPisAtFvars_join hopP (by simpa only [Nat.zero_add] using hopF)
  obtain ⟨abC, resC, habCLen, rfl, _, habCDoms⟩ := openPisAtFvars_denoteMeta hopAll hcvTyDen
  have hcqLen : cq.1.length = spec.nP := openPisAtFvars_length hopP
  have hxqLen : xq.1.length = c0.nF := openPisAtFvars_length hopF
  have hwsAll := openPisAtFvars_WScoped hopAll (Expr.WScoped.of_not_hasFvar hnfC)
  have hlbAll := openPisAtFvars_looseBVarsBounded hopAll hlbC
  have hflm0 : FvarLeavesMatch ([] : List (Expr md)) c0.cv.type := by
    intro l hl; rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfC] at hl; exact nomatch hl
  have hflmAll := fvarLeavesMatch_openPisAtFvars hopAll hflm0
  -- Relate `cq.2` to `ctd.x.tyD` via `ExprEqPW`
  have hTyDEq : ExprEqPW cq.2 ctd.x.tyD := by
    have h1 := ctd.hRecChecked.2.1
    obtain ⟨mem0', hmem0', _, _, _, _, hFindM0, _⟩ := h.members_stored 0 (by omega)
    rw [hmem0] at hmem0'; cases hmem0'
    obtain ⟨_, hCtorR0⟩ := rb.hCtorReads₀
    obtain ⟨_, _, _, hfR, _, hLpsAll, _, _⟩ := hCtorR0 0 (by rw [rb.hK]; omega) 0 (by
      have := pr.hCtorsLen 0 hc0
      obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot (by omega)
      rw [hDeq, hmcEq] at this; omega)
    have hctName0 : c0.cv.name = rb.D₀.ctorName 0 0 := by
      obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot (by omega)
      rw [← hcvEq, ctd.hCtorName, hDeq, hmcEq]
    rw [← hctName0, ← hcvEq, ctd.hCtorFind] at hfR; cases hfR
    obtain ⟨cvm, _, hfM, hlpsEq⟩ := hLpsAll 0 (by rw [rb.hK]; omega)
    have hmemName0 : rb.D₀.member 0 = mem0.cv.name := by
      obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot (by omega)
      have := cd.hInd; rw [hDeq, hmcEq] at this; rw [this]
      obtain ⟨mem0'', _, ci0'', hmem0'', _, hci0'', _, hind0'', _⟩ := h.member_classes 0 (by omega)
      rw [cd.hci] at hci0''; cases hci0''; rw [hmem0] at hmem0''; cases hmem0''; exact hind0''
    rw [hmemName0, hFindM0] at hfM; cases hfM
    have hLpsMem : mem0.cv.levelParams = spec.lps := h.member_lps mem0 (List.mem_of_getElem? hmem0)
    have hlpsC0 : c0.cv.levelParams = spec.lps := by rw [← hcvEq, ← hlpsEq, hLpsMem]
    have hmemSome : cd.ci.member = some 0 := by
      obtain ⟨_, _, ci0'', _, _, hci0'', hm0'', _⟩ := h.member_classes 0 (by omega)
      rw [cd.hci] at hci0''; cases hci0''; exact hm0''
    have huC0 : uInstPisWith w.g.params c0.cv.type = some ctd.x.tyD := by
      have h1' : uInstPisWith cd.ci.ds (Ix.Kernel.targetCtorAt cd.ci ctd.x.cv) = some ctd.x.tyD := h1
      simp only [Ix.Kernel.targetCtorAt, hmemSome, hds0, hcvEq] at h1'
      exact h1'
    exact exprEqPW_openPisAtFvars_uInstPisWith (ExprEqPW.refl c0.cv.type) h.g_params_len
      (fun i a ha => by
        have hilt : i < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp ha).1
        have hpA : rb.paramAs[i]? = some (rb.paramAs[i]'(rb.hParamAsLen.symm ▸ hilt)) :=
          List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hilt)
        obtain ⟨dom, rfl⟩ := (rb.hParamsFvs i a (rb.paramAs[i]'(rb.hParamAsLen.symm ▸ hilt)) ha hpA).1
        exact ⟨dom, by simp⟩)
      hopP huC0
  -- Compare `xq` with `(ctd.dfvs, ctd.dres)` via `openPisAtFvars_exprEqPW`
  obtain ⟨xs1', leaf1', hop1', _, hOpMatch1, hOpMatch2⟩ :=
    openPisAtFvars_exprEqPW c0.nF hTyDEq (hnFEq ▸ ctd.hopD)
  have hxqPair : xq = (xs1', leaf1') := Option.some.inj (hopF.symm.trans hop1')
  have hOpMatch : (∀ (q : Nat) (fv₁ fv₂ : Expr md),
      xq.1[q]? = some fv₁ → ctd.dfvs[q]? = some fv₂ → ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD) ∧
      ExprEqPW xq.2 ctd.dres := by
    rw [hxqPair]; exact ⟨hOpMatch1, hOpMatch2⟩
  -- Show `(abC.drop spec.nP)[q].2.2 = ctd.fBs[q].2.2`
  have hDropEq : ∀ (q : Nat) (p1 p2 : Nat × Nat × AnnotTerm),
      (abC.drop spec.nP)[q]? = some p1 → ctd.fBs[q]? = some p2 → p1.2.2 = p2.2.2 := by
    intro q p1 p2 hp1 hp2
    have hqLt : q < c0.nF := by
      rw [← hnFEq, ← ctd.hfBsLen]; exact (List.getElem?_eq_some_iff.mp hp2).1
    rw [List.getElem?_drop] at hp1
    have hqD : q < ctd.dfvs.length := by rw [openPisAtFvars_length ctd.hopD, hnFEq]; exact hqLt
    have hqX : q < xq.1.length := by omega
    have hfvX : xq.1[q]? = some (xq.1[q]'hqX) := List.getElem?_eq_getElem hqX
    have hfvD : ctd.dfvs[q]? = some (ctd.dfvs[q]'hqD) := List.getElem?_eq_getElem hqD
    have hfvAll : (cq.1 ++ xq.1)[spec.nP + q]? = some (xq.1[q]'hqX) := by
      rw [List.getElem?_append_right (by omega), show spec.nP + q - cq.1.length = q by omega]
      exact hfvX
    have hden1 : denoteMeta m.acval env φ (spec.nP + q) (xq.1[q]'hqX).fvarTypeD = some p1.2.2 := by
      simpa only [Nat.zero_add] using (habCDoms (spec.nP + q) (xq.1[q]'hqX) p1 hfvAll hp1).2
    have hden2 : denoteMeta m.acval env φ (spec.nP + q) (ctd.dfvs[q]'hqD).fvarTypeD = some p2.2.2 :=
      (ctd.hfDoms q (ctd.dfvs[q]'hqD) p2 hfvD hp2).2.2.2.2
    have hpw := hOpMatch.1 q (xq.1[q]'hqX) (ctd.dfvs[q]'hqD) hfvX hfvD
    have hden1' : denoteMeta m.acval env φ (spec.nP + q) (xq.1[q]'hqX).fvarTypeD = some p2.2.2 :=
      (denoteMeta_of_exprEqPW hpw).trans hden2
    exact Option.some.inj (hden1.symm.trans hden1')
  refine ⟨abC, resC, hcvEq ▸ hcvTyDen, hnFEq ▸ habCLen, hDropEq, ?_⟩
  intro ρ pVals₁ pVals₂ fs₁ fs₂ hp1 hp2 hfs1 hfs2 hResEq
  have hfs1Len : fs₁.length = c0.nF := by rw [hfs1.length_eq, List.length_map, ctd.hfBsLen, hnFEq]
  have hfs2Len : fs₂.length = c0.nF := by rw [hfs2.length_eq, List.length_map, ctd.hfBsLen, hnFEq]
  apply List.ext_getElem (hfs1Len.trans hfs2Len.symm)
  intro i h1 h2
  have hi : i < c0.nF := hfs1Len ▸ h1
  obtain ⟨fv, ty, u_i, hfvGet, _, hinfI, hsortI, _, hSubI⟩ := hSorts.2 i hi
  rcases hSubI rfl with hZeroU | hContains
  · -- Case 1: `Level.isZero u_i = true` → field `i` lives in `univZero`, so `fs₁[i] = pt = fs₂[i]`
    have huZ : u_i.eval φ = 0 := by
      unfold Level.isZero at hZeroU
      rw [← Level.eval_simplify, of_decide_eq_true hZeroU]; rfl
    have hfvAll : (cq.1 ++ xq.1)[spec.nP + i]? = some fv := by
      rw [List.getElem?_append_right (by omega), show spec.nP + i - cq.1.length = i by omega]
      exact hfvGet
    have hiFbs : i < ctd.fBs.length := by rw [ctd.hfBsLen, hnFEq]; exact hi
    have hiAb : spec.nP + i < abC.length := by omega
    have hFbsI : ctd.fBs[i]? = some (ctd.fBs[i]'hiFbs) := List.getElem?_eq_getElem hiFbs
    have habI : abC[spec.nP + i]? = some (abC[spec.nP + i]'hiAb) := List.getElem?_eq_getElem hiAb
    have hdomEqI : (abC[spec.nP + i]'hiAb).2.2 = (ctd.fBs[i]'hiFbs).2.2 :=
      hDropEq i (abC[spec.nP + i]'hiAb) (ctd.fBs[i]'hiFbs) (by rw [List.getElem?_drop]; exact habI) hFbsI
    have hdenFv : denoteMeta m.acval env φ (spec.nP + i) fv.fvarTypeD = some (ctd.fBs[i]'hiFbs).2.2 := by
      rw [← hdomEqI]; simpa only [Nat.zero_add] using (habCDoms (spec.nP + i) fv (abC[spec.nP + i]'hiAb) hfvAll habI).2
    have hwsFv : Expr.WScoped (spec.nP + i) fv.fvarTypeD := by
      simpa only [Nat.zero_add] using hwsAll.1 (spec.nP + i) fv hfvAll
    have hlbFv : fv.fvarTypeD.looseBVarsBounded 0 = true := hlbAll.1 fv (List.mem_of_getElem? hfvAll)
    have hflmFv : FvarLeavesMatch ((cq.1 ++ xq.1).take (spec.nP + i)) fv.fvarTypeD := by
      simpa only [List.nil_append] using hflmAll.1 (spec.nP + i) fv hfvAll
    have hLbFv : Expr.LeavesBounded fv.fvarTypeD :=
      fvarLeavesMatch_leavesBounded (fun q fv' hq' => by
        rw [List.getElem?_take] at hq'
        split at hq'
        · exact hlbAll.1 fv' (List.mem_of_getElem? hq')
        · exact nomatch hq') hflmFv
    have hTakeLen : ((abC.take (spec.nP + i)).map (·.2.2)).length =
        ((cq.1 ++ xq.1).take (spec.nP + i)).length := by
      simp [habCLen, hcqLen, hxqLen]
    have hCtxPre : CtxOkPrefix m φ (((cq.1 ++ xq.1).take (spec.nP + i)).length)
        ((abC.take (spec.nP + i)).map (·.2.2)).reverse fv.fvarTypeD :=
      fvarLeavesMatch_ctxOkPrefix hTakeLen (fun q fv' A hq' hA' => by
        rw [List.getElem?_take] at hq'
        split at hq'
        · next hqLt =>
          rw [List.getElem?_map, List.getElem?_take] at hA'
          simp only [hqLt, ↓reduceIte] at hA'
          cases habQ : abC[q]? with
          | none => rw [habQ] at hA'; exact nomatch hA'
          | some pQ =>
            rw [habQ, Option.map_some, Option.some.injEq] at hA'
            subst hA'
            refine ⟨by simpa only [Nat.zero_add] using hwsAll.1 q fv' hq',
              by simpa only [Nat.zero_add] using (habCDoms q fv' pQ hq' habQ).2, fun σ hsat => ?_⟩
            have hqAb : q < abC.length := by omega
            have hsat' : Sat V ((abC.take q).map (·.2.2)).reverse σ := by
              simpa [List.map_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hqLt)] using hsat
            have hwdAll := wellDenotedV_mkPisAV_elim (hcvTyWd (shiftE q 0 σ))
            obtain ⟨xsQ, hxsQFit, hσEq⟩ : ∃ xsQ : List V,
                SpineFit (shiftE q 0 σ) ((abC.take q).map (·.2.2)) xsQ ∧
                consList xsQ (shiftE q 0 σ) = σ := by
              have hlenMapQ : ((abC.take q).map (·.2.2)).length =
                  ((List.range q).map (fun r => σ (q - 1 - r))).length := by
                simp [habCLen]; omega
              have hEqσ : consList ((List.range q).map (fun r => σ (q - 1 - r))) (shiftE q 0 σ) = σ := by
                funext k
                by_cases hk : k < q
                · have hlenR : ((List.range q).map (fun r => σ (q - 1 - r))).length = q := by simp
                  rw [show k = ((List.range q).map (fun r => σ (q - 1 - r))).length - 1 - (q - 1 - k) by omega,
                    consList_getElem _ _ (q - 1 - k) (by omega), List.getElem_map, List.getElem_range]
                  congr 1; omega
                · rw [consList_get_ge _ _ k (by rw [List.length_map, List.length_range]; omega),
                    List.length_map, List.length_range]
                  simp only [shiftE, Nat.not_lt_zero, ↓reduceIte, Nat.sub_add_cancel (Nat.le_of_not_lt hk)]
              exact ⟨(List.range q).map (fun r => σ (q - 1 - r)),
                spineFit_of_sat_reverse hlenMapQ.symm (hEqσ.symm ▸ hsat'), hEqσ⟩
            rw [← hσEq]
            exact hwdAll.1 q pQ habQ xsQ (by simpa [List.map_take] using hxsQFit)
        · exact nomatch hq') hflmFv
    have hCtxLen : ((cq.1 ++ xq.1).take (spec.nP + i)).length = spec.nP + i := by
      simp [hcqLen, hxqLen]; omega
    have hCtx : CtxOk m φ (spec.nP + i) ((abC.take (spec.nP + i)).map (·.2.2)).reverse fv.fvarTypeD := by
      have h0 := hCtxPre.toCtxOk
      rw [hCtxLen] at h0
      exact h0
    have hSort := sortClaim_rulesJ_of u.mp φ hinfI hsortI hwsFv hlbFv hLbFv hCtx hdenFv
    have hDropMap : ((abC.drop spec.nP).map (·.2.2)) = ctd.fBs.map (·.2.2) := by
      apply List.ext_getElem (by simp [habCLen, ctd.hfBsLen, hnFEq])
      intro q hq1 hq2
      rw [List.getElem_map, List.getElem_map]
      exact hDropEq q _ _ (List.getElem?_eq_getElem (by simpa using hq1))
        (List.getElem?_eq_getElem (by simpa using hq2))
    have hPtOf : ∀ {pVals fs : List V} (hfl : fs.length = c0.nF),
        SpineFit ρ ((abC.take spec.nP).map (·.2.2)) pVals →
        SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs →
        fs[i]'(hfl ▸ hi) = pt := by
      intro pVals fs hfl hpF hfsF
      have hTakeFs : SpineFit (consList pVals ρ) (((abC.drop spec.nP).take i).map (·.2.2)) (fs.take i) := by
        have h0 := spineFit_take (i := i) hfsF (by rw [List.length_map, ctd.hfBsLen, hnFEq]; exact Nat.le_of_lt hi)
        rw [← hDropMap, ← List.map_take] at h0; exact h0
      have hComb : SpineFit ρ ((abC.take (spec.nP + i)).map (·.2.2)) (pVals ++ fs.take i) := by
        have hsplit : abC.take (spec.nP + i) = abC.take spec.nP ++ (abC.drop spec.nP).take i := by
          rw [List.take_add]
        rw [hsplit, List.map_append]
        exact (spineFit_append_iff (by
          rw [hpF.length_eq])).mpr ⟨hpF, hTakeFs⟩
      have hSat : Sat V ((abC.take (spec.nP + i)).map (·.2.2)).reverse
          (consList (fs.take i) (consList pVals ρ)) := by
        rw [← consList_append]
        exact sat_reverse_of_spineFit hComb
      have hTyZ : interp V (consList (fs.take i) (consList pVals ρ)) (ctd.fBs[i]'hiFbs).2.2 ∈ˢ (univZero : V) := by
        have h0 := (hSort _ hSat).2
        rwa [huZ, univ_zero] at h0
      have hMem : fs[i]'(hfl ▸ hi) ∈ˢ interp V (consList (fs.take i) (consList pVals ρ)) (ctd.fBs[i]'hiFbs).2.2 := by
        have h0 := spineFit_getElem hfsF i (hfl ▸ hi) (by rw [List.length_map]; exact hiFbs)
        simpa [List.getElem_map] using h0
      exact eq_pt_of_mem_univZero hTyZ hMem
    exact (hPtOf hfs1Len hp1 hfs1).trans (hPtOf hfs2Len hp2 hfs2).symm
  · -- Case 2: `fv ∈ xq.2.getAppArgs.drop spec.nP` → field `i` appears verbatim as a result index!
    have hMemDrop : fv ∈ xq.2.getAppArgs.drop spec.nP := by simpa using hContains
    obtain ⟨q, hqLt, hqEq⟩ := List.mem_iff_getElem.mp hMemDrop
    have hfvIdx : ∃ dom, fv = .fvar (spec.nP + i) dom := openPisAtFvars_getElem? hopF hfvGet
    obtain ⟨dom, rfl⟩ := hfvIdx
    have hAppEq := ExprEqPW.getAppFn_getAppArgs hOpMatch.2
    have hqFull : spec.nP + q < xq.2.getAppArgs.length := by
      rw [List.length_drop] at hqLt; omega
    have hqDres : spec.nP + q < ctd.dres.getAppArgs.length := hAppEq.2.1 ▸ hqFull
    have hArgPw : ExprEqPW (.fvar (spec.nP + i) dom : Expr md) ctd.dres.getAppArgs[spec.nP + q] := by
      have h1 : xq.2.getAppArgs[spec.nP + q]? = some (.fvar (spec.nP + i) dom) := by
        rw [← List.getElem?_drop, List.getElem?_eq_getElem hqLt, hqEq]
      exact hAppEq.2.2 (spec.nP + q) _ _ h1 (List.getElem?_eq_getElem hqDres)
    have hArgFv : ∃ dom', ctd.dres.getAppArgs[spec.nP + q] = .fvar (spec.nP + i) dom' := by
      cases harg : ctd.dres.getAppArgs[spec.nP + q] with
      | fvar k d =>
        rw [harg] at hArgPw
        have hk : spec.nP + i = k := hArgPw
        exact ⟨d, by rw [hk]⟩
      | _ => rw [harg] at hArgPw; exact False.elim hArgPw
    obtain ⟨dom', hArgFv⟩ := hArgFv
    have hqResLt : q < ctd.resIdxAs.length := by
      have hlen := denoteMetaSpine_length_eq ctd.hResArgsSp
      rw [List.length_append, ctd.hResParLen, hnPc0] at hlen; omega
    have hDenQ : denoteMeta m.acval env φ (spec.nP + ctd.x.nF)
        ctd.dres.getAppArgs[spec.nP + q] = some ctd.resIdxAs[q] := by
      obtain ⟨y', hy', hden'⟩ := denoteMetaSpine_getElem? ctd.hResArgsSp (spec.nP + q) _
        (List.getElem?_eq_getElem hqDres)
      have hy'' : (ctd.resParAs ++ ctd.resIdxAs)[spec.nP + q]? = some ctd.resIdxAs[q] := by
        rw [List.getElem?_append_right (by rw [ctd.hResParLen, hnPc0]; exact Nat.le_add_right _ _),
          ctd.hResParLen, hnPc0, Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hqResLt
      have hyEq : y' = ctd.resIdxAs[q] := Option.some.inj (hy'.symm.trans hy'')
      exact hyEq ▸ hden'
    rw [hArgFv, denoteMeta_fvar] at hDenQ
    simp only [Option.some.injEq] at hDenQ
    have hResQ : ctd.resIdxAs[q] = .bvar (c0.nF - 1 - i) := by
      rw [← hDenQ]; congr 1; omega
    have hValOf : ∀ {pVals fs : List V} (hfl : fs.length = c0.nF),
        (ctd.resIdxAs.map (interp V (consList fs (consList pVals ρ))))[q]'(by simpa using hqResLt) =
          fs[i]'(hfl ▸ hi) := by
      intro pVals fs hfl
      rw [List.getElem_map, hResQ, interp_bvar,
        show c0.nF - 1 - i = fs.length - 1 - i by omega,
        consList_getElem fs (consList pVals ρ) i (hfl ▸ hi)]
    have hAtQ := congrArg (fun l => l[q]?) hResEq
    rw [List.getElem?_eq_getElem (by simpa using hqResLt),
      List.getElem?_eq_getElem (by simpa using hqResLt), Option.some.injEq] at hAtQ
    rw [hValOf hfs1Len, hValOf hfs2Len] at hAtQ
    exact hAtQ

/-- Every recursive field entry `(i, t, tl)` produced by scanning `ctd.x.kinds` has valid indices. -/
theorem ctorRecFieldsOk {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {c j : Nat} {cd : ClassDatum u h φ rb c} (ctd : CtorDatum u h φ rb cd j)
    {i t tl : Nat} (hi : i < ctd.x.nF)
    (hkindD : ctd.x.kinds.getD i .ordinary = ClassField.recursive t tl) :
    ctd.x.kinds[i]? = some (ClassField.recursive t tl) ∧ t < w.g.cls.length := by
  have hkLen : ctd.x.kinds.length = ctd.x.nF := ctd.hRecChecked.1
  have hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hkLen ▸ hi), Option.getD_some] at hkindD
    rw [List.getElem?_eq_getElem (hkLen ▸ hi), hkindD]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFields⟩ := ctd.hRecChecked.2.2.2
  have hFi := hFields i hi
  rw [hkindD] at hFi
  exact ⟨hkind, hFi.1⟩

/-- A single `RecField` entry for recursive field `(i, t, tl)` of constructor `(c, j)`. -/
noncomputable def mkBlockRecField {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (ρ : Nat → V) (pVals : List V)
    (c : Fin w.g.cls.length) (j : Nat) (hj : j < (w.g.ctors.getD c.1 []).length)
    (fs : List V) (hfl : fs.length = (pr.ctdOf c.1 c.2 j hj).x.nF)
    (i t tl : Nat) (hi : i < (pr.ctdOf c.1 c.2 j hj).x.nF) (ht : t < w.g.cls.length)
    (hkind : (pr.ctdOf c.1 c.2 j hj).x.kinds[i]? = some (ClassField.recursive t tl)) :
    RecField V w.g.cls.length fs :=
  let rfs := pr.rfsOf c.1 c.2 j hj i t tl hi ht hkind
  { slot := ⟨i, hfl ▸ hi⟩
    cls := ⟨t, ht⟩
    arity := (rfs.xBs0.map (·.2.2)).length
    args := teleOfFields (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2))
    indices := fun xs =>
      rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ)))) }

/-- The list of `RecField` entries for constructor `(c, j)` on field spine `fs`, aligned 1-to-1
with `pr.hMinSlot`'s `recs` list. -/
noncomputable def blockRecFields {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (ρ : Nat → V) (pVals : List V)
    (c : Fin w.g.cls.length) (j : Nat) (fs : List V) : List (RecField V w.g.cls.length fs) :=
  if hj : j < (w.g.ctors.getD c.1 []).length then
    let ctd := pr.ctdOf c.1 c.2 j hj
    if hfl : fs.length = ctd.x.nF then
      (List.range ctd.x.nF).filterMap fun i =>
        if hi : i < ctd.x.nF then
          match hkind : ctd.x.kinds[i]? with
          | some (ClassField.recursive t tl) =>
            if ht : t < w.g.cls.length then
              some (mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind)
            else none
          | _ => none
        else none
    else []
  else []

private theorem blockRecFields_mem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V}
    {c : Fin w.g.cls.length} {j : Nat} (hj : j < (w.g.ctors.getD c.1 []).length)
    {fs : List V} (hfl : fs.length = (pr.ctdOf c.1 c.2 j hj).x.nF)
    {r : RecField V w.g.cls.length fs}
    (hr : r ∈ blockRecFields u h φ rb pr ρ pVals c j fs) :
    ∃ (i t tl : Nat) (hi : i < (pr.ctdOf c.1 c.2 j hj).x.nF) (ht : t < w.g.cls.length)
      (hkind : (pr.ctdOf c.1 c.2 j hj).x.kinds[i]? = some (ClassField.recursive t tl)),
      r = mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind := by
  unfold blockRecFields at hr
  simp only [hj, hfl, ↓reduceDIte] at hr
  obtain ⟨i, hiMem, hiSome⟩ := List.mem_filterMap.mp hr
  have hi : i < (pr.ctdOf c.1 c.2 j hj).x.nF := List.mem_range.mp hiMem
  simp only [hi, ↓reduceDIte] at hiSome
  split at hiSome
  · rename_i t tl hkind
    by_cases ht : t < w.g.cls.length
    · simp only [ht, ↓reduceDIte, Option.some.injEq] at hiSome
      exact ⟨i, t, tl, hi, ht, hkind, hiSome.symm⟩
    · simp only [ht, ↓reduceDIte] at hiSome; exact nomatch hiSome
  · exact nomatch hiSome

private theorem mkBlockRecField_mem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V}
    {c : Fin w.g.cls.length} {j : Nat} (hj : j < (w.g.ctors.getD c.1 []).length)
    {fs : List V} (hfl : fs.length = (pr.ctdOf c.1 c.2 j hj).x.nF)
    {i t tl : Nat} (hi : i < (pr.ctdOf c.1 c.2 j hj).x.nF) (ht : t < w.g.cls.length)
    (hkind : (pr.ctdOf c.1 c.2 j hj).x.kinds[i]? = some (ClassField.recursive t tl)) :
    mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind ∈
      blockRecFields u h φ rb pr ρ pVals c j fs := by
  unfold blockRecFields
  simp only [hj, hfl, ↓reduceDIte]
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [hi, ↓reduceDIte]
  split
  · rename_i t' tl' hk'
    rw [hkind] at hk'
    obtain ⟨rfl, rfl⟩ := ClassField.recursive.inj (Option.some.inj hk')
    simp only [ht, ↓reduceDIte]
  · rename_i hne
    exact absurd hkind (hne _ _)

private theorem blockRecFields_map_eq {α : Type _} {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V}
    {c : Fin w.g.cls.length} {j : Nat} (hj : j < (w.g.ctors.getD c.1 []).length)
    {fs : List V} (hfl : fs.length = (pr.ctdOf c.1 c.2 j hj).x.nF)
    (F : RecField V w.g.cls.length fs → α)
    (G : (i t tl : Nat) → i < (pr.ctdOf c.1 c.2 j hj).x.nF → t < w.g.cls.length →
      (pr.ctdOf c.1 c.2 j hj).x.kinds[i]? = some (ClassField.recursive t tl) → α)
    (dflt : α)
    (hFG : ∀ i t tl hi ht hkind,
      F (mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind) = G i t tl hi ht hkind) :
    (blockRecFields u h φ rb pr ρ pVals c j fs).map F =
      let ctd := pr.ctdOf c.1 c.2 j hj
      ((List.range ctd.x.nF).filterMap fun i =>
        match ctd.x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none).map fun (i, t, tl) =>
        if hRec : i < ctd.x.nF ∧ t < w.g.cls.length ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
          G i t tl hRec.1 hRec.2.1 hRec.2.2
        else dflt := by
  let ctd := pr.ctdOf c.1 c.2 j hj
  unfold blockRecFields
  simp only [hj, hfl, ↓reduceDIte]
  have go : ∀ (l : List Nat),
      ((l.filterMap fun i =>
        if hi : i < ctd.x.nF then
          match hkind : ctd.x.kinds[i]? with
          | some (ClassField.recursive t tl) =>
            if ht : t < w.g.cls.length then
              some (mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind)
            else none
          | _ => none
        else none).map F) =
      ((l.filterMap fun i =>
        match ctd.x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none).map fun (i, t, tl) =>
        if hRec : i < ctd.x.nF ∧ t < w.g.cls.length ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
          G i t tl hRec.1 hRec.2.1 hRec.2.2
        else dflt) := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.filterMap_cons]
      by_cases hi : i < ctd.x.nF
      · have hkLen : ctd.x.kinds.length = ctd.x.nF := ctd.hRecChecked.1
        have hgetD : ctd.x.kinds.getD i .ordinary = ctd.x.kinds[i]'(hkLen ▸ hi) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hkLen ▸ hi), Option.getD_some]
        have hgetOpt : ctd.x.kinds[i]? = some (ctd.x.kinds[i]'(hkLen ▸ hi)) :=
          List.getElem?_eq_getElem (hkLen ▸ hi)
        cases hki : ctd.x.kinds[i]'(hkLen ▸ hi) with
        | ordinary =>
          have hkind : ctd.x.kinds[i]? = some .ordinary := by rw [hgetOpt, hki]
          have hgetD' : ctd.x.kinds.getD i .ordinary = .ordinary := by rw [hgetD, hki]
          have hLhsNone : (if hi : i < ctd.x.nF then
              match hkind : ctd.x.kinds[i]? with
              | some (ClassField.recursive t tl) =>
                if ht : t < w.g.cls.length then
                  some (mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind)
                else none
              | _ => none
            else none) = none := by
            rw [dif_pos hi]
            split
            · rename_i t' tl' hk'; rw [hkind] at hk'; exact nomatch hk'
            · rfl
          rw [hLhsNone, hgetD']
          exact ih
        | recursive t tl =>
          have hkind : ctd.x.kinds[i]? = some (.recursive t tl) := by rw [hgetOpt, hki]
          have hgetD' : ctd.x.kinds.getD i .ordinary = .recursive t tl := by rw [hgetD, hki]
          have ht : t < w.g.cls.length := (ctorRecFieldsOk ctd hi hgetD').2
          have hRec : i < ctd.x.nF ∧ t < w.g.cls.length ∧ ctd.x.kinds[i]? = some (.recursive t tl) :=
            ⟨hi, ht, hkind⟩
          have hLhsSome : (if hi : i < ctd.x.nF then
              match hkind : ctd.x.kinds[i]? with
              | some (ClassField.recursive t tl) =>
                if ht : t < w.g.cls.length then
                  some (mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind)
                else none
              | _ => none
            else none) = some (mkBlockRecField u h φ rb pr ρ pVals c j hj fs hfl i t tl hi ht hkind) := by
            rw [dif_pos hi]
            split
            · rename_i t' tl' hk'
              rw [hkind] at hk'
              obtain ⟨rfl, rfl⟩ := ClassField.recursive.inj (Option.some.inj hk')
              rw [dif_pos ht]
            · rename_i hne; exact absurd hkind (hne _ _)
          rw [hLhsSome, hgetD']
          simp only [List.map_cons, ih]
          rw [dif_pos hRec, hFG i t tl hi ht hkind]
      · simp only [hi, ↓reduceDIte]
        cases hgetD : ctd.x.kinds.getD i .ordinary with
        | ordinary => exact ih
        | recursive t tl =>
          have hlt : i < ctd.x.kinds.length := Classical.byContradiction fun hge => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetD
            exact nomatch hgetD
          exact absurd (ctd.hRecChecked.1 ▸ hlt) hi
  exact go (List.range ctd.x.nF)

/-- The block's `Recursor.Algebra` at a fixed valuation `φ`, ambient `ρ`, and prefix spine `preVals`. -/
noncomputable def blockAlgebra {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (ρ : Nat → V) (preVals : List V) :
    Algebra V w.g.cls.length (w.g.elim.eval φ) where
  count c := ((pr.cdOf c.1 c.2).idxBs.map (·.2.2)).length
  indices c := teleOfFields (consList (preVals.take spec.nP) ρ)
    ((pr.cdOf c.1 c.2).idxBs.map (·.2.2))
  major c is :=
    let cd := pr.cdOf c.1 c.2
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let psC := cd.dsAs.map (interp V (consList (preVals.take spec.nP) ρ))
    app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is)
  motive c := (preVals.drop spec.nP).getD (pr.cdOf c.1 c.2).mSlot pt
  minor c j :=
    if hj : j < (w.g.ctors.getD c.1 []).length then
      (preVals.drop spec.nP).getD (pr.minSlotOf c.1 c.2 j hj) pt
    else pt
  fields c j fs := blockRecFields u h φ rb pr ρ (preVals.take spec.nP) c j fs
  ctor a j fs :=
    ∃ hj : j < (w.g.ctors.getD a.cls.1 []).length,
      let cd := pr.cdOf a.cls.1 a.cls.2
      let ctd := pr.ctdOf a.cls.1 a.cls.2 j hj
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      SpineFit (consList (preVals.take spec.nP) ρ) (ctd.fBs.map (·.2.2)) fs ∧
      a.indices = ctd.resIdxAs.map (interp V (consList fs (consList (preVals.take spec.nP) ρ))) ∧
      a.major = cd.D.inj ψ cd.mc j fs


/-- **Every valid call's motive inhabits `univ (w.g.elim.eval φ)`** for `blockAlgebra`. -/
theorem blockAlgebra_result_mem_univ {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (ρ : Nat → V) (preVals : List V)
    (hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals)
    (a : Call V w.g.cls.length) (ha : (blockAlgebra u h φ rb pr ρ preVals).Valid a) :
    (blockAlgebra u h φ rb pr ρ preVals).result a ∈ˢ (univ (w.g.elim.eval φ) : V) := by
  let A := blockAlgebra u h φ rb pr ρ preVals
  let pVals := preVals.take spec.nP
  let slotVs := preVals.drop spec.nP
  have hpFit : SpineFit ρ rb.paramAs pVals := spineFit_paramAs_of_pre pr hpreFit
  have hpreLen : preVals.length = spec.nP + w.g.slots.length := by
    rw [hpreFit.length_eq, List.length_map, pr.hPreLenEq]
  cases ha with
  | intro hfit hmaj =>
    rename_i c is y
    let cd := pr.cdOf c.1 c.2
    obtain ⟨motA, hmotGet, hmotSem⟩ := pr.hMotSlot c.1 c.2
    have hidxLt : spec.nP + cd.mSlot < pr.preBs.length := by
      rw [pr.hPreLenEq]; have := cd.hMSlotLt; omega
    have hidxLtPre : spec.nP + cd.mSlot < preVals.length := by
      rw [hpreLen]; have := cd.hMSlotLt; omega
    have hmotMem : preVals[spec.nP + cd.mSlot]'hidxLtPre ∈ˢ
        interp V (consList (preVals.take (spec.nP + cd.mSlot)) ρ) motA := by
      have h0 := spineFit_getElem hpreFit (spec.nP + cd.mSlot) hidxLtPre
        (by rw [List.length_map]; exact hidxLt)
      have hget : pr.preBs[spec.nP + cd.mSlot] =
          (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), motA) :=
        Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans hmotGet)
      simpa only [List.getElem_map, hget] using h0
    have hTakeEq : preVals.take (spec.nP + cd.mSlot) = pVals ++ slotVs.take cd.mSlot := by
      simp only [pVals, slotVs, List.take_add]
    have hSlotTakeLen : (slotVs.take cd.mSlot).length = cd.mSlot := by
      simp only [slotVs, List.length_take, List.length_drop, hpreLen]
      have := cd.hMSlotLt; omega
    have hmotEq := (hmotSem ρ pVals (slotVs.take cd.mSlot) hpFit hSlotTakeLen).2
    rw [hTakeEq, consList_append, hmotEq] at hmotMem
    have hmotSlotVal : A.motive c = preVals[spec.nP + cd.mSlot]'hidxLtPre := by
      dsimp only [A, blockAlgebra]
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem hidxLtPre, Option.getD_some]
    rw [Algebra.result, appList_append, hmotSlotVal]
    have hStep1 := appList_mem_piTeleR hmotMem hfit (fun h0 => nomatch h0)
    rw [appList_cons, appList_nil]
    exact app_mem_piR_pos (by decide : (1 : Nat) ≠ 0) hStep1 hmaj

/-- **`blockAlgebra` satisfies all five laws of `Algebra.Sound`**. -/
private theorem blockAlgebra_sound_of {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb) (hInd : BlockRecInd u h φ rb pr)
    (ρ : Nat → V) (preVals : List V)
    (hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals) :
    (blockAlgebra u h φ rb pr ρ preVals).Sound := by
  let A := blockAlgebra u h φ rb pr ρ preVals
  let Kr := w.g.cls.length
  let ℓ := w.g.elim.eval φ
  let pVals := preVals.take spec.nP
  let slotVs := preVals.drop spec.nP
  let σB := consList pVals ρ
  have hpFit : SpineFit ρ rb.paramAs pVals := spineFit_paramAs_of_pre pr hpreFit
  have hpreLen : preVals.length = spec.nP + w.g.slots.length := by
    rw [hpreFit.length_eq, List.length_map, pr.hPreLenEq]
  have htargetZero : ℓ = 0 → ∀ a, A.Valid a → A.result a ∈ˢ (univZero : V) := fun h0 a ha => by
    have hmem := blockAlgebra_result_mem_univ u h φ rb pr ρ preVals hpreFit a ha
    change A.result a ∈ˢ (univ ℓ : V) at hmem
    rwa [h0, univ_zero] at hmem
  refine ⟨htargetZero, ?_, ?_, ?_, ?_⟩
  · -- `child`
    intro a j fs ⟨hj, hFsFit, _, _⟩ r hr xs hx
    let ctd := pr.ctdOf a.cls.1 a.cls.2 j hj
    have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    obtain ⟨i, t, tl, hi, ht, hkind, rfl⟩ := blockRecFields_mem hj hfsLen hr
    let rfs := pr.rfsOf a.cls.1 a.cls.2 j hj i t tl hi ht hkind
    have hFsTakeFit : SpineFit σB ((ctd.fBs.take i).map (·.2.2)) (fs.take i) := by
      have h0 := spineFit_take (i := i) hFsFit
        (by rw [List.length_map, ctd.hfBsLen]; exact Nat.le_of_lt hi)
      rwa [← List.map_take] at h0
    have hXsFit : SpineFit (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2)) xs :=
      (fitsS_teleOfFields (V := V) (ρ := consList (fs.take i) σB)).mp hx
    have hRecFit := recFieldSem_idx_fit rfs hi hpFit hFsTakeFit hXsFit
    have hfiMem : fs[i]'(hfsLen ▸ hi) ∈ˢ
        interp V (consList (fs.take i) σB) (ctd.fBs.getD i default).2.2 := by
      have h0 := spineFit_getElem hFsFit i (hfsLen ▸ hi) (by rw [List.length_map, ctd.hfBsLen]; exact hi)
      rw [List.getElem_map] at h0
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; exact hi), Option.getD_some]
    refine Algebra.Valid.intro ?_ ?_
    · exact (fitsS_teleOfFields (V := V) (ρ := σB)).mpr hRecFit.1
    · exact hRecFit.2 _ hfiMem
  · -- `minor`
    intro a j fs ⟨hj, hFsFit, hIdxEq, hMajEq⟩ f hf
    let cd := pr.cdOf a.cls.1 a.cls.2
    let ctd := pr.ctdOf a.cls.1 a.cls.2 j hj
    let s := pr.minSlotOf a.cls.1 a.cls.2 j hj
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    obtain ⟨minA, hminGet, hminSem⟩ := pr.hMinSlot a.cls.1 a.cls.2 j hj
    have hsLt : s < w.g.slots.length := (pr.hMinSlotOf a.cls.1 a.cls.2 j hj).1
    have hidxLt : spec.nP + s < pr.preBs.length := by rw [pr.hPreLenEq]; omega
    have hTakeFit : SpineFit ρ ((pr.preBs.take (spec.nP + s)).map (·.2.2)) (preVals.take (spec.nP + s)) := by
      have h0 := spineFit_take (i := spec.nP + s) hpreFit (by rw [List.length_map]; exact Nat.le_of_lt hidxLt)
      rwa [← List.map_take] at h0
    have hminMem : preVals[spec.nP + s]'(by omega) ∈ˢ
        interp V (consList (preVals.take (spec.nP + s)) ρ) minA := by
      have h0 := spineFit_getElem hpreFit (spec.nP + s) (by omega)
        (by rw [List.length_map]; exact hidxLt)
      have hget : pr.preBs[spec.nP + s] =
          (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), minA) :=
        Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans hminGet)
      simpa only [List.getElem_map, hget] using h0
    have hminEq := (hminSem ρ (preVals.take (spec.nP + s)) hTakeFit).2
    rw [hminEq] at hminMem
    have hpTakeEq : (preVals.take (spec.nP + s)).take spec.nP = pVals := by
      simp only [pVals, List.take_take, Nat.min_eq_left (Nat.le_add_right spec.nP s)]
    have hSlotEqOf : ∀ m : Nat, m < s →
        ((preVals.take (spec.nP + s)).drop spec.nP).getD m pt = slotVs.getD m pt := by
      intro m hm
      have hms : spec.nP + m < spec.nP + s := by omega
      simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, hms, ↓reduceIte]
    have hMotC : ((preVals.take (spec.nP + s)).drop spec.nP).getD cd.mSlot pt = A.motive a.cls :=
      hSlotEqOf cd.mSlot (pr.hMinSlotOf a.cls.1 a.cls.2 j hj).2.2.1
    rw [hpTakeEq] at hminMem
    let recs := (List.range ctd.x.nF).filterMap fun i =>
      match ctd.x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    have hRecsAll : ∀ p ∈ recs,
        p.1 < ctd.x.nF ∧ p.2.1 < Kr ∧ ctd.x.kinds[p.1]? = some (ClassField.recursive p.2.1 p.2.2) := by
      intro ⟨i, t, tl⟩ hp
      obtain ⟨i', hi'Mem, hi'Some⟩ := List.mem_filterMap.mp hp
      have hi' : i' < ctd.x.nF := List.mem_range.mp hi'Mem
      cases hkd : ctd.x.kinds.getD i' .ordinary with
      | ordinary => rw [hkd] at hi'Some; exact nomatch hi'Some
      | recursive t' tl' =>
        simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hi'Some
        obtain ⟨rfl, rfl, rfl⟩ := hi'Some
        have hok := ctorRecFieldsOk ctd hi' hkd
        exact ⟨hi', hok.2, hok.1⟩
    have hHypMap : (A.fields a.cls j fs).map (·.hypothesis ℓ f) =
        recs.map fun (i, t, tl) =>
          if hRec : i < ctd.x.nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
            (mkBlockRecField u h φ rb pr ρ pVals a.cls j hj fs hfsLen i t tl hRec.1 hRec.2.1 hRec.2.2).hypothesis ℓ f
          else pt :=
      blockRecFields_map_eq hj hfsLen (·.hypothesis ℓ f)
        (fun i t tl hi ht hkind =>
          (mkBlockRecField u h φ rb pr ρ pVals a.cls j hj fs hfsLen i t tl hi ht hkind).hypothesis ℓ f)
        pt (fun _ _ _ _ _ _ => rfl)
    -- Evaluate `minor` on `fs` via `appList_mem_piTeleR`
    have hMinVal : A.minor a.cls j = preVals[spec.nP + s]'(by omega) := by
      dsimp only [A, blockAlgebra]
      simp only [hj, ↓reduceDIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hFsValid : ∀ (bs : List V), FitsS (teleOfFields σB (ctd.fBs.map (·.2.2))) bs →
        A.Valid ⟨a.cls, ctd.resIdxAs.map (interp V (consList bs σB)), cd.D.inj ψ cd.mc j bs⟩ := by
      intro bs hbs
      have hbsFit : SpineFit σB (ctd.fBs.map (·.2.2)) bs := (fitsS_teleOfFields (V := V) (ρ := σB)).mp hbs
      have hSemBs := (ctd.hSem ρ pVals hpFit).2.2.2.1 bs hbsFit
      refine Algebra.Valid.intro
        ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr (((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemBs.2.1))
        (ctor_inj_mem_carrier ctd hpFit hbsFit)
    have hAfterFs := appList_mem_piTeleR hminMem
      ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hFsFit)
      (fun hℓ0 bs hbs => by
        rw [hℓ0]
        refine foldr_piR_zero_mem_univZero ?_
        have h0 := htargetZero hℓ0 _ (hFsValid bs hbs)
        dsimp only [Algebra.result] at h0
        rw [← hMotC] at h0
        exact h0)
    -- Apply to the induction hypotheses via `appList_mem_foldr_piR`
    rw [Algebra.step, appList_append, hMinVal, hHypMap]
    change appList (preVals[spec.nP + s]'(by omega)) fs ∈ˢ
      (recs.map _).foldr (fun B acc => piR ℓ B fun _ => acc)
        (appList (((preVals.take (spec.nP + s)).drop spec.nP).getD cd.mSlot pt)
          (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψ cd.mc j fs])) at hAfterFs
    rw [hMotC] at hAfterFs
    have hResEqA : appList (A.motive a.cls)
        (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψ cd.mc j fs]) = A.result a := by
      rw [Algebra.result, hIdxEq, hMajEq]
    rw [hResEqA] at hAfterFs
    refine appList_mem_foldr_piR hAfterFs (by simp) (fun l B x hB hx => ?_)
      (fun hℓ0 => htargetZero hℓ0 a (by
        have hv := hFsValid fs ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hFsFit)
        rcases a with ⟨ac, ais, amaj⟩
        dsimp only at hIdxEq hMajEq hv
        rw [hIdxEq, hMajEq]; exact hv))
    have hlRecs : l < recs.length := by
      have := (List.getElem?_eq_some_iff.mp hB).1; simpa using this
    rw [List.getElem?_eq_getElem (by simp; exact hlRecs), Option.some.injEq] at hB
    rw [List.getElem?_eq_getElem (by simp; exact hlRecs), Option.some.injEq] at hx
    subst hB; subst hx
    rw [List.getElem_map, List.getElem_map]
    have hpMem : recs[l] ∈ recs := List.getElem_mem hlRecs
    rcases hp : recs[l] with ⟨i, t, tl⟩
    rw [hp] at hpMem
    have hRec := hRecsAll (i, t, tl) hpMem
    have hMotT : ((preVals.take (spec.nP + s)).drop spec.nP).getD (pr.cdOf t hRec.2.1).mSlot pt =
        A.motive ⟨t, hRec.2.1⟩ :=
      hSlotEqOf _ ((pr.hMinSlotOf a.cls.1 a.cls.2 j hj).2.2.2 i t tl hRec.2.2 hRec.2.1)
    dsimp only
    rw [dif_pos hRec, dif_pos hRec]
    dsimp only [RecField.hypothesis, mkBlockRecField]
    refine lamTeleR_mem ℓ _ fun xs hxs => ?_
    rw [hMotT]
    have hRMem := mkBlockRecField_mem (ρ := ρ) (pVals := pVals) hj hfsLen hRec.1 hRec.2.1 hRec.2.2
    have hfCall := hf _ hRMem xs hxs
    have hGetEq : fs.get ⟨i, hfsLen ▸ hRec.1⟩ = fs.getD i pt := by
      have hiFs : i < fs.length := hfsLen ▸ hRec.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := fs) hiFs, Option.getD_some]
      rfl
    simpa only [Algebra.result, RecField.call, mkBlockRecField, hGetEq] using hfCall
  · -- `unique`
    intro a j fs j' fs' ⟨hj, hFsFit, hIdxEq, hMajEq⟩ ⟨hj', hFsFit', hIdxEq', hMajEq'⟩
    by_cases hℓ : ℓ = 0
    · right
      have hValid : A.Valid a := by
        let cd := pr.cdOf a.cls.1 a.cls.2
        let ctd := pr.ctdOf a.cls.1 a.cls.2 j hj
        have hSem := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
        have hMaj := ctor_inj_mem_carrier ctd hpFit hFsFit
        refine Algebra.Valid.intro
          ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr (((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr (hIdxEq ▸ hSem.2.1))) ?_
        change a.major ∈ˢ app (cd.D.carrier _ _ cd.mc) (tupW _ a.indices)
        rw [hIdxEq, hMajEq]; exact hMaj
      exact fun x y hx hy => subsingleton_of_mem_univZero (htargetZero hℓ a hValid) hx hy
    · left
      let cd := pr.cdOf a.cls.1 a.cls.2
      let ctd := pr.ctdOf a.cls.1 a.cls.2 j hj
      let ctd' := pr.ctdOf a.cls.1 a.cls.2 j' hj'
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      by_cases hw : cd.D.w ψ = 0
      · -- Subsingleton criterion (`D.w ψ = 0 ∧ ℓ ≠ 0`)
        have hSem := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
        have hresZ : spec.resSort.eval φ = 0 := by
          have hwEq := ((cd.hIdxOk ρ pVals hpFit).2.2 _ hSem.2.1).2.1
          exact hwEq.symm.trans hw
        have hLarge : spec.largeElim = true := by
          rcases h.elim_ok with ⟨_, helimZ, _⟩ | ⟨hL, _⟩
          · exact absurd (by simp [ℓ, helimZ, Ix.Kernel.Level.eval]) hℓ
          · exact hL
        have hSub : spec.members.length = 1 ∧ Kr = 1 ∧
            ∀ mem0, spec.members[0]? = some mem0 → mem0.ctors.length ≤ 1 := by
          rcases h.elim_ok with ⟨hF, _⟩ | ⟨_, _, _, _, _, _, hS⟩
          · rw [hLarge] at hF; exact nomatch hF
          · obtain ⟨h1, h2, h3⟩ := hS ⟨φ, hresZ⟩
            exact ⟨h1, h2, fun mem0 hm0 => (h3 mem0 hm0).1⟩
        rcases a with ⟨⟨c0, hc0'⟩, ais, amaj⟩
        dsimp only at hj hj' hFsFit hFsFit' hIdxEq hIdxEq' hMajEq hMajEq'
        have hcEq0 : c0 = 0 := by omega
        subst hcEq0
        have hCtLen1 : (w.g.ctors.getD 0 []).length ≤ 1 := by
          obtain ⟨mem0, _, ci0, hmem0, _, hci0, _, _, _, _, _, _, hctors0, _⟩ :=
            h.member_classes 0 (by omega)
          obtain ⟨ci1, xs1, hci1, hxs1, hxs1Len, _⟩ := h.ctors_ok 0 hc0'
          rw [hci0] at hci1; cases hci1
          rw [List.getD_eq_getElem?_getD, hxs1, Option.getD_some, hxs1Len, hctors0, List.length_map]
          exact hSub.2.2 mem0 hmem0
        have hjEq0 : j = 0 := by omega
        have hj'Eq0 : j' = 0 := by omega
        subst hjEq0; subst hj'Eq0
        obtain ⟨abC, _, hcvDen, habCLen, _, hSubEq⟩ :=
          subsingleton_fields_eq u h φ rb pr hresZ hLarge hc0' hj
        have hParAb : SpineFit ρ ((abC.take spec.nP).map (·.2.2)) pVals := by
          obtain ⟨_, hCtorR0⟩ := rb.hCtorReads₀
          have hjD0 : 0 < rb.D₀.nctors 0 := by
            have := pr.hCtorsLen 0 hc0'
            obtain ⟨hDeq, hmcEq, _, _⟩ := (pr.cdOf 0 hc0').hRoot (by omega)
            rw [hDeq, hmcEq] at this; omega
          obtain ⟨cvR, nPcR, nFR, hfR, _, _, hSatPar, _⟩ := hCtorR0 0 (by rw [rb.hK]; omega) 0 hjD0
          have hctName0 : (pr.ctdOf 0 hc0' 0 hj).x.cv.name = rb.D₀.ctorName 0 0 := by
            obtain ⟨hDeq, hmcEq, _, _⟩ := (pr.cdOf 0 hc0').hRoot (by omega)
            rw [(pr.ctdOf 0 hc0' 0 hj).hCtorName, hDeq, hmcEq]
          rw [← hctName0, (pr.ctdOf 0 hc0' 0 hj).hCtorFind] at hfR; cases hfR
          have hnPcEq : (pr.cdOf 0 hc0').ci.nPc = spec.nP := by
            obtain ⟨_, _, ci0, _, _, hci0, _, _, _, _, hnPc0, _⟩ := h.member_classes 0 (by omega)
            rw [(pr.cdOf 0 hc0').hci] at hci0; cases hci0; exact hnPc0
          have hSat0 : Sat V (rb.D₀.params φ).reverse (consList pVals ρ) :=
            sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
          have hSatAb := hSatPar φ abC _ hcvDen (by omega) (consList pVals ρ) hSat0
          rw [hnPcEq] at hSatAb
          have hLenAb : ((abC.take spec.nP).map (·.2.2)).length = pVals.length := by
            rw [List.length_map, List.length_take, habCLen, hpFit.length_eq, rb.hParamAsLen]; omega
          exact spineFit_of_sat_reverse hLenAb.symm hSatAb
        exact ⟨rfl, hSubEq hParAb hParAb hFsFit hFsFit' (hIdxEq.symm.trans hIdxEq')⟩
      · -- Positive-universe constructor injectivity (`D.w ψ ≠ 0`)
        have hfsLen : fs.length = (cd.D.fields ψ cd.mc j).length :=
          (((ctd.hSem ρ pVals hpFit).2.1 fs).mp hFsFit).length_eq
        have hfsLen' : fs'.length = (cd.D.fields ψ cd.mc j').length :=
          (((ctd'.hSem ρ pVals hpFit).2.1 fs').mp hFsFit').length_eq
        exact cd.hClause.mkInj ψ hw cd.mc (cd.hDwid ▸ cd.hmc) j fs j' fs'
          (pr.hCtorsLen a.cls.1 a.cls.2 ▸ hj) (pr.hCtorsLen a.cls.1 a.cls.2 ▸ hj')
          hfsLen hfsLen' (hMajEq.symm.trans hMajEq')
  · -- `induction`
    intro P hStep a ha
    have hMain := hInd hpFit
      (fun c is y => ∀ hc : c < Kr, P ⟨⟨c, hc⟩, is, y⟩)
      (fun c hc j hj fs hFsFit ih hc' => by
        refine hStep ⟨⟨c, hc'⟩, _, _⟩ j fs ⟨hj, hFsFit, rfl, rfl⟩ fun r hr xs hx => ?_
        let ctd := pr.ctdOf c hc' j hj
        have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
        obtain ⟨i, t, tl, hi, ht, hkind, rfl⟩ := blockRecFields_mem hj hfsLen hr
        have hXsFit := (fitsS_teleOfFields (V := V) (ρ := consList (fs.take i) σB)).mp hx
        have hGetEq : fs.get ⟨i, hfsLen ▸ hi⟩ = fs.getD i pt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hfsLen ▸ hi), Option.getD_some]; rfl
        simpa only [RecField.call, mkBlockRecField, hGetEq] using ih i t tl hi ht hkind xs hXsFit ht)
    cases ha with
    | intro hfit hmaj =>
      exact hMain _ _ _ _ ((fitsS_teleOfFields (V := V) (ρ := σB)).mp hfit) hmaj _


end BlockAlgebraSection

section BlockRecLeafSection
variable {V : Type w} [SetTheory V] {md : Mode}

/-- The ι-equation term for constructor `(c, j)` under the `Kr` `sigChainAV` recursor binders
`[r₀, ..., r_{Kr-1}]`. All outer Π-binder bits are `0` so it sits in `univZero` for
`RecLeaf.pt_mem_mkPisAV_eqE_iff` and `RecLeaf.mkPisAV_eqE_facts`. -/
noncomputable def blockRecEq {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (c : Nat) (hc : c < w.g.cls.length)
    (j : Nat) (hj : j < (w.g.ctors.getD c []).length) : AnnotTerm :=
  let Kr := w.g.cls.length
  let cd := pr.cdOf c hc
  let ctd := pr.ctdOf c hc j hj
  let s := pr.minSlotOf c hc j hj
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
  let rP := pr.preBs.length
  let Δ := w.g.slots.length
  let nF := ctd.x.nF
  let preDs : List (Nat × Nat × AnnotTerm) := pr.preBs.map fun p => (0, 0, p.2.2)
  let fDs : List (Nat × Nat × AnnotTerm) :=
    ctd.fBs.zipIdx.map fun p => (0, 0, p.1.2.2.liftN Δ p.2)
  let lhs : AnnotTerm :=
    AnnotTerm.mkAppN (.bvar (rP + nF + (Kr - 1 - c)))
      ((List.range rP).map (fun i => AnnotTerm.bvar (rP + nF - 1 - i)) ++
        ctd.resIdxAs.map (·.liftN Δ nF) ++
        [AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name ψ)
          (cd.dsAs.map (·.liftN (Δ + nF) 0) ++
            (List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i))])
  let recs := (List.range nF).filterMap fun i =>
    match ctd.x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  let ihLams : List AnnotTerm := recs.map fun (i, t, tl) =>
    if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
      let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
      mkLamsAV
        (rfs.xBs0.zipIdx.map fun p =>
          (bit, (p.1.2.2.liftN Δ (i + p.2)).liftN (nF - i) p.2))
        (AnnotTerm.mkAppN (.bvar (rP + nF + tl + (Kr - 1 - t)))
          ((List.range rP).map (fun k => AnnotTerm.bvar (rP + nF + tl - 1 - k)) ++
            rfs.idxAs0.map (fun a => (a.liftN Δ (i + tl)).liftN (nF - i) tl) ++
            [AnnotTerm.mkAppN (.bvar (nF - 1 - i + tl))
              ((List.range tl).map fun k => AnnotTerm.bvar (tl - 1 - k))]))
    else .sort 0
  let rhs : AnnotTerm :=
    AnnotTerm.mkAppN (.bvar (rP + nF - 1 - (spec.nP + s)))
      ((List.range nF).map (fun i => AnnotTerm.bvar (nF - 1 - i)) ++ ihLams)
  mkPisAV (preDs ++ fDs) (.eqE lhs rhs)

/-- All constructor ι-equations across the entire block. -/
noncomputable def blockRecEqs {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb) : List AnnotTerm :=
  (List.range w.g.cls.length).flatMap fun c =>
    if hc : c < w.g.cls.length then
      (List.range (w.g.ctors.getD c []).length).filterMap fun j =>
        if hj : j < (w.g.ctors.getD c []).length then
          some (blockRecEq u h φ rb pr c hc j hj)
        else none
    else []

private theorem blockRecEq_mem_blockRecEqs {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (c : Nat) (hc : c < w.g.cls.length)
    (j : Nat) (hj : j < (w.g.ctors.getD c []).length) :
    blockRecEq u h φ rb pr c hc j hj ∈ blockRecEqs u h φ rb pr := by
  unfold blockRecEqs
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  simp only [hc, ↓reduceDIte]
  refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
  simp only [hj, ↓reduceDIte]

private theorem mem_blockRecEqs_inv {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb) {e : AnnotTerm}
    (he : e ∈ blockRecEqs u h φ rb pr) :
    ∃ (c : Nat) (hc : c < w.g.cls.length) (j : Nat) (hj : j < (w.g.ctors.getD c []).length),
      e = blockRecEq u h φ rb pr c hc j hj := by
  unfold blockRecEqs at he
  obtain ⟨c, hcMem, hsub⟩ := List.mem_flatMap.mp he
  have hc : c < w.g.cls.length := List.mem_range.mp hcMem
  simp only [hc, ↓reduceDIte] at hsub
  obtain ⟨j, hjMem, hsome⟩ := List.mem_filterMap.mp hsub
  have hj : j < (w.g.ctors.getD c []).length := List.mem_range.mp hjMem
  simp only [hj, ↓reduceDIte, Option.some.injEq] at hsome
  exact ⟨c, hc, j, hj, hsome.symm⟩


omit [SetTheory V] in
private theorem openPisAtFvars_fvarsBelow :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      openPisAtFvars n e d = some (fvs, rest) →
      Expr.fvarsBelow d e →
      (∀ i fv, fvs[i]? = some fv → Expr.fvarsBelow (d + i) fv.fvarTypeD) ∧
      Expr.fvarsBelow (d + n) rest
  | 0, _, _, _, _, h, hfb => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨(fun _ _ hf => nomatch hf), hfb⟩
  | n + 1, d, .forallE dom body _, rest, fvs, h, hfb => by
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      rw [ho] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hfb' : Expr.fvarsBelow (d + 1) (body.instantiate1 (.fvar d dom) 0) :=
        Expr.fvarsBelow_instantiate1_gen (show Expr.fvarsBelow (d + 1) (.fvar d dom) from Nat.lt_succ_self d) 0
          (Expr.fvarsBelow_mono (Nat.le_succ d) hfb.2)
      obtain ⟨ih1, ih2⟩ := openPisAtFvars_fvarsBelow ho hfb'
      refine ⟨fun i fv hf => ?_, by rwa [show d + 1 + n = d + (n + 1) by omega] at ih2⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
        subst hf; exact hfb.1
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hf
        have h1 := ih1 i' fv hf
        rwa [show d + 1 + i' = d + (i' + 1) by omega] at h1
  | _ + 1, _, .bvar _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, h, _
  | _ + 1, _, .sort _, _, _, h, _ | _ + 1, _, .const _ _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _ | _ + 1, _, .lit _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, h, _ => nomatch h

omit [SetTheory V] in
private theorem fvarsBelow_getAppArgs : ∀ {d : Nat} {e : Expr md},
    Expr.fvarsBelow d e → ∀ a ∈ e.getAppArgs, Expr.fvarsBelow d a
  | _, .app f a, hfb, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact fvarsBelow_getAppArgs hfb.1 x hx
    · exact hfb.2
  | _, .bvar _, _, _, hx | _, .fvar _ _, _, _, hx | _, .sort _, _, _, hx
  | _, .const _ _, _, _, hx | _, .lam _ _ _, _, _, hx | _, .forallE _ _ _, _, _, hx
  | _, .letE _ _ _ _, _, _, hx | _, .lit _, _, _, hx | _, .proj _ _ _, _, _, hx => by
    simp [Expr.getAppArgs] at hx

omit [SetTheory V] in
private theorem targetPiDomsWith_fvarsBelow_at :
    ∀ {fvs : List (Expr md)} {e resN : Expr md} {bsN : List (Expr md × BinderMeta)} {ws : List (Expr md)}
      {d : Nat},
      Ix.Kernel.targetPiDomsWith fvs e = some ws →
      e.stripPis fvs.length = some (bsN, resN) →
      (∀ (q : Nat) fv, fvs[q]? = some fv → Expr.fvarsBelow (d + q + 1) fv) →
      ∀ (i : Nat) (w_i : Expr md), ws[i]? = some w_i →
        Expr.fvarsBelow d (bsN.getD i default).1 →
        Expr.fvarsBelow (d + i) w_i
  | [], _, _, _, _, _, htp, _, _, _, _, hwi, _ => by
    simp only [Ix.Kernel.targetPiDomsWith, Option.some.injEq] at htp
    subst htp; simp at hwi
  | fv :: fvs, .forallE dom body bm, resN, bsN, ws, d, htp, hst, hfvs, i, w_i, hwi, hbs => by
    simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at htp
    obtain ⟨ws', htp', rfl⟩ := htp
    simp only [List.length_cons, Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bsN', resN'⟩, hst', heq⟩ := hst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hwi
      subst hwi; simpa using hbs
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hwi
      have hstInst : (body.instantiate1 fv 0).stripPis fvs.length =
          some (bsN'.zipIdx.map (fun (p : (Expr md × BinderMeta) × Nat) => (p.1.1.instantiate1 fv p.2, p.1.2)),
            resN'.instantiate1 fv fvs.length) := by
        have go : ∀ (n k : Nat) (e0 res0 : Expr md) (bs0 : List (Expr md × BinderMeta)),
            e0.stripPis n = some (bs0, res0) →
            (e0.instantiate1 fv k).stripPis n =
              some ((bs0.zipIdx k).map (fun (p : (Expr md × BinderMeta) × Nat) => (p.1.1.instantiate1 fv p.2, p.1.2)),
                res0.instantiate1 fv (k + n)) := by
          intro n
          induction n with
          | zero =>
            intro k e0 res0 bs0 h
            simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; simp [Ix.Kernel.Expr.stripPis]
          | succ n ih =>
            intro k e0 res0 bs0 h
            cases e0 with
            | forallE t0 b0 m0 =>
              simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h
              obtain ⟨⟨bs1, res1⟩, h1, heq1⟩ := h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
              have ih1 := ih (k + 1) b0 res1 bs1 h1
              simp only [Expr.instantiate1, Ix.Kernel.Expr.stripPis, ih1, Option.map_some,
                List.zipIdx_cons, List.map_cons, show k + 1 + n = k + (n + 1) by omega]
            | _ => simp [Ix.Kernel.Expr.stripPis] at h
        simpa using go fvs.length 0 body resN' bsN' hst'
      have hi'Lt : i' < bsN'.length := by
        have hlen1 : bsN'.length = fvs.length := by
          have goS : ∀ {n : Nat} {e0 res0 : Expr md} {bs0 : List (Expr md × BinderMeta)},
              e0.stripPis n = some (bs0, res0) → bs0.length = n := by
            intro n; induction n with
            | zero => intro _ _ _ h; simp [Ix.Kernel.Expr.stripPis] at h; rw [h.1]; rfl
            | succ n ih =>
              intro e0 res0 bs0 h; cases e0 with
              | forallE _ _ _ =>
                simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h
                obtain ⟨⟨bs1, _⟩, h1, heq1⟩ := h; obtain ⟨rfl, _⟩ := Prod.mk.inj heq1
                simp [ih h1]
              | _ => simp [Ix.Kernel.Expr.stripPis] at h
          exact goS hst'
        have hlen2 : ws'.length = fvs.length := by
          have goL : ∀ {as : List (Expr md)} {e0 : Expr md} {out : List (Expr md)},
              Ix.Kernel.targetPiDomsWith as e0 = some out → out.length = as.length := by
            intro as; induction as with
            | nil => intro _ _ h; simp [Ix.Kernel.targetPiDomsWith] at h; subst h; rfl
            | cons _ _ ih =>
              intro e0 out h; cases e0 with
              | forallE _ _ _ =>
                simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at h
                obtain ⟨_, h', rfl⟩ := h; simp [ih h']
              | _ => simp [Ix.Kernel.targetPiDomsWith] at h
          exact goL htp'
        have := (List.getElem?_eq_some_iff.mp hwi).1; omega
      have hbs' : Expr.fvarsBelow (d + 1)
          ((bsN'.zipIdx.map fun (p : (Expr md × BinderMeta) × Nat) => (p.1.1.instantiate1 fv p.2, p.1.2)).getD i' default).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using hi'Lt), List.getElem_zipIdx, Option.map_some,
          Option.getD_some]
        have hfb0 : Expr.fvarsBelow d bsN'[i'].1 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
            List.getElem?_eq_getElem hi'Lt, Option.getD_some] at hbs
          exact hbs
        exact Expr.fvarsBelow_instantiate1_gen (hfvs 0 fv rfl) (0 + i') (Expr.fvarsBelow_mono (Nat.le_succ d) hfb0)
      have hres := targetPiDomsWith_fvarsBelow_at (d := d + 1) htp' hstInst
        (fun q fv' hfv' => by
          have h0 := hfvs (q + 1) fv' (by simpa using hfv')
          rwa [show d + (q + 1) + 1 = d + 1 + q + 1 by omega] at h0)
        i' w_i hwi hbs'
      rwa [show d + 1 + i' = d + (i' + 1) by omega] at hres
  | _ :: _, .bvar _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .fvar _ _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .sort _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .const _ _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .app _ _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .lam _ _ _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .letE _ _ _ _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .lit _, _, _, _, _, htp, _, _, _, _, _, _
  | _ :: _, .proj _ _ _, _, _, _, _, htp, _, _, _, _, _, _ => by
    simp [Ix.Kernel.targetPiDomsWith] at htp

/-- Every recursive field's `xBs0` and `idxAs0` satisfy the exact `Term.bvarsBelow` bounds. -/
theorem recFieldSem_bvarsBelow {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {c j i t tl : Nat} {cd : ClassDatum u h φ rb c} {ctd : CtorDatum u h φ rb cd j}
    {cdT : ClassDatum u h φ rb t} (rfs : RecFieldSem u h φ rb cd ctd i t tl cdT)
    (hi : i < ctd.x.nF) (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl)) :
    (∀ (q : Nat) (p : Nat × Nat × AnnotTerm), rfs.xBs0[q]? = some p →
      Term.bvarsBelow (spec.nP + i + q) p.2.2.erase) ∧
    (∀ a ∈ rfs.idxAs0, Term.bvarsBelow (spec.nP + i + tl) a.erase) := by
  let m := u.mp.base2
  obtain ⟨bsN, resN, hstN, hRecFb⟩ := ctd.hRecChecked.2.2.1
  have hwiFb : Expr.fvarsBelow (spec.nP + i) (ctd.ws.getD i default) := by
    have hdfvsLen : ctd.dfvs.length = ctd.x.nF := openPisAtFvars_length ctd.hopD
    have hwsGet : ctd.ws[i]? = some (ctd.ws.getD i default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (ctd.hwsLen.symm ▸ hi), Option.getD_some]
    exact targetPiDomsWith_fvarsBelow_at ctd.hws (hdfvsLen.symm ▸ hstN)
      (fun q fv hfv => by
        obtain ⟨dom, rfl⟩ := openPisAtFvars_getElem? ctd.hopD hfv
        show spec.nP + q < spec.nP + q + 1; omega)
      i _ hwsGet (hRecFb i t tl hkind).1
  have hOpFb := openPisAtFvars_fvarsBelow rfs.hOpen hwiFb
  refine ⟨fun q p hp => ?_, fun a ha => ?_⟩
  · have hqLt : q < tl := by rw [← rfs.hxBsLen]; exact (List.getElem?_eq_some_iff.mp hp).1
    have hqXs : q < rfs.xs0.length := by rw [rfs.hXsLen]; exact hqLt
    have hfvGet : rfs.xs0[q]? = some (rfs.xs0[q]'hqXs) := List.getElem?_eq_getElem hqXs
    have hden := rfs.hxBsDen q (rfs.xs0[q]'hqXs) p hfvGet hp
    exact denoteMeta_bvarsBelow_of_fvarsBelow m (hOpFb.1 q (rfs.xs0[q]'hqXs) hfvGet) hden.1 hden.2
  · obtain ⟨q, hqLt, rfl⟩ := List.mem_iff_getElem.mp ha
    have hqDrop : q < (rfs.leaf0.getAppArgs.drop cdT.ci.nPc).length := by
      rw [List.length_drop, rfs.hLeafArgsLen]; rw [rfs.hidxAsLen] at hqLt; omega
    have hden := rfs.hidxAsDen q _ _ (List.getElem?_eq_getElem hqDrop) (List.getElem?_eq_getElem hqLt)
    have hmemArg : (rfs.leaf0.getAppArgs.drop cdT.ci.nPc)[q] ∈ rfs.leaf0.getAppArgs :=
      List.mem_of_mem_drop (List.getElem_mem hqDrop)
    exact denoteMeta_bvarsBelow_of_fvarsBelow m (fvarsBelow_getAppArgs hOpFb.2 _ hmemArg) hden.1 hden.2

/-- Every ι-equation in `blockRecEqs` mentions only variables `< w.g.cls.length`. -/
private theorem blockRecEq_bvarsBelow {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (c : Nat) (hc : c < w.g.cls.length)
    (j : Nat) (hj : j < (w.g.ctors.getD c []).length) :
    Term.bvarsBelow w.g.cls.length (blockRecEq u h φ rb pr c hc j hj).erase := by
  let m := u.mp.base2
  let Kr := w.g.cls.length
  let cd := pr.cdOf c hc
  let ctd := pr.ctdOf c hc j hj
  let s := pr.minSlotOf c hc j hj
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let rP := pr.preBs.length
  let Δ := w.g.slots.length
  let nF := ctd.x.nF
  have hrPEq : rP = spec.nP + Δ := pr.hPreLenEq
  have hPreBv : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), pr.preBs[i]? = some p →
      Term.bvarsBelow i p.2.2.erase := by
    have h0 := (pr.hRecTy c hc).2.2.2.2.1
    rw [pr.hGtyAShape c hc] at h0
    have h1 := (bvarsBelow_mkPisAV h0).1
    intro i p hp
    have hiLt : i < rP := (List.getElem?_eq_some_iff.mp hp).1
    have h2 := h1 i p (by
      rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_left hiLt]; exact hp)
    simpa only [Nat.zero_add] using h2
  have hTyDBv : Term.bvarsBelow spec.nP (mkPisAV ctd.fBs (AnnotTerm.mkAppN
      (m.acval cd.ci.ind ψ) (ctd.resParAs ++ ctd.resIdxAs))).erase :=
    denoteMeta_bvarsBelow m ctd.hTyDW ctd.hTyDLb ctd.hTyDDen
  have hFbsBv : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ctd.fBs[i]? = some p →
      Term.bvarsBelow (spec.nP + i) p.2.2.erase := (bvarsBelow_mkPisAV hTyDBv).1
  have hResIdxBv : ∀ a ∈ ctd.resIdxAs, Term.bvarsBelow (spec.nP + nF) a.erase := by
    have hbody := (bvarsBelow_mkPisAV hTyDBv).2
    rw [ctd.hfBsLen] at hbody
    intro a ha
    exact (bvarsBelow_mkAppN_inv hbody).2 a (List.mem_append_right _ ha)
  have hDsBv : ∀ d ∈ cd.dsAs, Term.bvarsBelow spec.nP d.erase := by
    intro d hd
    obtain ⟨q, hqLt, rfl⟩ := List.mem_iff_getElem.mp hd
    have hdsLen : cd.dsAs.length = cd.ci.ds.length := (denoteMetaSpine_length_eq cd.hDsSp).symm
    have hqD : q < cd.ci.ds.length := hdsLen ▸ hqLt
    obtain ⟨d', hd', hden⟩ := denoteMetaSpine_getElem? cd.hDsSp q _ (List.getElem?_eq_getElem hqD)
    have hdEq : d' = cd.dsAs[q] := Option.some.inj (hd'.symm.trans (List.getElem?_eq_getElem hqLt))
    subst hdEq
    have hW := cd.hDsW _ (List.getElem_mem hqD)
    exact denoteMeta_bvarsBelow m hW.1 hW.2.1 hden
  have hPreLenGoal : pr.preBs.length = spec.nP + w.g.slots.length := pr.hPreLenEq
  have hsLtGoal : pr.minSlotOf c hc j hj < w.g.slots.length := (pr.hMinSlotOf c hc j hj).1
  have hFbsLenGoal : (pr.ctdOf c hc j hj).fBs.length = (pr.ctdOf c hc j hj).x.nF := ctd.hfBsLen
  have hnFEqGoal : nF = (pr.ctdOf c hc j hj).x.nF := rfl
  unfold blockRecEq
  refine bvarsBelow_mkPisAV_of (fun i p hp => ?_) ?_
  · by_cases hi : i < rP
    · rw [List.getElem?_append_left (by simp; exact hi), List.getElem?_map] at hp
      cases hpi : pr.preBs[i]? with
      | none => rw [hpi] at hp; exact nomatch hp
      | some p0 =>
        rw [hpi, Option.map_some, Option.some.injEq] at hp
        subst hp
        exact Term.bvarsBelow.mono (by omega) (hPreBv i p0 hpi)
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.getElem?_map] at hp
      cases hz : ctd.fBs.zipIdx[i - rP]? with
      | none => rw [hz] at hp; exact nomatch hp
      | some pz =>
        rw [hz, Option.map_some, Option.some.injEq] at hp
        subst hp
        have hqLt : i - rP < ctd.fBs.length := by
          have := (List.getElem?_eq_some_iff.mp hz).1; simpa using this
        rw [List.getElem?_eq_getElem (by simpa using hqLt), List.getElem_zipIdx, Option.some.injEq] at hz
        subst hz
        have hbv := hFbsBv (i - rP) ctd.fBs[i - rP] (List.getElem?_eq_getElem hqLt)
        exact Term.bvarsBelow.mono (by dsimp only [rP, Δ] at *; omega) (bvarsBelow_liftN_le (δ := Δ) hbv)
  · simp only [List.length_append, List.length_map, List.length_zipIdx, hFbsLenGoal]
    refine ⟨?_, ?_⟩
    · -- `lhs`
      refine bvarsBelow_mkAppN_of (by dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega) fun a ha => ?_
      rcases List.mem_append.mp ha with ha1 | ha2
      · rcases List.mem_append.mp ha1 with ha11 | ha12
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha11
          have hkLt : k < pr.preBs.length := List.mem_range.mp hk
          dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega
        · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp ha12
          exact Term.bvarsBelow.mono (by dsimp only [Δ, nF] at *; omega) (bvarsBelow_liftN_le (δ := Δ) (hResIdxBv r0 hr0))
      · rw [List.mem_singleton] at ha2; subst ha2
        refine bvarsBelow_mkAppN_of
          (Term.bvarsBelow.mono (Nat.zero_le _) (m.acval_erase _ _ ▸ m.cval_closed _ _)) fun a' ha' => ?_
        rcases List.mem_append.mp ha' with ha'1 | ha'2
        · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp ha'1
          exact Term.bvarsBelow.mono (by dsimp only [Δ, nF] at *; omega) (bvarsBelow_liftN_le (δ := Δ + nF) (hDsBv d0 hd0))
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha'2
          have hkLt : k < (pr.ctdOf c hc j hj).x.nF := List.mem_range.mp hk
          dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega
    · -- `rhs`
      refine bvarsBelow_mkAppN_of (by dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega) fun a ha => ?_
      rcases List.mem_append.mp ha with ha1 | ha2
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha1
        have hkLt : k < (pr.ctdOf c hc j hj).x.nF := List.mem_range.mp hk
        dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega
      · obtain ⟨⟨i, t, tl⟩, _, rfl⟩ := List.mem_map.mp ha2
        split
        · next hRec =>
          have hiNF : i < (pr.ctdOf c hc j hj).x.nF := hRec.1
          have htKr : t < w.g.cls.length := hRec.2.1
          let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
          have hXbsLenGoal : (pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2).xBs0.length = tl := rfs.hxBsLen
          obtain ⟨hXbv, hIdxBv⟩ := recFieldSem_bvarsBelow rfs hRec.1 hRec.2.2
          refine bvarsBelow_mkLamsAV_of (fun q p hp => ?_) ?_
          · rw [List.getElem?_map] at hp
            cases hz : rfs.xBs0.zipIdx[q]? with
            | none => rw [hz] at hp; exact nomatch hp
            | some pz =>
              rw [hz, Option.map_some, Option.some.injEq] at hp
              subst hp
              have hqLt : q < rfs.xBs0.length := by
                have := (List.getElem?_eq_some_iff.mp hz).1; simpa using this
              rw [List.getElem?_eq_getElem (by simpa using hqLt), List.getElem_zipIdx, Option.some.injEq] at hz
              subst hz
              have hbv0 := hXbv q rfs.xBs0[q] (List.getElem?_eq_getElem hqLt)
              have hbv1 := bvarsBelow_liftN_le (δ := Δ) (c := i + q) hbv0
              have hbv2 := bvarsBelow_liftN_le (δ := nF - i) (c := q) hbv1
              dsimp only
              rw [Nat.zero_add]
              exact Term.bvarsBelow.mono (by dsimp only [Δ, nF] at *; omega) hbv2
          · simp only [List.length_map, List.length_zipIdx, hXbsLenGoal]
            refine bvarsBelow_mkAppN_of (by dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega)
              fun b hb => ?_
            rcases List.mem_append.mp hb with hb1 | hb2
            · rcases List.mem_append.mp hb1 with hb11 | hb12
              · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb11
                have hkLt : k < pr.preBs.length := List.mem_range.mp hk
                dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega
              · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hb12
                have hbv0 := hIdxBv a0 ha0
                have hbv1 := bvarsBelow_liftN_le (δ := Δ) (c := i + tl) hbv0
                have hbv2 := bvarsBelow_liftN_le (δ := nF - i) (c := tl) hbv1
                exact Term.bvarsBelow.mono (by dsimp only [Δ, nF] at *; omega) hbv2
            · rw [List.mem_singleton] at hb2; subst hb2
              refine bvarsBelow_mkAppN_of (by dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega) fun b' hb' => ?_
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb'
              have hkLt : k < tl := List.mem_range.mp hk
              dsimp only [AnnotTerm.erase, Term.bvarsBelow]; omega
        · trivial

/-- Helper: `interp V (consList xs (consList vs σ))` on an `AnnotTerm` lifted by `Δ` at `i + q`
and then `nF - i` at `q` evaluates identically in `consList xs (consList (fs.take i) (consList pVals ρ))`. -/
theorem interp_liftN_recField_eq {a : AnnotTerm} {specP Δ i nF q : Nat}
    {xs fs slotVs pVals : List V} {ρ ρ' : Nat → V}
    (hxs : xs.length = q) (hfs : fs.length = nF) (hslot : slotVs.length = Δ)
    (hp : pVals.length = specP) (hi : i ≤ nF)
    (hbv : Term.bvarsBelow (specP + i + q) a.erase) :
    interp V (consList xs (consList fs (consList (pVals ++ slotVs) ρ')))
      ((a.liftN Δ (i + q)).liftN (nF - i) q) =
      interp V (consList xs (consList (fs.take i) (consList pVals ρ))) a := by
  have hfsSplit : fs = fs.take i ++ fs.drop i := (List.take_append_drop i fs).symm
  have hdropLen : (fs.drop i).length = nF - i := by rw [List.length_drop, hfs]
  have htakeLen : (fs.take i).length = i := by rw [List.length_take, hfs]; omega
  conv => lhs; rw [hfsSplit, consList_append]
  have h1 := interp_liftN_consList_skip xs (fs.drop i) (consList (fs.take i) (consList (pVals ++ slotVs) ρ'))
    (a.liftN Δ (i + q))
  rw [hxs, hdropLen] at h1
  rw [h1, consList_append pVals slotVs, ← consList_append (fs.take i) xs]
  have h2 := interp_liftN_consList_skip (fs.take i ++ xs) slotVs (consList pVals ρ') a
  rw [List.length_append, htakeLen, hxs, hslot] at h2
  rw [h2, ← consList_append pVals (fs.take i ++ xs),
    ← consList_append (fs.take i) xs, ← consList_append pVals (fs.take i ++ xs)]
  exact interp_congr_bvarsBelow (by simpa [hp, htakeLen, hxs, Nat.add_assoc] using hbv)

/-- Companion `WellDenotedV` version of `interp_liftN_recField_eq`. -/
theorem wdV_liftN_recField_iff {a : AnnotTerm} {specP Δ i nF q : Nat}
    {xs fs slotVs pVals : List V} {ρ ρ' : Nat → V}
    (hxs : xs.length = q) (hfs : fs.length = nF) (hslot : slotVs.length = Δ)
    (hp : pVals.length = specP) (hi : i ≤ nF)
    (hbv : Term.bvarsBelow (specP + i + q) a.erase) :
    WellDenotedV V (consList xs (consList fs (consList (pVals ++ slotVs) ρ')))
      ((a.liftN Δ (i + q)).liftN (nF - i) q) ↔
      WellDenotedV V (consList xs (consList (fs.take i) (consList pVals ρ))) a := by
  have hfsSplit : fs = fs.take i ++ fs.drop i := (List.take_append_drop i fs).symm
  have hdropLen : (fs.drop i).length = nF - i := by rw [List.length_drop, hfs]
  have htakeLen : (fs.take i).length = i := by rw [List.length_take, hfs]; omega
  conv => lhs; rw [hfsSplit, consList_append]
  have h1 := wellDenotedV_liftN_consList_skip (V := V) xs (fs.drop i)
    (consList (fs.take i) (consList (pVals ++ slotVs) ρ')) (a.liftN Δ (i + q))
  rw [hxs, hdropLen] at h1
  rw [h1, consList_append pVals slotVs, ← consList_append (fs.take i) xs]
  have h2 := wellDenotedV_liftN_consList_skip (V := V) (fs.take i ++ xs) slotVs (consList pVals ρ') a
  rw [List.length_append, htakeLen, hxs, hslot] at h2
  rw [h2, ← consList_append pVals (fs.take i ++ xs),
    ← consList_append (fs.take i) xs, ← consList_append pVals (fs.take i ++ xs)]
  exact wellDenotedV_congr_bvarsBelow (by simpa [hp, htakeLen, hxs, Nat.add_assoc] using hbv)

/-- Helper: applying a recursor `rVal ∈ˢ interp V ρ (pr.gtyAOf t ht)` (represented by `fTerm`)
to `preVars`, `idxTerms`, and `majTerm` is `WellDenotedV` and inhabits `A.result`. -/
theorem recApp_wd_and_mem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    (pr : PrefixAndRecTyData u h φ rb)
    {t : Nat} (ht : t < w.g.cls.length)
    {ρ τ : Nat → V} {preVals is : List V}
    (hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals)
    (hisFit : SpineFit (consList (preVals.take spec.nP) ρ) ((pr.cdOf t ht).idxBs.map (·.2.2)) is)
    {fTerm majTerm : AnnotTerm} {preTerms idxTerms : List AnnotTerm}
    (hfWd : WellDenotedV V τ fTerm)
    (hfMem : interp V τ fTerm ∈ˢ interp V ρ (pr.gtyAOf t ht))
    (hpreWd : ∀ a ∈ preTerms, WellDenotedV V τ a)
    (hpreVal : preTerms.map (interp V τ) = preVals)
    (hidxWd : ∀ a ∈ idxTerms, WellDenotedV V τ a)
    (hidxVal : idxTerms.map (interp V τ) = is)
    (hmajWd : WellDenotedV V τ majTerm)
    (hmajMem : interp V τ majTerm ∈ˢ
      (blockAlgebra u h φ rb pr ρ preVals).major ⟨t, ht⟩ is) :
    WellDenotedV V τ (AnnotTerm.mkAppN fTerm (preTerms ++ idxTerms ++ [majTerm])) ∧
    interp V τ (AnnotTerm.mkAppN fTerm (preTerms ++ idxTerms ++ [majTerm])) ∈ˢ
      (blockAlgebra u h φ rb pr ρ preVals).result ⟨⟨t, ht⟩, is, interp V τ majTerm⟩ := by
  let A := blockAlgebra u h φ rb pr ρ preVals
  let ℓ := w.g.elim.eval φ
  have hTyEq := (pr.hRecTy t ht).2.2.2.2.2.2.2.1 ρ
  rw [hTyEq] at hfMem
  have hZeroPre : ℓ = 0 → ∀ bs, FitsS (teleOfFields ρ (pr.preBs.map (·.2.2))) bs →
      piTeleR ℓ (teleOfFields (consList (bs.take spec.nP) ρ) ((pr.cdOf t ht).idxBs.map (·.2.2)))
        (fun is' => piR ℓ (app ((pr.cdOf t ht).D.carrier
            (Level.substFn φ (pr.cdOf t ht).cvC.levelParams (pr.cdOf t ht).ci.lvls)
            (consList ((pr.cdOf t ht).dsAs.map (interp V (consList (bs.take spec.nP) ρ))) ρ)
            (pr.cdOf t ht).mc)
          (tupW ((pr.cdOf t ht).D.u (pr.cdOf t ht).mc
            (Level.substFn φ (pr.cdOf t ht).cvC.levelParams (pr.cdOf t ht).ci.lvls)) is'))
        (fun y => appList ((bs.drop spec.nP).getD (pr.cdOf t ht).mSlot pt) (is' ++ [y]))) ∈ˢ (univZero : V) := by
    intro h0 bs _
    rw [h0]
    exact piTeleR_zero_mem_univZero fun _ _ => piR_zero_mem_univZero
  have hStep1 := wellDenotedV_mkAppN_of_piTeleR hfWd hfMem hpreWd
    (by rw [hpreVal]; exact (fitsS_teleOfFields (V := V) (ρ := ρ)).mpr hpreFit) hZeroPre
  rw [hpreVal] at hStep1
  have hZeroIdx : ℓ = 0 → ∀ bs, FitsS (teleOfFields (consList (preVals.take spec.nP) ρ)
      ((pr.cdOf t ht).idxBs.map (·.2.2))) bs →
      piR ℓ (A.major ⟨t, ht⟩ bs) (fun y => A.result ⟨⟨t, ht⟩, bs, y⟩) ∈ˢ (univZero : V) := by
    intro h0 _ _
    rw [h0]; exact piR_zero_mem_univZero
  have hStep2 := wellDenotedV_mkAppN_of_piTeleR hStep1.1 hStep1.2 hidxWd
    (by rw [hidxVal]; exact (fitsS_teleOfFields (V := V) (ρ := consList (preVals.take spec.nP) ρ)).mpr hisFit)
    hZeroIdx
  rw [hidxVal] at hStep2
  have hZeroMaj : ℓ = 0 → ∀ y, y ∈ˢ A.major ⟨t, ht⟩ is → A.result ⟨⟨t, ht⟩, is, y⟩ ∈ˢ (univZero : V) := by
    intro h0 y hy
    have hmem := blockAlgebra_result_mem_univ u h φ rb pr ρ preVals hpreFit
      ⟨⟨t, ht⟩, is, y⟩ (.intro ((fitsS_teleOfFields (V := V) (ρ := consList (preVals.take spec.nP) ρ)).mpr hisFit) hy)
    change A.result ⟨⟨t, ht⟩, is, y⟩ ∈ˢ (univ ℓ : V) at hmem
    rwa [h0, univ_zero] at hmem
  have hStep3Wd : WellDenotedV V τ (.app (AnnotTerm.mkAppN (AnnotTerm.mkAppN fTerm preTerms) idxTerms) majTerm) := by
    refine ⟨?_, ?_⟩
    · rw [WellDenoted_app]
      exact ⟨hStep2.1.1, hmajWd.1, ℓ, A.major ⟨t, ht⟩ is, fun y => A.result ⟨⟨t, ht⟩, is, y⟩,
        hStep2.2, hmajMem, hZeroMaj⟩
    · rw [AnnotValid_app]; exact ⟨hStep2.1.2, hmajWd.2⟩
  have hStep3Mem := app_mem_piR hStep2.2 hmajMem hZeroMaj
  have hAppAppend : ∀ (f : AnnotTerm) (xs ys : List AnnotTerm),
      AnnotTerm.mkAppN f (xs ++ ys) = AnnotTerm.mkAppN (AnnotTerm.mkAppN f xs) ys := by
    intro f xs ys
    induction xs generalizing f with
    | nil => rfl
    | cons x xs ih => exact ih (.app f x)
  have hAppEq : AnnotTerm.mkAppN fTerm (preTerms ++ idxTerms ++ [majTerm]) =
      .app (AnnotTerm.mkAppN (AnnotTerm.mkAppN fTerm preTerms) idxTerms) majTerm := by
    rw [hAppAppend, hAppAppend]; rfl
  rw [hAppEq]
  exact ⟨hStep3Wd, hStep3Mem⟩

/-- Helper: for any recursor tuple `rs` typed at `pr.gtyAOf`, every equation `blockRecEq` is
in `univZero` and `WellDenotedV`. -/
private theorem blockRecEq_facts {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (c : Nat) (hc : c < w.g.cls.length)
    (j : Nat) (hj : j < (w.g.ctors.getD c []).length)
    (ρ : Nat → V) (rs : List V) (hrsLen : rs.length = w.g.cls.length)
    (hrsMem : ∀ t (ht : t < w.g.cls.length), rs.getD t pt ∈ˢ interp V ρ (pr.gtyAOf t ht)) :
    interp V (consList rs ρ) (blockRecEq u h φ rb pr c hc j hj) ∈ˢ (univZero : V) ∧
      WellDenotedV V (consList rs ρ) (blockRecEq u h φ rb pr c hc j hj) := by
  let m := u.mp.base2
  let Kr := w.g.cls.length
  let cd := pr.cdOf c hc
  let ctd := pr.ctdOf c hc j hj
  let s := pr.minSlotOf c hc j hj
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
  let ℓ := w.g.elim.eval φ
  let rP := pr.preBs.length
  let Δ := w.g.slots.length
  let nF := ctd.x.nF
  have hrPEq : rP = spec.nP + Δ := pr.hPreLenEq
  have hbitIff : bit = 0 ↔ ℓ = 0 := pwBit_zeronessOf φ w.g.elim
  have hPreBv : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), pr.preBs[i]? = some p →
      Term.bvarsBelow i p.2.2.erase := by
    have h0 := (pr.hRecTy c hc).2.2.2.2.1
    rw [pr.hGtyAShape c hc] at h0
    have h1 := (bvarsBelow_mkPisAV h0).1
    intro i p hp
    have hiLt : i < rP := (List.getElem?_eq_some_iff.mp hp).1
    simpa only [Nat.zero_add] using h1 i p (by
      rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_left hiLt]; exact hp)
  have hTyDBv : Term.bvarsBelow spec.nP (mkPisAV ctd.fBs (AnnotTerm.mkAppN
      (m.acval cd.ci.ind ψ) (ctd.resParAs ++ ctd.resIdxAs))).erase :=
    denoteMeta_bvarsBelow m ctd.hTyDW ctd.hTyDLb ctd.hTyDDen
  have hFbsBv : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ctd.fBs[i]? = some p →
      Term.bvarsBelow (spec.nP + i) p.2.2.erase := (bvarsBelow_mkPisAV hTyDBv).1
  have hResIdxBv : ∀ a ∈ ctd.resIdxAs, Term.bvarsBelow (spec.nP + nF) a.erase := by
    have hbody := (bvarsBelow_mkPisAV hTyDBv).2
    rw [ctd.hfBsLen] at hbody
    intro a ha; exact (bvarsBelow_mkAppN_inv hbody).2 a (List.mem_append_right _ ha)
  have hPreSpIff : ∀ (i : Nat) (hi : i ≤ rP) (pre : List V),
      SpineFit (consList rs ρ) ((pr.preBs.take i).map (·.2.2)) pre ↔
        SpineFit ρ ((pr.preBs.take i).map (·.2.2)) pre := by
    intro i hi pre
    have go : ∀ (k : Nat) (hk : k ≤ rP) (xs : List V),
        SpineFit (consList rs ρ) ((pr.preBs.take k).map (·.2.2)) xs ↔
          SpineFit ρ ((pr.preBs.take k).map (·.2.2)) xs := by
      intro k hk xs
      induction k generalizing xs with
      | zero => cases xs <;> simp [SpineFit]
      | succ k ih =>
        have hkLt : k < rP := by omega
        have htk : pr.preBs.take (k + 1) = pr.preBs.take k ++ [pr.preBs[k]] :=
          List.take_succ_eq_append_getElem hkLt
        rw [htk, List.map_append, List.map_singleton]
        constructor
        · intro hsp
          have hlen : xs.length = k + 1 := by
            have := hsp.length_eq; simp only [List.length_append, List.length_map, List.length_take,
              List.length_singleton] at this; omega
          have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
            rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
          rw [hxsplit] at hsp ⊢
          have hsp' := (spineFit_append_iff (by simp [hlen]; omega)).mp hsp
          refine (spineFit_append_iff (by simp [hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
          have hbv := hPreBv k pr.preBs[k] (List.getElem?_eq_getElem hkLt)
          have htkLen : (xs.take k).length = k := by simp [hlen]
          have hEq : interp V (consList (xs.take k) (consList rs ρ)) pr.preBs[k].2.2 =
              interp V (consList (xs.take k) ρ) pr.preBs[k].2.2 :=
            interp_congr_bvarsBelow (htkLen.symm ▸ hbv)
          simpa [SpineFit, hEq] using hsp'.2
        · intro hsp
          have hlen : xs.length = k + 1 := by
            have := hsp.length_eq; simp only [List.length_append, List.length_map, List.length_take,
              List.length_singleton] at this; omega
          have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
            rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
          rw [hxsplit] at hsp ⊢
          have hsp' := (spineFit_append_iff (by simp [hlen]; omega)).mp hsp
          refine (spineFit_append_iff (by simp [hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
          have hbv := hPreBv k pr.preBs[k] (List.getElem?_eq_getElem hkLt)
          have htkLen : (xs.take k).length = k := by simp [hlen]
          have hEq : interp V (consList (xs.take k) (consList rs ρ)) pr.preBs[k].2.2 =
              interp V (consList (xs.take k) ρ) pr.preBs[k].2.2 :=
            interp_congr_bvarsBelow (htkLen.symm ▸ hbv)
          simpa [SpineFit, hEq] using hsp'.2
    exact go i hi pre
  have hFbsLiftSpIff : ∀ (preVals : List V) (hpreLen : preVals.length = rP) (k : Nat) (hk : k ≤ nF)
      (fsPre : List V),
      let pVals := preVals.take spec.nP
      SpineFit (consList preVals (consList rs ρ))
        (((ctd.fBs.zipIdx.map fun p => (0, 0, p.1.2.2.liftN Δ p.2)).take k).map (·.2.2)) fsPre ↔
      SpineFit (consList pVals ρ) ((ctd.fBs.take k).map (·.2.2)) fsPre := by
    intro preVals hpreLen k hk fsPre pVals
    have hpSplit : preVals = pVals ++ preVals.drop spec.nP := (List.take_append_drop spec.nP preVals).symm
    have hpLen : pVals.length = spec.nP := by simp [pVals, hpreLen, hrPEq]
    have hslotLen : (preVals.drop spec.nP).length = Δ := by simp [hpreLen, hrPEq]
    induction k generalizing fsPre with
    | zero => cases fsPre <;> simp [SpineFit]
    | succ k ih =>
      have hkLt : k < nF := by omega
      have htk1 : ((ctd.fBs.zipIdx.map fun p => (0, 0, p.1.2.2.liftN Δ p.2)).take (k + 1)).map (·.2.2) =
          ((ctd.fBs.zipIdx.map fun p => (0, 0, p.1.2.2.liftN Δ p.2)).take k).map (·.2.2) ++
            [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2.liftN Δ k] := by
        rw [List.take_succ_eq_append_getElem (by simp [ctd.hfBsLen]; exact hkLt),
          List.map_append, List.map_singleton, List.getElem_map, List.getElem_zipIdx]
        simp
      have htk2 : (ctd.fBs.take (k + 1)).map (·.2.2) =
          (ctd.fBs.take k).map (·.2.2) ++ [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2] := by
        rw [List.take_succ_eq_append_getElem (ctd.hfBsLen.symm ▸ hkLt), List.map_append, List.map_singleton]
      rw [htk1, htk2]
      have hIntEq : ∀ (xs : List V), xs.length = k →
          interp V (consList xs (consList preVals (consList rs ρ)))
            ((ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2.liftN Δ k) =
          interp V (consList xs (consList pVals ρ)) (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2 := by
        intro xs hxs
        have h1 := interp_liftN_consList_skip xs (preVals.drop spec.nP) (consList pVals (consList rs ρ))
          (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2
        rw [hxs, hslotLen] at h1
        rw [hpSplit, consList_append, h1, ← consList_append pVals xs, ← consList_append pVals xs]
        have hbv := hFbsBv k _ (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hkLt))
        exact interp_congr_bvarsBelow (by simpa [hpLen, hxs] using hbv)
      constructor
      · intro hsp
        have hlen : fsPre.length = k + 1 := by
          have := hsp.length_eq
          simp only [List.length_append, List.length_map, List.length_take, List.length_zipIdx,
            List.length_singleton] at this
          have := ctd.hfBsLen; omega
        have hxsplit : fsPre = fsPre.take k ++ [fsPre[k]'(by omega)] := by
          rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
        rw [hxsplit] at hsp ⊢
        have hsp' := (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mp hsp
        refine (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
        have hEq := hIntEq (fsPre.take k) (by simp [hlen])
        simpa [SpineFit, hEq] using hsp'.2
      · intro hsp
        have hlen : fsPre.length = k + 1 := by
          have := hsp.length_eq
          simp only [List.length_append, List.length_map, List.length_take, List.length_singleton] at this
          have := ctd.hfBsLen; omega
        have hxsplit : fsPre = fsPre.take k ++ [fsPre[k]'(by omega)] := by
          rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
        rw [hxsplit] at hsp ⊢
        have hsp' := (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mp hsp
        refine (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
        have hEq := hIntEq (fsPre.take k) (by simp [hlen])
        simpa [SpineFit, hEq] using hsp'.2
  unfold blockRecEq
  refine mkPisAV_eqE_facts (fun d hd => ?_) (fun i d hi pre hpre => ?_) (fun allVs hall => ?_)
  · rcases List.mem_append.mp hd with hd1 | hd2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd1; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd2; rfl
  · -- Domain `WellDenotedV`
    by_cases hilt : i < rP
    · rw [List.getElem?_append_left (by simp; exact hilt), List.getElem?_map] at hi
      cases hpi : pr.preBs[i]? with
      | none => rw [hpi] at hi; exact nomatch hi
      | some p0 =>
        rw [hpi, Option.map_some, Option.some.injEq] at hi
        subst hi
        have htake : (((pr.preBs.map fun (p : Nat × Nat × AnnotTerm) => (0, 0, p.2.2)) ++
            (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2))).take i).map
              (fun p : Nat × Nat × AnnotTerm => p.2.2) =
            (pr.preBs.take i).map (·.2.2) := by
          rw [List.take_append_of_le_length (by simp; omega), List.map_take, List.map_map, ← List.map_take]; rfl
        rw [htake] at hpre
        have hpre0 := (hPreSpIff i (Nat.le_of_lt hilt) pre).mp hpre
        have hgtyWd := (pr.hRecTy c hc).2.2.2.2.2.1 ρ
        rw [pr.hGtyAShape c hc] at hgtyWd
        have hwd1 := (wellDenotedV_mkPisAV_elim hgtyWd).1 i p0
          (by rw [List.getElem?_append_left (by rw [List.length_append]; omega),
                List.getElem?_append_left hilt]; exact hpi) pre
          (by
            rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
              List.take_append_of_le_length (Nat.le_of_lt hilt)]
            exact hpre0)
        have hpreLen : pre.length = i := by
          rw [hpre0.length_eq, List.length_map, List.length_take]; omega
        exact (wellDenotedV_congr_bvarsBelow (hpreLen.symm ▸ hPreBv i p0 hpi)).mpr hwd1
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.getElem?_map] at hi
      cases hz : ctd.fBs.zipIdx[i - rP]? with
      | none => rw [hz] at hi; exact nomatch hi
      | some pz =>
        rw [hz, Option.map_some, Option.some.injEq] at hi
        subst hi
        have hqLt : i - rP < nF := by
          have := (List.getElem?_eq_some_iff.mp hz).1; simp [ctd.hfBsLen] at this; exact this
        rw [List.getElem?_eq_getElem (by simp [ctd.hfBsLen]; exact hqLt), List.getElem_zipIdx,
          Option.some.injEq] at hz
        subst hz
        have htake : (((pr.preBs.map fun (p : Nat × Nat × AnnotTerm) => (0, 0, p.2.2)) ++
            (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2))).take i).map
              (fun p : Nat × Nat × AnnotTerm => p.2.2) =
            pr.preBs.map (·.2.2) ++
              ((ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).take (i - rP)).map
                (fun p : Nat × Nat × AnnotTerm => p.2.2) := by
          rw [List.take_append, List.take_of_length_le (by simp; omega), List.map_append,
            List.length_map, List.map_map]; rfl
        rw [htake] at hpre
        have hpreLenAll : pre.length = i := by
          rw [hpre.length_eq, List.length_append, List.length_map, List.length_map,
            List.length_take, List.length_map, List.length_zipIdx, ctd.hfBsLen]; omega
        have hsplit : pre = pre.take rP ++ pre.drop rP := (List.take_append_drop rP pre).symm
        rw [hsplit] at hpre ⊢
        have hsp := (spineFit_append_iff (by simp [rP, hpreLenAll]; omega)).mp hpre
        have hpreFit0 : SpineFit ρ (pr.preBs.map (·.2.2)) (pre.take rP) := by
          have h0 := (hPreSpIff rP (Nat.le_refl _) (pre.take rP)).mp (by simpa [rP] using hsp.1)
          simpa [rP] using h0
        have hpFit : SpineFit ρ rb.paramAs ((pre.take rP).take spec.nP) :=
          spineFit_paramAs_of_pre pr hpreFit0
        have hfsFit0 := (hFbsLiftSpIff (pre.take rP) (by simp [rP, hpreLenAll]; omega)
          (i - rP) (Nat.le_of_lt hqLt) (pre.drop rP)).mp hsp.2
        have hwdF := (wellDenotedV_mkPisAV_elim (ctd.hSem ρ _ hpFit).1).1 (i - rP) _
          (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hqLt)) (pre.drop rP) hfsFit0
        have htakeSplit : pre.take rP = (pre.take rP).take spec.nP ++ (pre.take rP).drop spec.nP :=
          (List.take_append_drop spec.nP (pre.take rP)).symm
        have hdropLen : (pre.drop rP).length = i - rP := by simp [hpreLenAll]
        have hslotLen : ((pre.take rP).drop spec.nP).length = Δ := by simp [hpreLenAll, hrPEq]; omega
        have hpLen : ((pre.take rP).take spec.nP).length = spec.nP := by simp [hpreLenAll, hrPEq]; omega
        have h1 := wellDenotedV_liftN_consList_skip (V := V) (pre.drop rP) ((pre.take rP).drop spec.nP)
          (consList ((pre.take rP).take spec.nP) (consList rs ρ)) (ctd.fBs[i - rP]'(ctd.hfBsLen.symm ▸ hqLt)).2.2
        rw [hdropLen, hslotLen] at h1
        dsimp only
        rw [Nat.zero_add, consList_append, htakeSplit, consList_append, h1,
          ← consList_append ((pre.take rP).take spec.nP) (pre.drop rP)]
        rw [← consList_append ((pre.take rP).take spec.nP) (pre.drop rP)] at hwdF
        have hbv := hFbsBv (i - rP) _ (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hqLt))
        exact (wellDenotedV_congr_bvarsBelow (by simpa [hpLen, hdropLen] using hbv)).mpr hwdF
  · -- `lhs` and `rhs` `WellDenotedV`
    have hmapDs : ((pr.preBs.map fun (p : Nat × Nat × AnnotTerm) => (0, 0, p.2.2)) ++
        (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2))).map
          (fun p : Nat × Nat × AnnotTerm => p.2.2) =
        pr.preBs.map (·.2.2) ++
          (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).map
            (fun p : Nat × Nat × AnnotTerm => p.2.2) := by
      rw [List.map_append, List.map_map]; rfl
    rw [hmapDs] at hall
    have hallLen : allVs.length = rP + nF := by
      rw [hall.length_eq, List.length_append, List.length_map, List.length_map, List.length_map,
        List.length_zipIdx, ctd.hfBsLen]
    let preVals := allVs.take rP
    let fs := allVs.drop rP
    have hallSplit : allVs = preVals ++ fs := (List.take_append_drop rP allVs).symm
    have hpreLen : preVals.length = rP := by simp [preVals, hallLen]
    have hfsLen : fs.length = nF := by simp [fs, hallLen]
    rw [hallSplit] at hall ⊢
    have hspSplit := (spineFit_append_iff (by simp [hpreLen, rP])).mp hall
    have hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals := by
      have h0 := (hPreSpIff rP (Nat.le_refl _) preVals).mp (by simpa [rP] using hspSplit.1)
      simpa [rP] using h0
    have hpFit : SpineFit ρ rb.paramAs (preVals.take spec.nP) := spineFit_paramAs_of_pre pr hpreFit
    have hFsFit : SpineFit (consList (preVals.take spec.nP) ρ) (ctd.fBs.map (·.2.2)) fs := by
      have hTakeNFFbs : ctd.fBs.take nF = ctd.fBs := List.take_of_length_le (by rw [ctd.hfBsLen]; exact Nat.le_refl _)
      have hTakeNFZip : (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).take nF =
          ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2) :=
        List.take_of_length_le (by simp [ctd.hfBsLen]; exact Nat.le_refl _)
      have h0 := (hFbsLiftSpIff preVals hpreLen nF (Nat.le_refl _) fs).mp (hTakeNFZip.symm ▸ hspSplit.2)
      exact hTakeNFFbs ▸ h0
    let pVals := preVals.take spec.nP
    let slotVs := preVals.drop spec.nP
    let σB := consList pVals ρ
    let σAll := consList fs (consList preVals (consList rs ρ))
    have hpreSplit : preVals = pVals ++ slotVs := (List.take_append_drop spec.nP preVals).symm
    have hpLen : pVals.length = spec.nP := by simp [pVals, hpreLen, hrPEq]
    have hslotLen : slotVs.length = Δ := by simp [slotVs, hpreLen, hrPEq]
    rw [consList_append]
    -- Shared facts on `preVars` and `fVars`
    have hPreVarsVal : ((List.range rP).map fun i => AnnotTerm.bvar (rP + nF - 1 - i)).map (interp V σAll) =
        preVals := by
      apply List.ext_getElem (by simp [hpreLen])
      intro k h1 h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
      dsimp only [σAll]
      rw [consList_get_ge _ _ _ (by omega), hfsLen,
        show rP + nF - 1 - k - nF = preVals.length - 1 - k by omega, consList_getElem]
    have hFVarsVal : ((List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i)).map (interp V σAll) = fs := by
      apply List.ext_getElem (by simp [hfsLen])
      intro k h1 h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
      dsimp only [σAll]; rw [← hfsLen, consList_getElem]
    -- `resIdxAs` values and `WellDenotedV`
    have hResLeafWd := (wellDenotedV_mkPisAV_elim (ctd.hSem ρ pVals hpFit).1).2.1 fs hFsFit
    have hResIdxWd : ∀ a ∈ ctd.resIdxAs.map (·.liftN Δ nF), WellDenotedV V σAll a := by
      intro a ha
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp ha
      have h0 := (wellDenotedV_mkAppN_inv hResLeafWd).2 r0 (List.mem_append_right _ hr0)
      dsimp only [σAll]
      have h1 := wellDenotedV_liftN_consList_skip (V := V) fs slotVs (consList pVals (consList rs ρ)) r0
      rw [hfsLen, hslotLen] at h1
      rw [hpreSplit, consList_append, h1, ← consList_append pVals fs]
      rw [← consList_append pVals fs] at h0
      exact (wellDenotedV_congr_bvarsBelow (by simpa [hpLen, hfsLen] using hResIdxBv r0 hr0)).mpr h0
    have hResIdxVal : (ctd.resIdxAs.map (·.liftN Δ nF)).map (interp V σAll) =
        ctd.resIdxAs.map (interp V (consList fs σB)) := by
      rw [List.map_map]
      apply List.map_congr_left; intro r0 hr0
      simp only [Function.comp_apply, σAll]
      have h1 := interp_liftN_consList_skip fs slotVs (consList pVals (consList rs ρ)) r0
      rw [hfsLen, hslotLen] at h1
      rw [hpreSplit, consList_append, h1, ← consList_append pVals fs, ← consList_append pVals fs]
      exact interp_congr_bvarsBelow (by simpa [hpLen, hfsLen] using hResIdxBv r0 hr0)
    -- `ctorApp` `WellDenotedV` and value
    have hpFitRs : SpineFit (consList rs ρ) rb.paramAs pVals := by
      have go : ∀ (k : Nat) (hk : k ≤ spec.nP) (xs : List V),
          SpineFit ρ (rb.paramAs.take k) xs → SpineFit (consList rs ρ) (rb.paramAs.take k) xs := by
        intro k hk xs hsp
        induction k generalizing xs with
        | zero => cases xs <;> simp [SpineFit] at hsp ⊢
        | succ k ih =>
          have hkLt : k < spec.nP := by omega
          have htk : rb.paramAs.take (k + 1) = rb.paramAs.take k ++ [rb.paramAs[k]'(rb.hParamAsLen.symm ▸ hkLt)] :=
            List.take_succ_eq_append_getElem (rb.hParamAsLen.symm ▸ hkLt)
          rw [htk] at hsp ⊢
          have hlen : xs.length = k + 1 := by
            have := hsp.length_eq; simp only [List.length_append, List.length_take, List.length_singleton] at this
            have := rb.hParamAsLen; omega
          have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
            rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
          rw [hxsplit] at hsp ⊢
          have hsp' := (spineFit_append_iff (by simp [rb.hParamAsLen, hlen]; omega)).mp hsp
          refine (spineFit_append_iff (by simp [rb.hParamAsLen, hlen]; omega)).mpr ⟨ih (by omega) _ hsp'.1, ?_⟩
          have hfvGet : w.g.params[k]? = some (w.g.params[k]'(h.g_params_len.symm ▸ hkLt)) :=
            List.getElem?_eq_getElem (h.g_params_len.symm ▸ hkLt)
          have hparF := rb.hParamsFvs k _ _ hfvGet (List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hkLt))
          have hbv := denoteMeta_bvarsBelow m hparF.2.1 hparF.2.2.1 hparF.2.2.2.2.1
          have hEq : interp V (consList (xs.take k) (consList rs ρ)) (rb.paramAs[k]'(rb.hParamAsLen.symm ▸ hkLt)) =
              interp V (consList (xs.take k) ρ) (rb.paramAs[k]'(rb.hParamAsLen.symm ▸ hkLt)) :=
            interp_congr_bvarsBelow (by simpa [hlen] using hbv)
          simpa [SpineFit, hEq] using hsp'.2
      have hTakePar : rb.paramAs.take spec.nP = rb.paramAs :=
        List.take_of_length_le (by rw [rb.hParamAsLen]; exact Nat.le_refl _)
      exact hTakePar ▸ go spec.nP (Nat.le_refl _) pVals (hTakePar.symm ▸ hpFit)
    have hFsFitRs : SpineFit (consList pVals (consList rs ρ)) (ctd.fBs.map (·.2.2)) fs := by
      have go : ∀ (k : Nat) (hk : k ≤ nF) (xs : List V),
          SpineFit (consList pVals ρ) ((ctd.fBs.take k).map (·.2.2)) xs →
          SpineFit (consList pVals (consList rs ρ)) ((ctd.fBs.take k).map (·.2.2)) xs := by
        intro k hk xs hsp
        induction k generalizing xs with
        | zero => cases xs <;> simp [SpineFit] at hsp ⊢
        | succ k ih =>
          have hkLt : k < nF := by omega
          have htk : (ctd.fBs.take (k + 1)).map (·.2.2) =
              (ctd.fBs.take k).map (·.2.2) ++ [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2] := by
            rw [List.take_succ_eq_append_getElem (ctd.hfBsLen.symm ▸ hkLt), List.map_append, List.map_singleton]
          rw [htk] at hsp ⊢
          have hlen : xs.length = k + 1 := by
            have := hsp.length_eq; simp only [List.length_append, List.length_map, List.length_take,
              List.length_singleton] at this
            have := ctd.hfBsLen; omega
          have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
            rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
          rw [hxsplit] at hsp ⊢
          have hsp' := (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mp hsp
          refine (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mpr ⟨ih (by omega) _ hsp'.1, ?_⟩
          have hbv := hFbsBv k _ (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hkLt))
          have hEq : interp V (consList (xs.take k) (consList pVals (consList rs ρ)))
                (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2 =
              interp V (consList (xs.take k) (consList pVals ρ))
                (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2 := by
            rw [← consList_append pVals (xs.take k), ← consList_append pVals (xs.take k)]
            exact interp_congr_bvarsBelow (by simpa [hpLen, hlen] using hbv)
          simpa [SpineFit, hEq] using hsp'.2
      have hTakeFs : ctd.fBs.take nF = ctd.fBs := List.take_of_length_le (by rw [ctd.hfBsLen]; exact Nat.le_refl _)
      exact hTakeFs ▸ go nF (Nat.le_refl _) fs (hTakeFs.symm ▸ hFsFit)
    have hσAllExtra : σAll = consList (slotVs ++ fs) (consList pVals (consList rs ρ)) := by
      dsimp only [σAll]; rw [hpreSplit, consList_append, consList_append]
    have hExtraLen : (slotVs ++ fs).length = Δ + nF := by simp [hslotLen, hfsLen]
    have hBvarWd : ∀ (τ : Nat → V) (k : Nat), WellDenotedV V τ (.bvar k) :=
      fun _ _ => ⟨by rw [WellDenoted_bvar]; trivial, by rw [AnnotValid_bvar]; trivial⟩
    have hCtorApp := ctor_app_wd_of_ctorDatum u h φ rb cd ctd (pr.hCtorsLen c hc ▸ hj)
      (fArgs := (List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i))
      hpFitRs hFsFitRs (by rw [List.length_map, List.length_range])
      (fun a ha => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
        exact hBvarWd _ _)
      (by rw [← hσAllExtra]; exact hFVarsVal)
    rw [← hσAllExtra, hExtraLen] at hCtorApp
    have hSemFs := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
    have hisFitC : SpineFit σB (cd.idxBs.map (·.2.2)) (ctd.resIdxAs.map (interp V (consList fs σB))) :=
      ((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemFs.2.1
    have hMajMemC : cd.D.inj ψ cd.mc j fs ∈ˢ
        (blockAlgebra u h φ rb pr ρ preVals).major ⟨c, hc⟩
          (ctd.resIdxAs.map (interp V (consList fs σB))) :=
      ctor_inj_mem_carrier ctd hpFit hFsFit
    refine ⟨?_, ?_⟩
    · -- `lhs` `WellDenotedV`
      have hRcVal : interp V σAll (.bvar (rP + nF + (Kr - 1 - c))) = rs.getD c pt := by
        rw [interp_bvar]
        dsimp only [σAll]
        rw [consList_get_ge _ _ _ (by omega), hfsLen,
          consList_get_ge _ _ _ (by omega), hpreLen,
          show rP + nF + (Kr - 1 - c) - nF - rP = rs.length - 1 - c by omega,
          consList_getElem _ _ _ (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact (recApp_wd_and_mem pr hc hpreFit hisFitC (hBvarWd _ _)
        (hRcVal.symm ▸ hrsMem c hc)
        (fun a ha => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
        hPreVarsVal hResIdxWd hResIdxVal hCtorApp.1 (hCtorApp.2.symm ▸ hMajMemC)).1
    · -- `rhs` `WellDenotedV`
      let A := blockAlgebra u h φ rb pr ρ preVals
      obtain ⟨minA, hminGet, hminSem⟩ := pr.hMinSlot c hc j hj
      have hsLt : s < Δ := (pr.hMinSlotOf c hc j hj).1
      have hidxLt : spec.nP + s < pr.preBs.length := by rw [pr.hPreLenEq]; omega
      have hTakeFit : SpineFit ρ ((pr.preBs.take (spec.nP + s)).map (·.2.2)) (preVals.take (spec.nP + s)) := by
        have h0 := spineFit_take (i := spec.nP + s) hpreFit (by rw [List.length_map]; exact Nat.le_of_lt hidxLt)
        rwa [← List.map_take] at h0
      have hminMem : preVals[spec.nP + s]'(by omega) ∈ˢ
          interp V (consList (preVals.take (spec.nP + s)) ρ) minA := by
        have h0 := spineFit_getElem hpreFit (spec.nP + s) (by omega)
          (by rw [List.length_map]; exact hidxLt)
        have hget : pr.preBs[spec.nP + s] =
            (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), minA) :=
          Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans hminGet)
        simpa only [List.getElem_map, hget] using h0
      rw [(hminSem ρ (preVals.take (spec.nP + s)) hTakeFit).2] at hminMem
      have hpTakeEq : (preVals.take (spec.nP + s)).take spec.nP = pVals := by
        simp only [pVals, List.take_take, Nat.min_eq_left (Nat.le_add_right spec.nP s)]
      have hSlotEqOf : ∀ m0 : Nat, m0 < s →
          ((preVals.take (spec.nP + s)).drop spec.nP).getD m0 pt = slotVs.getD m0 pt := by
        intro m0 hm0
        have hm0' : spec.nP + m0 < spec.nP + s := by omega
        simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, hm0', ↓reduceIte]
      rw [hpTakeEq] at hminMem
      have hMinBvar : interp V σAll (.bvar (rP + nF - 1 - (spec.nP + s))) = preVals[spec.nP + s]'(by omega) := by
        rw [interp_bvar]
        dsimp only [σAll]
        rw [consList_get_ge _ _ _ (by omega), hfsLen,
          show rP + nF - 1 - (spec.nP + s) - nF = preVals.length - 1 - (spec.nP + s) by omega,
          consList_getElem]
      have hZeroFs : ℓ = 0 → ∀ bs, FitsS (teleOfFields σB (ctd.fBs.map (·.2.2))) bs →
          (((List.range nF).filterMap fun i =>
              match ctd.x.kinds.getD i .ordinary with
              | .recursive t tele => some (i, t, tele)
              | .ordinary => none).map fun (i, t, tl) =>
            if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (.recursive t tl) then
              let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
              let cdT := pr.cdOf t hRec.2.1
              let motT := ((preVals.take (spec.nP + s)).drop spec.nP).getD cdT.mSlot pt
              piTeleR ℓ (teleOfFields (consList (bs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                appList motT (rfs.idxAs0.map (interp V (consList xs (consList (bs.take i) σB))) ++
                  [appList (bs.getD i pt) xs])
            else pt).foldr (fun A acc => piR ℓ A fun _ => acc)
            (appList (((preVals.take (spec.nP + s)).drop spec.nP).getD cd.mSlot pt)
              (ctd.resIdxAs.map (interp V (consList bs σB)) ++ [cd.D.inj ψ cd.mc j bs])) ∈ˢ (univZero : V) := by
        intro h0 bs hbs
        rw [h0]
        refine foldr_piR_zero_mem_univZero ?_
        rw [hSlotEqOf cd.mSlot (pr.hMinSlotOf c hc j hj).2.2.1]
        have hbsFit := (fitsS_teleOfFields (V := V) (ρ := σB)).mp hbs
        have hSemBs := (ctd.hSem ρ pVals hpFit).2.2.2.1 bs hbsFit
        have hMajBs : cd.D.inj ψ cd.mc j bs ∈ˢ A.major ⟨c, hc⟩
            (ctd.resIdxAs.map (interp V (consList bs σB))) :=
          ctor_inj_mem_carrier ctd hpFit hbsFit
        have hResU := blockAlgebra_result_mem_univ u h φ rb pr ρ preVals hpreFit
          ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList bs σB)), cd.D.inj ψ cd.mc j bs⟩
          (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr (((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemBs.2.1))
            hMajBs)
        change appList (slotVs.getD cd.mSlot pt) _ ∈ˢ (univ ℓ : V) at hResU
        rwa [h0, univ_zero] at hResU
      have hAfterF := wellDenotedV_mkAppN_of_piTeleR (f := .bvar (rP + nF - 1 - (spec.nP + s)))
        (args := (List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i))
        (hBvarWd _ _) (hMinBvar.symm ▸ hminMem)
        (fun a ha => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
        (by rw [hFVarsVal]; exact (fitsS_teleOfFields (V := V) (ρ := σB)).mpr hFsFit)
        hZeroFs
      rw [hFVarsVal] at hAfterF
      -- Prove each `ihL` is `WellDenotedV` AND inhabits `recTys[l]`
      let recs := (List.range nF).filterMap fun i =>
        match ctd.x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      have hIhOk : ∀ (p : Nat × Nat × Nat), p ∈ recs →
          let i := p.1; let t := p.2.1; let tl := p.2.2
          let ihL : AnnotTerm :=
            if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
              let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
              mkLamsAV
                (rfs.xBs0.zipIdx.map fun q =>
                  (bit, (q.1.2.2.liftN Δ (i + q.2)).liftN (nF - i) q.2))
                (AnnotTerm.mkAppN (.bvar (rP + nF + tl + (Kr - 1 - t)))
                  ((List.range rP).map (fun k => AnnotTerm.bvar (rP + nF + tl - 1 - k)) ++
                    rfs.idxAs0.map (fun a => (a.liftN Δ (i + tl)).liftN (nF - i) tl) ++
                    [AnnotTerm.mkAppN (.bvar (nF - 1 - i + tl))
                      ((List.range tl).map fun k => AnnotTerm.bvar (tl - 1 - k))]))
            else .sort 0
          let recTy : V :=
            if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
              let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
              let cdT := pr.cdOf t hRec.2.1
              let motT := ((preVals.take (spec.nP + s)).drop spec.nP).getD cdT.mSlot pt
              piTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                appList motT (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                  [appList (fs.getD i pt) xs])
            else pt
          WellDenotedV V σAll ihL ∧ interp V σAll ihL ∈ˢ recTy := by
        intro ⟨i, t, tl⟩ hpMem
        obtain ⟨i', hi'Mem, hi'Some⟩ := List.mem_filterMap.mp hpMem
        have hi' : i' < nF := List.mem_range.mp hi'Mem
        cases hkd : ctd.x.kinds.getD i' .ordinary with
        | ordinary => rw [hkd] at hi'Some; exact nomatch hi'Some
        | recursive t' tl' =>
          simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hi'Some
          obtain ⟨hiEq, htEq, htlEq⟩ := hi'Some
          subst hiEq; subst htEq; subst htlEq
          have hok := ctorRecFieldsOk ctd hi' hkd
          have hRec : i' < nF ∧ t' < Kr ∧ ctd.x.kinds[i']? = some (.recursive t' tl') := ⟨hi', hok.2, hok.1⟩
          dsimp only
          rw [dif_pos hRec, dif_pos hRec]
          let rfs := pr.rfsOf c hc j hj i' t' tl' hi' hok.2 hok.1
          let cdT := pr.cdOf t' hok.2
          have hFsTakeFit : SpineFit σB ((ctd.fBs.take i').map (·.2.2)) (fs.take i') := by
            have h0 := spineFit_take (i := i') hFsFit (by rw [List.length_map, ctd.hfBsLen]; omega)
            rwa [← List.map_take] at h0
          obtain ⟨hXbv, hIdxBv⟩ := recFieldSem_bvarsBelow rfs hi' hok.1
          obtain ⟨hTargWd, hTargEq⟩ := rfs.hFieldSem ρ pVals hpFit (fs.take i') hFsTakeFit
          have hMotT : ((preVals.take (spec.nP + s)).drop spec.nP).getD cdT.mSlot pt =
              A.motive ⟨t', hok.2⟩ :=
            hSlotEqOf cdT.mSlot ((pr.hMinSlotOf c hc j hj).2.2.2 i' t' tl' hok.1 hok.2)
          let dsLam : List (Nat × AnnotTerm) :=
            rfs.xBs0.zipIdx.map fun q => (bit, (q.1.2.2.liftN Δ (i' + q.2)).liftN (nF - i') q.2)
          have hXSpIff : ∀ (k : Nat) (hk : k ≤ tl') (xsPre : List V),
              SpineFit σAll ((dsLam.take k).map (·.2)) xsPre ↔
                SpineFit (consList (fs.take i') σB) ((rfs.xBs0.take k).map (·.2.2)) xsPre := by
            intro k hk xsPre
            induction k generalizing xsPre with
            | zero => cases xsPre <;> simp [SpineFit]
            | succ k ih =>
              have hkLt : k < tl' := by omega
              have htk1 : (dsLam.take (k + 1)).map (·.2) =
                  (dsLam.take k).map (·.2) ++
                    [((rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2.liftN Δ (i' + k)).liftN (nF - i') k] := by
                rw [List.take_succ_eq_append_getElem (by simp [dsLam, rfs.hxBsLen]; exact hkLt),
                  List.map_append, List.map_singleton]
                simp [dsLam]
              have htk2 : (rfs.xBs0.take (k + 1)).map (·.2.2) =
                  (rfs.xBs0.take k).map (·.2.2) ++ [(rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2] := by
                rw [List.take_succ_eq_append_getElem (rfs.hxBsLen.symm ▸ hkLt), List.map_append, List.map_singleton]
              rw [htk1, htk2]
              have hIntEq : ∀ (ys : List V), ys.length = k →
                  interp V (consList ys σAll)
                    (((rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2.liftN Δ (i' + k)).liftN (nF - i') k) =
                  interp V (consList ys (consList (fs.take i') σB))
                    (rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2 := fun ys hys => by
                dsimp only [σAll]; rw [hpreSplit]
                exact interp_liftN_recField_eq hys hfsLen hslotLen hpLen (Nat.le_of_lt hi')
                  (hXbv k _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hkLt)))
              constructor
              · intro hsp
                have hlen : xsPre.length = k + 1 := by
                  have h0 := hsp.length_eq
                  simp only [dsLam, List.length_append, List.length_map, List.length_take,
                    List.length_zipIdx, List.length_singleton, rfs.hxBsLen] at h0
                  omega
                have hxsplit : xsPre = xsPre.take k ++ [xsPre[k]'(by omega)] := by
                  rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
                rw [hxsplit] at hsp ⊢
                have hsp' := (spineFit_append_iff (by simp [dsLam, rfs.hxBsLen, hlen]; omega)).mp hsp
                refine (spineFit_append_iff (by simp [rfs.hxBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
                have hEq := hIntEq (xsPre.take k) (by simp [hlen])
                simpa [SpineFit, hEq] using hsp'.2
              · intro hsp
                have hlen : xsPre.length = k + 1 := by
                  have h0 := hsp.length_eq
                  simp only [List.length_append, List.length_map, List.length_take,
                    List.length_singleton, rfs.hxBsLen] at h0
                  omega
                have hxsplit : xsPre = xsPre.take k ++ [xsPre[k]'(by omega)] := by
                  rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
                rw [hxsplit] at hsp ⊢
                have hsp' := (spineFit_append_iff (by simp [rfs.hxBsLen, hlen]; omega)).mp hsp
                refine (spineFit_append_iff (by simp [dsLam, rfs.hxBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
                have hEq := hIntEq (xsPre.take k) (by simp [hlen])
                simpa [SpineFit, hEq] using hsp'.2
          have hTakeDsLam : dsLam.take tl' = dsLam :=
            List.take_of_length_le (by simp [dsLam, rfs.hxBsLen])
          have hTakeXBs0 : rfs.xBs0.take tl' = rfs.xBs0 :=
            List.take_of_length_le (by rw [rfs.hxBsLen]; exact Nat.le_refl _)
          let B_ih : List V → V := fun xs =>
            A.result ⟨⟨t', hok.2⟩, rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))),
              appList (fs.getD i' pt) xs⟩
          have hLam := wellDenotedV_mkLamsAV (ds := dsLam) (ρ := σAll) (B := B_ih)
            (fun q p hp xsPre hxsPre => by
              simp only [dsLam, List.getElem?_map] at hp
              cases hz : rfs.xBs0.zipIdx[q]? with
              | none => rw [hz] at hp; exact nomatch hp
              | some pz =>
                rw [hz, Option.map_some, Option.some.injEq] at hp
                subst hp
                have hqLt : q < tl' := by
                  have := (List.getElem?_eq_some_iff.mp hz).1; simp [rfs.hxBsLen] at this; exact this
                rw [List.getElem?_eq_getElem (by simp [rfs.hxBsLen]; exact hqLt), List.getElem_zipIdx,
                  Option.some.injEq] at hz
                subst hz
                have hxsPre0 := (hXSpIff q (Nat.le_of_lt hqLt) xsPre).mp hxsPre
                have hxsLen : xsPre.length = q := by
                  rw [hxsPre0.length_eq, List.length_map, List.length_take, rfs.hxBsLen]; omega
                have hwd0 := (wellDenotedV_mkPisAV_elim hTargWd).1 q _
                  (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hqLt)) xsPre hxsPre0
                simp only [Nat.zero_add]
                dsimp only [σAll]; rw [hpreSplit]
                exact (wdV_liftN_recField_iff hxsLen hfsLen hslotLen hpLen (Nat.le_of_lt hi')
                  (hXbv q _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hqLt)))).mpr hwd0)
            (fun xs hxs => by
              have hxs0 : SpineFit (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2)) xs := by
                have h0 := (hXSpIff tl' (Nat.le_refl _) xs).mp (hTakeDsLam.symm ▸ hxs)
                exact hTakeXBs0 ▸ h0
              have hxsLen : xs.length = tl' := by rw [hxs0.length_eq, List.length_map, rfs.hxBsLen]
              have hRecFit := recFieldSem_idx_fit rfs hi' hpFit hFsTakeFit hxs0
              have hi'Fbs : i' < ctd.fBs.length := by rw [ctd.hfBsLen]; exact hi'
              have hfiMem : fs.getD i' pt ∈ˢ interp V (consList (fs.take i') σB) (ctd.fBs.getD i' default).2.2 := by
                have h0 := spineFit_getElem hFsFit i' (hfsLen ▸ hi') (by rw [List.length_map]; exact hi'Fbs)
                rw [List.getElem_map] at h0
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hfsLen ▸ hi'),
                  List.getElem?_eq_getElem hi'Fbs] using h0
              have hfiMemTarg : fs.getD i' pt ∈ˢ interp V (consList (fs.take i') σB)
                  (mkPisAV rfs.xBs0 (AnnotTerm.mkAppN (m.acval cdT.ci.ind
                      (Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls))
                    (cdT.dsAs.map (·.liftN (i' + tl') 0) ++ rfs.idxAs0))) := hTargEq ▸ hfiMem
              let σX := consList xs σAll
              have hfiBvar : interp V σX (.bvar (nF - 1 - i' + tl')) = fs.getD i' pt := by
                rw [interp_bvar]
                dsimp only [σX, σAll]
                rw [consList_get_ge _ _ _ (by omega), hxsLen,
                  show nF - 1 - i' + tl' - tl' = fs.length - 1 - i' by omega,
                  consList_getElem _ _ _ (hfsLen ▸ hi'),
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hfsLen ▸ hi'), Option.getD_some]
              have hXVarsVal : ((List.range tl').map fun k => AnnotTerm.bvar (tl' - 1 - k)).map (interp V σX) = xs := by
                apply List.ext_getElem (by simp [hxsLen])
                intro k h1 h2
                rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
                dsimp only [σX]; rw [← hxsLen, consList_getElem]
              have hMajWd : WellDenotedV V σX
                  (AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                    ((List.range tl').map fun k => AnnotTerm.bvar (tl' - 1 - k))) :=
                (wellDenotedV_mkAppN_of_mkPisAV_gen (by simp [rfs.hxBsLen]) hTargWd (hBvarWd _ _)
                  (hfiBvar.symm ▸ hfiMemTarg)
                  (fun a ha => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
                  (by rw [hXVarsVal]; exact hxs0)).1
              have hMajVal : interp V σX
                  (AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                    ((List.range tl').map fun k => AnnotTerm.bvar (tl' - 1 - k))) =
                  appList (fs.getD i' pt) xs := by
                rw [interp_mkAppN, hfiBvar, ← List.foldl_map, hXVarsVal]; rfl
              have hRtVal : interp V σX (.bvar (rP + nF + tl' + (Kr - 1 - t'))) = rs.getD t' pt := by
                rw [interp_bvar]
                dsimp only [σX, σAll]
                rw [consList_get_ge _ _ _ (by omega), hxsLen,
                  consList_get_ge _ _ _ (by omega), hfsLen,
                  consList_get_ge _ _ _ (by omega), hpreLen,
                  show rP + nF + tl' + (Kr - 1 - t') - tl' - nF - rP = rs.length - 1 - t' by omega,
                  consList_getElem _ _ _ (by omega),
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              have hPreVarsX : ((List.range rP).map fun k => AnnotTerm.bvar (rP + nF + tl' - 1 - k)).map (interp V σX) =
                  preVals := by
                apply List.ext_getElem (by simp [hpreLen])
                intro k h1 h2
                rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
                dsimp only [σX, σAll]
                rw [consList_get_ge _ _ _ (by omega), hxsLen,
                  consList_get_ge _ _ _ (by omega), hfsLen,
                  show rP + nF + tl' - 1 - k - tl' - nF = preVals.length - 1 - k by omega, consList_getElem]
              have hIdxLeafWd := (wellDenotedV_mkPisAV_elim hTargWd).2.1 xs hxs0
              have hIdxXWd : ∀ a ∈ rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl'),
                  WellDenotedV V σX a := by
                intro a ha
                obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
                have h0 := (wellDenotedV_mkAppN_inv hIdxLeafWd).2 a0 (List.mem_append_right _ ha0)
                dsimp only [σX, σAll]; rw [hpreSplit]
                exact (wdV_liftN_recField_iff hxsLen hfsLen hslotLen hpLen (Nat.le_of_lt hi')
                  (hIdxBv a0 ha0)).mpr h0
              have hIdxXVal : (rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl')).map (interp V σX) =
                  rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))) := by
                rw [List.map_map]; apply List.map_congr_left; intro a0 ha0
                simp only [Function.comp_apply, σX, σAll]; rw [hpreSplit]
                exact interp_liftN_recField_eq hxsLen hfsLen hslotLen hpLen (Nat.le_of_lt hi') (hIdxBv a0 ha0)
              have hCall := recApp_wd_and_mem pr hok.2 hpreFit hRecFit.1 (hBvarWd _ _)
                (hRtVal.symm ▸ hrsMem t' hok.2)
                (fun a ha => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
                hPreVarsX hIdxXWd hIdxXVal hMajWd (hMajVal.symm ▸ hRecFit.2 _ hfiMem)
              exact ⟨hCall.1, by simpa only [hMajVal, B_ih] using hCall.2⟩)
            (fun q p hp hp0 => by
              refine ⟨fun b hb => ?_, fun xs hxs => ?_⟩
              · have hmem : b ∈ dsLam := List.mem_of_mem_drop hb
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
                have hpMemDs : p ∈ dsLam := List.mem_of_getElem? hp
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpMemDs
                exact hp0
              · have hpMemDs : p ∈ dsLam := List.mem_of_getElem? hp
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpMemDs
                have hℓ0 : ℓ = 0 := hbitIff.mp hp0
                have hxs0 : SpineFit (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2)) xs := by
                  have h0 := (hXSpIff tl' (Nat.le_refl _) xs).mp (hTakeDsLam.symm ▸ hxs)
                  exact hTakeXBs0 ▸ h0
                have hRecFit := recFieldSem_idx_fit rfs hi' hpFit hFsTakeFit hxs0
                have hi'Fbs : i' < ctd.fBs.length := by rw [ctd.hfBsLen]; exact hi'
                have hfiMem : fs.getD i' pt ∈ˢ interp V (consList (fs.take i') σB) (ctd.fBs.getD i' default).2.2 := by
                  have h0 := spineFit_getElem hFsFit i' (hfsLen ▸ hi') (by rw [List.length_map]; exact hi'Fbs)
                  rw [List.getElem_map] at h0
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hfsLen ▸ hi'),
                    List.getElem?_eq_getElem hi'Fbs] using h0
                have hResU := blockAlgebra_result_mem_univ u h φ rb pr ρ preVals hpreFit
                  ⟨⟨t', hok.2⟩, rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))),
                    appList (fs.getD i' pt) xs⟩
                  (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hRecFit.1) (hRecFit.2 _ hfiMem))
                change B_ih xs ∈ˢ (univ ℓ : V) at hResU
                rwa [hℓ0, univ_zero] at hResU)
          refine ⟨hLam.1, ?_⟩
          have hPiEq : piRTele σAll dsLam B_ih =
              piTeleR ℓ (teleOfFields (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2))) B_ih := by
            rw [piRTele_eq_piTeleR (ℓ := ℓ) (fun d hd => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
            have hTeleEq : ∀ (k : Nat) (hk : k ≤ tl') (pre : List V),
                pre.length = k →
                piTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
                  (fun rest => B_ih (pre ++ rest)) =
                piTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB))
                  ((rfs.xBs0.drop k).map (·.2.2))) (fun rest => B_ih (pre ++ rest)) := by
              intro k hk
              have : ∀ (m0 : Nat), m0 = tl' - k → ∀ (pre : List V), pre.length = k →
                  piTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
                    (fun rest => B_ih (pre ++ rest)) =
                  piTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB))
                    ((rfs.xBs0.drop k).map (·.2.2))) (fun rest => B_ih (pre ++ rest)) := by
                intro m0
                induction m0 generalizing k with
                | zero =>
                  intro hm0 pre _
                  have hge1 : dsLam.length ≤ k := by simp [dsLam, rfs.hxBsLen]; omega
                  have hge2 : rfs.xBs0.length ≤ k := by rw [rfs.hxBsLen]; omega
                  rw [List.drop_of_length_le hge1, List.drop_of_length_le hge2, List.map_nil, List.map_nil]
                  rfl
                | succ m0 ih =>
                  intro hm0 pre hpreL
                  have hkLt : k < tl' := by omega
                  have hd1 : dsLam.drop k = dsLam[k]'(by simp [dsLam, rfs.hxBsLen]; exact hkLt) :: dsLam.drop (k + 1) :=
                    List.drop_eq_getElem_cons (by simp [dsLam, rfs.hxBsLen]; exact hkLt)
                  have hd2 : rfs.xBs0.drop k = rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt) :: rfs.xBs0.drop (k + 1) :=
                    List.drop_eq_getElem_cons (rfs.hxBsLen.symm ▸ hkLt)
                  rw [hd1, hd2, List.map_cons, List.map_cons]
                  simp only [teleOfFields, piTeleR_cons]
                  have hDomEq : interp V (consList pre σAll) (dsLam[k]'(by simp [dsLam, rfs.hxBsLen]; exact hkLt)).2 =
                      interp V (consList pre (consList (fs.take i') σB))
                        (rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2 := by
                    simp only [dsLam, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
                    dsimp only [σAll]; rw [hpreSplit]
                    exact interp_liftN_recField_eq hpreL hfsLen hslotLen hpLen (Nat.le_of_lt hi')
                      (hXbv k _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hkLt)))
                  rw [hDomEq]
                  refine piR_congr fun x _ => ?_
                  have ih1 := ih (k := k + 1) (by omega) (by omega) (pre ++ [x]) (by simp [hpreL])
                  simpa only [consList_append, consList_cons, consList_nil, List.append_assoc,
                    List.singleton_append] using ih1
              exact this (tl' - k) rfl
            have h0 := hTeleEq 0 (Nat.zero_le _) [] rfl
            simp only [List.drop, consList_nil, List.nil_append] at h0
            exact h0
          have hMem := hLam.2
          rw [hPiEq] at hMem
          dsimp only [B_ih, Algebra.result] at hMem
          rw [← hMotT] at hMem
          exact hMem
      let ihLams : List AnnotTerm := recs.map fun (i, t, tl) =>
        if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
          let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
          mkLamsAV
            (rfs.xBs0.zipIdx.map fun p =>
              (bit, (p.1.2.2.liftN Δ (i + p.2)).liftN (nF - i) p.2))
            (AnnotTerm.mkAppN (.bvar (rP + nF + tl + (Kr - 1 - t)))
              ((List.range rP).map (fun k => AnnotTerm.bvar (rP + nF + tl - 1 - k)) ++
                rfs.idxAs0.map (fun a => (a.liftN Δ (i + tl)).liftN (nF - i) tl) ++
                [AnnotTerm.mkAppN (.bvar (nF - 1 - i + tl))
                  ((List.range tl).map fun k => AnnotTerm.bvar (tl - 1 - k))]))
        else .sort 0
      have hFinal := wellDenotedV_mkAppN_of_foldr_piR (args := ihLams)
        (by simp only [ihLams, recs, List.length_map, List.getD_eq_getElem?_getD]) hAfterF.1 hAfterF.2
        (fun a ha => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          exact (hIhOk p hp).1)
        (fun l h1 h2 => by
          rw [List.getElem_map, List.getElem_map]
          exact (hIhOk _ (List.getElem_mem (by simpa [ihLams] using h1))).2)
        (fun h0 => by
          rw [hSlotEqOf cd.mSlot (pr.hMinSlotOf c hc j hj).2.2.1]
          have hResU := blockAlgebra_result_mem_univ u h φ rb pr ρ preVals hpreFit
            ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList fs σB)), cd.D.inj ψ cd.mc j fs⟩
            (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hisFitC) hMajMemC)
          change appList (slotVs.getD cd.mSlot pt) _ ∈ˢ (univ ℓ : V) at hResU
          rwa [h0, univ_zero] at hResU)
      have hAppAppend : ∀ (f : AnnotTerm) (xs ys : List AnnotTerm),
          AnnotTerm.mkAppN f (xs ++ ys) = AnnotTerm.mkAppN (AnnotTerm.mkAppN f xs) ys := by
        intro f xs ys; induction xs generalizing f with | nil => rfl | cons x xs ih => exact ih (.app f x)
      rw [hAppAppend]
      exact hFinal.1


/-- **The ZFC recursor leaf** for class `c < w.g.cls.length` at level valuation `φC`,
given `rb` and `pr`, built via `RecLeaf.blockRecAVI`. -/
noncomputable def blockRecLeafCore {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φC : LevelParam → Nat) (rb : RootBlockData u h φC)
    (pr : PrefixAndRecTyData u h φC rb) (c : Nat) : AnnotTerm :=
  blockRecAVI pr.sUniv w.g.cls.length
    (fun t => if ht : t < w.g.cls.length then pr.gtyAOf t ht else .sort 0)
    (blockRecEqs u h φC rb pr) c

/-- Every `blockRecLeafCore` is closed (`Term.Closed`). -/
theorem blockRecLeafCore_closed {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φC : LevelParam → Nat) (rb : RootBlockData u h φC)
    (pr : PrefixAndRecTyData u h φC rb) (c : Nat) :
    Term.Closed (blockRecLeafCore u h φC rb pr c).erase := by
  refine blockRecAVI_closed (fun t ht => ?_) (fun e he => ?_) c
  · simp only [ht, ↓reduceDIte]; exact (pr.hRecTy t ht).2.2.2.2.1
  · obtain ⟨c', hc', j', hj', rfl⟩ := mem_blockRecEqs_inv u h φC rb pr he
    exact blockRecEq_bvarsBelow u h φC rb pr c' hc' j' hj'

/-- **Core semantic facts of `blockRecLeafCore`**: parameterized by `rb`, `pr`, `hInd`. -/
theorem blockRecLeafCore_facts {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φC : LevelParam → Nat) (rb : RootBlockData u h φC)
    (pr : PrefixAndRecTyData u h φC rb) (hInd : BlockRecInd u h φC rb pr) (ρ : Nat → V) :
    let Kr := w.g.cls.length
    let ℓ := w.g.elim.eval φC
    (∀ c (hc : c < Kr),
      interp V ρ (blockRecLeafCore u h φC rb pr c) ∈ˢ interp V ρ (pr.gtyAOf c hc) ∧
      WellDenotedV V ρ (blockRecLeafCore u h φC rb pr c)) ∧
    (∀ c (hc : c < Kr) j (hj : j < (w.g.ctors.getD c []).length)
        (preVals fs : List V),
      let cd := pr.cdOf c hc
      let ctd := pr.ctdOf c hc j hj
      let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
      let pVals := preVals.take spec.nP
      let slotVs := preVals.drop spec.nP
      let σB := consList pVals ρ
      let s := pr.minSlotOf c hc j hj
      let recs := (List.range ctd.x.nF).filterMap fun i =>
        match ctd.x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      SpineFit ρ (pr.preBs.map (·.2.2)) preVals →
      SpineFit σB (ctd.fBs.map (·.2.2)) fs →
      appList (interp V ρ (blockRecLeafCore u h φC rb pr c))
        (preVals ++ ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) =
      appList (slotVs.getD s pt)
        (fs ++ recs.map fun (i, t, tl) =>
          if hRec : i < ctd.x.nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
            let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
            lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
              appList (interp V ρ (blockRecLeafCore u h φC rb pr t))
                (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                  [appList (fs.getD i pt) xs])
          else pt)) := by
  intro Kr ℓ
  classical
  let T : Nat → AnnotTerm := fun t => if ht : t < Kr then pr.gtyAOf t ht else .sort 0
  let eqs := blockRecEqs u h φC rb pr
  let bit := pwBit φC (Ix.Kernel.Level.zeronessOf w.g.elim)
  have hbitIff : bit = 0 ↔ ℓ = 0 := pwBit_zeronessOf φC w.g.elim
  let cand : Nat → V := fun t =>
    if ht : t < Kr then
      lamTeleR ℓ (teleOfFields ρ (pr.preBs.map (·.2.2))) fun preVals =>
        if hpre : SpineFit ρ (pr.preBs.map (·.2.2)) preVals then
          (blockAlgebra_sound_of u h φC rb pr hInd ρ preVals hpre).leaf ⟨t, ht⟩
        else pt
    else pt
  have hT : ∀ mm, mm < Kr → interp V ρ (T mm) ∈ˢ (univ pr.sUniv : V) ∧ WellDenotedV V ρ (T mm) := by
    intro mm hmm
    simp only [T, hmm, ↓reduceDIte]
    exact ⟨(pr.hRecTy mm hmm).2.2.2.2.2.2.1 ρ, (pr.hRecTy mm hmm).2.2.2.2.2.1 ρ⟩
  have heq : ∀ rs : List V, rs.length = Kr → (∀ mm, mm < Kr → rs.getD mm pt ∈ˢ interp V ρ (T mm)) →
      ∀ e ∈ eqs, interp V (consList rs ρ) e ∈ˢ (univZero : V) ∧ WellDenotedV V (consList rs ρ) e := by
    intro rs hrsLen hrsMem e he
    obtain ⟨c, hc, j, hj, rfl⟩ := mem_blockRecEqs_inv u h φC rb pr he
    exact blockRecEq_facts u h φC rb pr c hc j hj ρ rs hrsLen
      (fun t ht => by have h0 := hrsMem t ht; dsimp only [T] at h0; rwa [dif_pos ht] at h0)
  have hcand : ∀ mm, mm < Kr → cand mm ∈ˢ interp V ρ (T mm) := by
    intro mm hmm
    simp only [T, cand, hmm, ↓reduceDIte]
    rw [(pr.hRecTy mm hmm).2.2.2.2.2.2.2.1 ρ]
    refine lamTeleR_mem ℓ _ fun preVals hpre => ?_
    have hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals :=
      (fitsS_teleOfFields (V := V) (ρ := ρ)).mp hpre
    simp only [hpreFit, ↓reduceDIte]
    exact (blockAlgebra_sound_of u h φC rb pr hInd ρ preVals hpreFit).leaf_mem ⟨mm, hmm⟩
  -- Helper: unpack `interp V (consList rs ρ) (blockRecEq ...)` on fitting `(preVals, fs)` for ANY `rs`
  have hEqInterp : ∀ (rs : List V) (hrsLen : rs.length = Kr)
      (c : Nat) (hc : c < Kr) (j : Nat) (hj : j < (w.g.ctors.getD c []).length),
      let cd := pr.cdOf c hc
      let ctd := pr.ctdOf c hc j hj
      let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
      let s := pr.minSlotOf c hc j hj
      let recs := (List.range ctd.x.nF).filterMap fun i =>
        match ctd.x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      ((pt : V) ∈ˢ interp V (consList rs ρ) (blockRecEq u h φC rb pr c hc j hj)) ↔
      ∀ (preVals fs : List V),
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        SpineFit ρ (pr.preBs.map (·.2.2)) preVals →
        SpineFit σB (ctd.fBs.map (·.2.2)) fs →
        appList (rs.getD c pt)
          (preVals ++ ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) =
        appList (slotVs.getD s pt)
          (fs ++ recs.map fun (i, t, tl) =>
            if hRec : i < ctd.x.nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
              let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
              lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                appList (rs.getD t pt)
                  (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                    [appList (fs.getD i pt) xs])
            else pt) := by
    intro rs hrsLen c hc j hj cd ctd ψC s recs
    let rP := pr.preBs.length
    let Δ := w.g.slots.length
    let nF := ctd.x.nF
    have hrPEq : rP = spec.nP + Δ := pr.hPreLenEq
    have hsLt : s < Δ := (pr.hMinSlotOf c hc j hj).1
    have hPreBv : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), pr.preBs[i]? = some p →
        Term.bvarsBelow i p.2.2.erase := by
      have h0 := (pr.hRecTy c hc).2.2.2.2.1
      rw [pr.hGtyAShape c hc] at h0
      have h1 := (bvarsBelow_mkPisAV h0).1
      intro i p hp
      have hiLt : i < rP := (List.getElem?_eq_some_iff.mp hp).1
      simpa only [Nat.zero_add] using h1 i p (by
        rw [List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left hiLt]; exact hp)
    have hTyDBv : Term.bvarsBelow spec.nP (mkPisAV ctd.fBs (AnnotTerm.mkAppN
        (u.mp.base2.acval cd.ci.ind ψC) (ctd.resParAs ++ ctd.resIdxAs))).erase :=
      denoteMeta_bvarsBelow u.mp.base2 ctd.hTyDW ctd.hTyDLb ctd.hTyDDen
    have hFbsBv : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ctd.fBs[i]? = some p →
        Term.bvarsBelow (spec.nP + i) p.2.2.erase := (bvarsBelow_mkPisAV hTyDBv).1
    have hResIdxBv : ∀ a ∈ ctd.resIdxAs, Term.bvarsBelow (spec.nP + nF) a.erase := by
      have hbody := (bvarsBelow_mkPisAV hTyDBv).2
      rw [ctd.hfBsLen] at hbody
      intro a ha; exact (bvarsBelow_mkAppN_inv hbody).2 a (List.mem_append_right _ ha)
    have hSpIffAll : ∀ allVs : List V,
        SpineFit (consList rs ρ)
          (((pr.preBs.map fun (p : Nat × Nat × AnnotTerm) => (0, 0, p.2.2)) ++
            (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2))).map
              (fun p : Nat × Nat × AnnotTerm => p.2.2)) allVs ↔
        allVs.length = rP + nF ∧
        SpineFit ρ (pr.preBs.map (·.2.2)) (allVs.take rP) ∧
        SpineFit (consList ((allVs.take rP).take spec.nP) ρ) (ctd.fBs.map (·.2.2)) (allVs.drop rP) := by
      intro allVs
      have hmapDs : ((pr.preBs.map fun (p : Nat × Nat × AnnotTerm) => (0, 0, p.2.2)) ++
          (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2))).map
            (fun p : Nat × Nat × AnnotTerm => p.2.2) =
          pr.preBs.map (·.2.2) ++
            (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).map
              (fun p : Nat × Nat × AnnotTerm => p.2.2) := by
        rw [List.map_append, List.map_map]; rfl
      rw [hmapDs]
      have hPreIff : ∀ (k : Nat) (hk : k ≤ rP) (xs : List V),
          SpineFit (consList rs ρ) ((pr.preBs.take k).map (·.2.2)) xs ↔
            SpineFit ρ ((pr.preBs.take k).map (·.2.2)) xs := by
        intro k hk xs
        induction k generalizing xs with
        | zero => cases xs <;> simp [SpineFit]
        | succ k ih =>
          have hkLt : k < rP := by omega
          have htk : pr.preBs.take (k + 1) = pr.preBs.take k ++ [pr.preBs[k]] :=
            List.take_succ_eq_append_getElem hkLt
          rw [htk, List.map_append, List.map_singleton]
          constructor
          · intro hsp
            have hlen : xs.length = k + 1 := by
              have := hsp.length_eq; simp only [List.length_append, List.length_map, List.length_take,
                List.length_singleton] at this; omega
            have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
              rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
            rw [hxsplit] at hsp ⊢
            have hsp' := (spineFit_append_iff (by simp [hlen]; omega)).mp hsp
            refine (spineFit_append_iff (by simp [hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
            have hEq : interp V (consList (xs.take k) (consList rs ρ)) pr.preBs[k].2.2 =
                interp V (consList (xs.take k) ρ) pr.preBs[k].2.2 :=
              interp_congr_bvarsBelow (by simpa [hlen] using hPreBv k pr.preBs[k] (List.getElem?_eq_getElem hkLt))
            simpa [SpineFit, hEq] using hsp'.2
          · intro hsp
            have hlen : xs.length = k + 1 := by
              have := hsp.length_eq; simp only [List.length_append, List.length_map, List.length_take,
                List.length_singleton] at this; omega
            have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
              rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
            rw [hxsplit] at hsp ⊢
            have hsp' := (spineFit_append_iff (by simp [hlen]; omega)).mp hsp
            refine (spineFit_append_iff (by simp [hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
            have hEq : interp V (consList (xs.take k) (consList rs ρ)) pr.preBs[k].2.2 =
                interp V (consList (xs.take k) ρ) pr.preBs[k].2.2 :=
              interp_congr_bvarsBelow (by simpa [hlen] using hPreBv k pr.preBs[k] (List.getElem?_eq_getElem hkLt))
            simpa [SpineFit, hEq] using hsp'.2
      have hFbsIff : ∀ (preVals : List V) (hpreL : preVals.length = rP) (k : Nat) (hk : k ≤ nF) (xs : List V),
          SpineFit (consList preVals (consList rs ρ))
            (((ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).take k).map
              (fun p : Nat × Nat × AnnotTerm => p.2.2)) xs ↔
          SpineFit (consList (preVals.take spec.nP) ρ) ((ctd.fBs.take k).map (·.2.2)) xs := by
        intro preVals hpreL k hk xs
        have hpSplit : preVals = preVals.take spec.nP ++ preVals.drop spec.nP :=
          (List.take_append_drop spec.nP preVals).symm
        have hpLen : (preVals.take spec.nP).length = spec.nP := by simp [hpreL, hrPEq]
        have hslotLen : (preVals.drop spec.nP).length = Δ := by simp [hpreL, hrPEq]
        induction k generalizing xs with
        | zero => cases xs <;> simp [SpineFit]
        | succ k ih =>
          have hkLt : k < nF := by omega
          have htk1 : ((ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).take (k + 1)).map
              (fun p : Nat × Nat × AnnotTerm => p.2.2) =
              ((ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).take k).map
                (fun p : Nat × Nat × AnnotTerm => p.2.2) ++
                [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2.liftN Δ k] := by
            rw [List.take_succ_eq_append_getElem (by simp [ctd.hfBsLen]; exact hkLt),
              List.map_append, List.map_singleton, List.getElem_map, List.getElem_zipIdx]; simp
          have htk2 : (ctd.fBs.take (k + 1)).map (·.2.2) =
              (ctd.fBs.take k).map (·.2.2) ++ [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2] := by
            rw [List.take_succ_eq_append_getElem (ctd.hfBsLen.symm ▸ hkLt), List.map_append, List.map_singleton]
          rw [htk1, htk2]
          have hIntEq : ∀ (ys : List V), ys.length = k →
              interp V (consList ys (consList preVals (consList rs ρ)))
                ((ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2.liftN Δ k) =
              interp V (consList ys (consList (preVals.take spec.nP) ρ))
                (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2 := fun ys hys => by
            have h1 := interp_liftN_consList_skip ys (preVals.drop spec.nP)
              (consList (preVals.take spec.nP) (consList rs ρ)) (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2
            rw [hys, hslotLen] at h1
            conv => lhs; rw [hpSplit, consList_append]
            rw [h1, ← consList_append (preVals.take spec.nP) ys,
              ← consList_append (preVals.take spec.nP) ys]
            exact interp_congr_bvarsBelow (by
              simpa [hpLen, hys] using hFbsBv k _ (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hkLt)))
          constructor
          · intro hsp
            have hlen : xs.length = k + 1 := by
              have := hsp.length_eq
              simp only [List.length_append, List.length_map, List.length_take, List.length_zipIdx,
                List.length_singleton] at this
              have := ctd.hfBsLen; omega
            have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
              rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
            rw [hxsplit] at hsp ⊢
            have hsp' := (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mp hsp
            refine (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
            have hEq := hIntEq (xs.take k) (by simp [hlen])
            simpa [SpineFit, hEq] using hsp'.2
          · intro hsp
            have hlen : xs.length = k + 1 := by
              have := hsp.length_eq
              simp only [List.length_append, List.length_map, List.length_take, List.length_singleton] at this
              have := ctd.hfBsLen; omega
            have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
              rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
            rw [hxsplit] at hsp ⊢
            have hsp' := (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mp hsp
            refine (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
            have hEq := hIntEq (xs.take k) (by simp [hlen])
            simpa [SpineFit, hEq] using hsp'.2
      have hTakeNFFbs : ctd.fBs.take nF = ctd.fBs := List.take_of_length_le (by rw [ctd.hfBsLen]; exact Nat.le_refl _)
      have hTakeNFZip : (ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2)).take nF =
          ctd.fBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) => (0, 0, p.1.2.2.liftN Δ p.2) :=
        List.take_of_length_le (by simp [ctd.hfBsLen]; exact Nat.le_refl _)
      constructor
      · intro hsp
        have hallLen : allVs.length = rP + nF := by
          rw [hsp.length_eq, List.length_append, List.length_map, List.length_map, List.length_map,
            List.length_zipIdx, ctd.hfBsLen]
        have hsplit : allVs = allVs.take rP ++ allVs.drop rP := (List.take_append_drop rP allVs).symm
        rw [hsplit] at hsp
        have hsp' := (spineFit_append_iff (by simp [hallLen, rP])).mp hsp
        have h1 : SpineFit ρ (pr.preBs.map (·.2.2)) (allVs.take rP) := by
          have h0 := (hPreIff rP (Nat.le_refl _) (allVs.take rP)).mp (by simpa [rP] using hsp'.1)
          simpa [rP] using h0
        have h2 : SpineFit (consList ((allVs.take rP).take spec.nP) ρ) (ctd.fBs.map (·.2.2)) (allVs.drop rP) := by
          have h0 := (hFbsIff (allVs.take rP) (by simp [hallLen]) nF (Nat.le_refl _) (allVs.drop rP)).mp
            (hTakeNFZip.symm ▸ hsp'.2)
          exact hTakeNFFbs ▸ h0
        exact ⟨hallLen, h1, h2⟩
      · rintro ⟨hallLen, h1, h2⟩
        have hsplit : allVs = allVs.take rP ++ allVs.drop rP := (List.take_append_drop rP allVs).symm
        rw [hsplit]
        refine (spineFit_append_iff (by simp [hallLen, rP])).mpr ⟨?_, ?_⟩
        · have h0 := (hPreIff rP (Nat.le_refl _) (allVs.take rP)).mpr (by simpa [rP] using h1)
          simpa [rP] using h0
        · have h0 := (hFbsIff (allVs.take rP) (by simp [hallLen]) nF (Nat.le_refl _) (allVs.drop rP)).mpr
            (hTakeNFFbs.symm ▸ h2)
          exact hTakeNFZip ▸ h0
    -- Compute `lhs` and `rhs` values at `consList (preVals ++ fs) (consList rs ρ)`
    have hSides : ∀ (preVals fs : List V),
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        SpineFit ρ (pr.preBs.map (·.2.2)) preVals →
        SpineFit σB (ctd.fBs.map (·.2.2)) fs →
        let σAll := consList (preVals ++ fs) (consList rs ρ)
        interp V σAll (AnnotTerm.mkAppN (.bvar (rP + nF + (Kr - 1 - c)))
          ((List.range rP).map (fun i => AnnotTerm.bvar (rP + nF - 1 - i)) ++
            ctd.resIdxAs.map (·.liftN Δ nF) ++
            [AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name ψC)
              (cd.dsAs.map (·.liftN (Δ + nF) 0) ++
                (List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i))])) =
          appList (rs.getD c pt)
            (preVals ++ ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) ∧
        interp V σAll (AnnotTerm.mkAppN (.bvar (rP + nF - 1 - (spec.nP + s)))
          ((List.range nF).map (fun i => AnnotTerm.bvar (nF - 1 - i)) ++
            recs.map fun (i, t, tl) =>
              if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
                let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
                mkLamsAV
                  (rfs.xBs0.zipIdx.map fun p =>
                    (bit, (p.1.2.2.liftN Δ (i + p.2)).liftN (nF - i) p.2))
                  (AnnotTerm.mkAppN (.bvar (rP + nF + tl + (Kr - 1 - t)))
                    ((List.range rP).map (fun k => AnnotTerm.bvar (rP + nF + tl - 1 - k)) ++
                      rfs.idxAs0.map (fun a => (a.liftN Δ (i + tl)).liftN (nF - i) tl) ++
                      [AnnotTerm.mkAppN (.bvar (nF - 1 - i + tl))
                        ((List.range tl).map fun k => AnnotTerm.bvar (tl - 1 - k))]))
              else .sort 0)) =
          appList (slotVs.getD s pt)
            (fs ++ recs.map fun (i, t, tl) =>
              if hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
                let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
                lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                  appList (rs.getD t pt)
                    (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                      [appList (fs.getD i pt) xs])
              else pt) := by
      intro preVals fs pVals slotVs σB hpreFit hFsFit σAll
      have hpreLen : preVals.length = rP := by rw [hpreFit.length_eq, List.length_map]
      have hfsLen : fs.length = nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
      have hpreSplit : preVals = pVals ++ slotVs := (List.take_append_drop spec.nP preVals).symm
      have hpLen : pVals.length = spec.nP := by simp [pVals, hpreLen, hrPEq]
      have hslotLen : slotVs.length = Δ := by simp [slotVs, hpreLen, hrPEq]
      have hpFit : SpineFit ρ rb.paramAs pVals := spineFit_paramAs_of_pre pr hpreFit
      have hσEq : σAll = consList fs (consList preVals (consList rs ρ)) := by
        dsimp only [σAll]; exact consList_append _ _ _
      have hPreVars : ((List.range rP).map fun i => AnnotTerm.bvar (rP + nF - 1 - i)).map (interp V σAll) =
          preVals := by
        apply List.ext_getElem (by simp [hpreLen])
        intro k h1 h2
        rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar, hσEq,
          consList_get_ge _ _ _ (by omega), hfsLen,
          show rP + nF - 1 - k - nF = preVals.length - 1 - k by omega, consList_getElem]
      have hFVars : ((List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i)).map (interp V σAll) = fs := by
        apply List.ext_getElem (by simp [hfsLen])
        intro k h1 h2
        rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar, hσEq,
          ← hfsLen, consList_getElem]
      have hResIdx : (ctd.resIdxAs.map (·.liftN Δ nF)).map (interp V σAll) =
          ctd.resIdxAs.map (interp V (consList fs σB)) := by
        rw [List.map_map]; apply List.map_congr_left; intro r0 hr0
        simp only [Function.comp_apply]
        have h1 := interp_liftN_consList_skip fs slotVs (consList pVals (consList rs ρ)) r0
        rw [hfsLen, hslotLen] at h1
        rw [hσEq, hpreSplit, consList_append, h1, ← consList_append pVals fs, ← consList_append pVals fs]
        exact interp_congr_bvarsBelow (by simpa [hpLen, hfsLen] using hResIdxBv r0 hr0)
      have hCtorVal : interp V σAll (AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name ψC)
          (cd.dsAs.map (·.liftN (Δ + nF) 0) ++
            (List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i))) = cd.D.inj ψC cd.mc j fs := by
        rw [interp_mkAppN, ← List.foldl_map, List.map_append, hFVars]
        have hDsVal : (cd.dsAs.map (·.liftN (Δ + nF) 0)).map (interp V σAll) =
            cd.dsAs.map (interp V σB) := by
          rw [List.map_map]; apply List.map_congr_left; intro d0 hd0
          obtain ⟨q, hqLt, rfl⟩ := List.mem_iff_getElem.mp hd0
          have hdsLen : cd.dsAs.length = cd.ci.ds.length := (denoteMetaSpine_length_eq cd.hDsSp).symm
          have hqD : q < cd.ci.ds.length := hdsLen ▸ hqLt
          obtain ⟨d', hd', hden⟩ := denoteMetaSpine_getElem? cd.hDsSp q _ (List.getElem?_eq_getElem hqD)
          have hdEq : d' = cd.dsAs[q] := Option.some.inj (hd'.symm.trans (List.getElem?_eq_getElem hqLt))
          subst hdEq
          have hW := cd.hDsW _ (List.getElem_mem hqD)
          have hbv := denoteMeta_bvarsBelow u.mp.base2 hW.1 hW.2.1 hden
          simp only [Function.comp_apply]
          have h1 := interp_liftN_consList cd.dsAs[q] (slotVs ++ fs) (consList pVals (consList rs ρ))
          rw [show (slotVs ++ fs).length = Δ + nF by simp [hslotLen, hfsLen]] at h1
          rw [hσEq, hpreSplit, consList_append, ← consList_append slotVs fs, h1]
          exact interp_congr_bvarsBelow (hpLen.symm ▸ hbv)
        have hAcEq : interp V σAll (u.mp.base2.acval ctd.x.cv.name ψC) =
            interp V ρ (u.mp.base2.acval ctd.x.cv.name ψC) :=
          interp_congr_bvarsBelow (pre := []) (u.mp.base2.acval_erase _ _ ▸ u.mp.base2.cval_closed _ _)
        rw [hDsVal, hAcEq]
        exact ((ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit).2.2.2
      refine ⟨?_, ?_⟩
      · rw [interp_mkAppN, ← List.foldl_map, List.map_append, List.map_append, List.map_singleton,
          hPreVars, hResIdx, hCtorVal]
        have hRc : interp V σAll (.bvar (rP + nF + (Kr - 1 - c))) = rs.getD c pt := by
          rw [interp_bvar, hσEq, consList_get_ge _ _ _ (by omega), hfsLen,
            consList_get_ge _ _ _ (by omega), hpreLen,
            show rP + nF + (Kr - 1 - c) - nF - rP = rs.length - 1 - c by omega,
            consList_getElem _ _ _ (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hRc]; rfl
      · rw [interp_mkAppN, ← List.foldl_map, List.map_append, hFVars]
        have hMin : interp V σAll (.bvar (rP + nF - 1 - (spec.nP + s))) = slotVs.getD s pt := by
          rw [interp_bvar, hσEq, consList_get_ge _ _ _ (by omega), hfsLen,
            show rP + nF - 1 - (spec.nP + s) - nF = preVals.length - 1 - (spec.nP + s) by omega,
            consList_getElem _ _ _ (by omega)]
          simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hMin]
        show appList (slotVs.getD s pt) (fs ++ _) = appList (slotVs.getD s pt) (fs ++ _)
        congr 2
        rw [List.map_map]
        apply List.map_congr_left
        intro ⟨i, t, tl⟩ hpMem
        obtain ⟨i', hi'Mem, hi'Some⟩ := List.mem_filterMap.mp hpMem
        have hi' : i' < nF := List.mem_range.mp hi'Mem
        cases hkd : ctd.x.kinds.getD i' .ordinary with
        | ordinary => rw [hkd] at hi'Some; exact nomatch hi'Some
        | recursive t' tl' =>
          simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hi'Some
          obtain ⟨hiEq, htEq, htlEq⟩ := hi'Some
          subst hiEq; subst htEq; subst htlEq
          have hok := ctorRecFieldsOk ctd hi' hkd
          have hRec : i' < nF ∧ t' < Kr ∧ ctd.x.kinds[i']? = some (.recursive t' tl') := ⟨hi', hok.2, hok.1⟩
          dsimp only [Function.comp_apply]
          rw [dif_pos hRec, dif_pos hRec]
          let rfs := pr.rfsOf c hc j hj i' t' tl' hi' hok.2 hok.1
          obtain ⟨hXbv, hIdxBv⟩ := recFieldSem_bvarsBelow rfs hi' hok.1
          let dsLam : List (Nat × AnnotTerm) :=
            rfs.xBs0.zipIdx.map fun p => (bit, (p.1.2.2.liftN Δ (i' + p.2)).liftN (nF - i') p.2)
          rw [interp_mkLamsAV_eq_lamTeleR (ℓ := ℓ) (fun d hd => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
          have hLamEq : ∀ (k : Nat) (hk : k ≤ tl') (pre : List V), pre.length = k →
              lamTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
                (fun rest => interp V (consList rest (consList pre σAll))
                  (AnnotTerm.mkAppN (.bvar (rP + nF + tl' + (Kr - 1 - t')))
                    ((List.range rP).map (fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)) ++
                      rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl') ++
                      [AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                        ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))]))) =
              lamTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB)) ((rfs.xBs0.drop k).map (·.2.2)))
                (fun rest => appList (rs.getD t' pt)
                  (preVals ++ rfs.idxAs0.map (interp V (consList (pre ++ rest) (consList (fs.take i') σB))) ++
                    [appList (fs.getD i' pt) (pre ++ rest)])) := by
            intro k hk
            have : ∀ (m0 : Nat), m0 = tl' - k → ∀ (pre : List V), pre.length = k →
                lamTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
                  (fun rest => interp V (consList rest (consList pre σAll))
                    (AnnotTerm.mkAppN (.bvar (rP + nF + tl' + (Kr - 1 - t')))
                      ((List.range rP).map (fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)) ++
                        rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl') ++
                        [AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                          ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))]))) =
                lamTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB)) ((rfs.xBs0.drop k).map (·.2.2)))
                  (fun rest => appList (rs.getD t' pt)
                    (preVals ++ rfs.idxAs0.map (interp V (consList (pre ++ rest) (consList (fs.take i') σB))) ++
                      [appList (fs.getD i' pt) (pre ++ rest)])) := by
              intro m0
              induction m0 generalizing k with
              | zero =>
                intro hm0 pre hpreL
                have hge1 : dsLam.length ≤ k := by simp [dsLam, rfs.hxBsLen]; omega
                have hge2 : rfs.xBs0.length ≤ k := by rw [rfs.hxBsLen]; omega
                rw [List.drop_of_length_le hge1, List.drop_of_length_le hge2, List.map_nil, List.map_nil]
                simp only [teleOfFields, lamTeleR_nil, consList_nil, List.append_nil]
                have hpreTl : pre.length = tl' := by omega
                let σX := consList pre σAll
                rw [interp_mkAppN, ← List.foldl_map, List.map_append, List.map_append, List.map_singleton]
                have hRt : interp V σX (.bvar (rP + nF + tl' + (Kr - 1 - t'))) = rs.getD t' pt := by
                  rw [interp_bvar]; dsimp only [σX]; rw [hσEq]
                  rw [consList_get_ge _ _ _ (by omega), hpreTl,
                    consList_get_ge _ _ _ (by omega), hfsLen,
                    consList_get_ge _ _ _ (by omega), hpreLen,
                    show rP + nF + tl' + (Kr - 1 - t') - tl' - nF - rP = rs.length - 1 - t' by omega,
                    consList_getElem _ _ _ (by omega),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hPreX : ((List.range rP).map fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)).map (interp V σX) =
                    preVals := by
                  apply List.ext_getElem (by simp [hpreLen])
                  intro q h1 h2
                  rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
                  dsimp only [σX]; rw [hσEq, consList_get_ge _ _ _ (by omega), hpreTl,
                    consList_get_ge _ _ _ (by omega), hfsLen,
                    show rP + nF + tl' - 1 - q - tl' - nF = preVals.length - 1 - q by omega, consList_getElem]
                have hIdxX : (rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl')).map (interp V σX) =
                    rfs.idxAs0.map (interp V (consList pre (consList (fs.take i') σB))) := by
                  rw [List.map_map]; apply List.map_congr_left; intro a0 ha0
                  simp only [Function.comp_apply, σX]; rw [hσEq, hpreSplit]
                  exact interp_liftN_recField_eq hpreTl hfsLen hslotLen hpLen (Nat.le_of_lt hi') (hIdxBv a0 ha0)
                have hMajX : interp V σX (AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                    ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))) =
                    appList (fs.getD i' pt) pre := by
                  rw [interp_mkAppN, ← List.foldl_map]
                  have hfi : interp V σX (.bvar (nF - 1 - i' + tl')) = fs.getD i' pt := by
                    rw [interp_bvar]; dsimp only [σX]; rw [hσEq,
                      consList_get_ge _ _ _ (by omega), hpreTl,
                      show nF - 1 - i' + tl' - tl' = fs.length - 1 - i' by omega,
                      consList_getElem _ _ _ (hfsLen ▸ hi'),
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hfsLen ▸ hi'), Option.getD_some]
                  have hXs : ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q)).map (interp V σX) = pre := by
                    apply List.ext_getElem (by simp [hpreTl])
                    intro q h1 h2
                    rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
                    dsimp only [σX]; rw [← hpreTl, consList_getElem]
                  rw [hfi, hXs]; rfl
                rw [hRt, hPreX, hIdxX, hMajX]; rfl
              | succ m0 ih =>
                intro hm0 pre hpreL
                have hkLt : k < tl' := by omega
                have hd1 : dsLam.drop k = dsLam[k]'(by simp [dsLam, rfs.hxBsLen]; exact hkLt) :: dsLam.drop (k + 1) :=
                  List.drop_eq_getElem_cons (by simp [dsLam, rfs.hxBsLen]; exact hkLt)
                have hd2 : rfs.xBs0.drop k = rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt) :: rfs.xBs0.drop (k + 1) :=
                  List.drop_eq_getElem_cons (rfs.hxBsLen.symm ▸ hkLt)
                rw [hd1, hd2, List.map_cons, List.map_cons]
                simp only [teleOfFields, lamTeleR_cons]
                have hDomEq : interp V (consList pre σAll) (dsLam[k]'(by simp [dsLam, rfs.hxBsLen]; exact hkLt)).2 =
                    interp V (consList pre (consList (fs.take i') σB))
                      (rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2 := by
                  simp only [dsLam, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
                  rw [hσEq, hpreSplit]
                  exact interp_liftN_recField_eq hpreL hfsLen hslotLen hpLen (Nat.le_of_lt hi')
                    (hXbv k _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hkLt)))
                rw [hDomEq]
                refine lamR_congr fun x _ => ?_
                have ih1 := ih (k := k + 1) (by omega) (by omega) (pre ++ [x]) (by simp [hpreL])
                simpa only [consList_append, consList_cons, consList_nil, List.append_assoc,
                  List.singleton_append] using ih1
            exact this (tl' - k) rfl
          have h0 := hLamEq 0 (Nat.zero_le _) [] rfl
          simp only [List.drop, consList_nil, List.nil_append] at h0
          exact h0
    unfold blockRecEq
    rw [pt_mem_mkPisAV_eqE_iff (fun d hd => by
      rcases List.mem_append.mp hd with hd1 | hd2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd1; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd2; rfl)]
    constructor
    · intro hAll preVals fs _ _ _ hpreFit hFsFit
      have hpreLen : preVals.length = rP := by rw [hpreFit.length_eq, List.length_map]
      have hfsLen : fs.length = nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
      have hfit := (hSpIffAll (preVals ++ fs)).mpr ⟨by simp [hpreLen, hfsLen],
        by simpa [List.take_left' hpreLen] using hpreFit,
        by simpa [List.take_left' hpreLen, List.drop_left' hpreLen] using hFsFit⟩
      have hEq := hAll (preVals ++ fs) hfit
      have hS := hSides preVals fs hpreFit hFsFit
      exact hS.1.symm.trans (hEq.trans hS.2)
    · intro hAll allVs hall
      obtain ⟨hallLen, hpreFit, hFsFit⟩ := (hSpIffAll allVs).mp hall
      have hsplit : allVs = allVs.take rP ++ allVs.drop rP := (List.take_append_drop rP allVs).symm
      rw [hsplit]
      have hS := hSides (allVs.take rP) (allVs.drop rP) hpreFit hFsFit
      exact hS.1.trans ((hAll (allVs.take rP) (allVs.drop rP) hpreFit hFsFit).trans hS.2.symm)
  -- Verify `cand` satisfies every ι-equation in `eqs`
  have hceq : ∀ e ∈ eqs, (pt : V) ∈ˢ interp V (consList ((List.range Kr).map cand) ρ) e := by
    intro e he
    obtain ⟨c, hc, j, hj, rfl⟩ := mem_blockRecEqs_inv u h φC rb pr he
    refine (hEqInterp ((List.range Kr).map cand) (by simp) c hc j hj).mpr fun preVals fs hpreFit hFsFit => ?_
    let cd := pr.cdOf c hc
    let ctd := pr.ctdOf c hc j hj
    let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
    let pVals := preVals.take spec.nP
    let slotVs := preVals.drop spec.nP
    let σB := consList pVals ρ
    let A := blockAlgebra u h φC rb pr ρ preVals
    have hSound := blockAlgebra_sound_of u h φC rb pr hInd ρ preVals hpreFit
    have hpFit : SpineFit ρ rb.paramAs pVals := spineFit_paramAs_of_pre pr hpreFit
    have hSemFs := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
    have hisFitC : SpineFit σB (cd.idxBs.map (·.2.2)) (ctd.resIdxAs.map (interp V (consList fs σB))) :=
      ((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemFs.2.1
    have hMajMem : cd.D.inj ψC cd.mc j fs ∈ˢ A.major ⟨c, hc⟩
        (ctd.resIdxAs.map (interp V (consList fs σB))) :=
      ctor_inj_mem_carrier ctd hpFit hFsFit
    have hValidA : A.Valid ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList fs σB)), cd.D.inj ψC cd.mc j fs⟩ :=
      .intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hisFitC) hMajMem
    have hCandGet : ∀ t (ht : t < Kr), ((List.range Kr).map cand).getD t pt = cand t := fun t ht => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl
    by_cases hℓ : ℓ = 0
    · -- `ℓ = 0`: both sides inhabit `A.result a ∈ˢ univZero`, hence both equal `pt`!
      have hLamZeroNe : ∀ {α : List AnnotTerm} {F : List V → V}, α ≠ [] →
          lamTeleR 0 (teleOfFields ρ α) F = pt := by
        intro α F hne; cases α with | nil => exact absurd rfl hne | cons _ _ => rfl
      have hPreNe : pr.preBs ≠ [] := by
        intro hNil
        have h1 := pr.hPreLenEq
        rw [hNil, List.length_nil] at h1
        have := (pr.cdOf c hc).hMSlotLt
        omega
      have hCandC : cand c = pt := by
        dsimp only [cand]; rw [dif_pos hc, hℓ]
        exact hLamZeroNe (by simp [hPreNe])
      have hLhsPt : appList (((List.range Kr).map cand).getD c pt)
          (preVals ++ ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) = pt := by
        rw [hCandGet c hc, hCandC, appList_pt]
      have hMinor := hSound.minor ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList fs σB)), cd.D.inj ψC cd.mc j fs⟩
        j fs ⟨hj, hFsFit, rfl, rfl⟩ (fun _ => pt) (fun r hr xs hx => by
          have hValR := hSound.child _ j fs ⟨hj, hFsFit, rfl, rfl⟩ r hr xs hx
          have hZ := hSound.target_zero hℓ _ hValR
          have hEx := hSound.mem (hSound.eval _ hValR)
          rwa [eq_pt_of_mem_univZero hZ hEx] at hEx)
      have hStepEq : A.step ⟨c, hc⟩ j fs (fun _ => pt) =
          appList (slotVs.getD (pr.minSlotOf c hc j hj) pt)
            (fs ++ ((List.range ctd.x.nF).filterMap fun i =>
              match ctd.x.kinds.getD i .ordinary with
              | .recursive t tele => some (i, t, tele)
              | .ordinary => none).map fun (i, t, tl) =>
              if hRec : i < ctd.x.nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
                let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
                lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                  appList (((List.range Kr).map cand).getD t pt)
                    (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                      [appList (fs.getD i pt) xs])
              else pt) := by
        unfold Algebra.step
        have hMinV : A.minor ⟨c, hc⟩ j = slotVs.getD (pr.minSlotOf c hc j hj) pt := by
          simp only [A, blockAlgebra, hj, ↓reduceDIte]; rfl
        rw [hMinV]
        congr 2
        have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
        exact blockRecFields_map_eq (c := ⟨c, hc⟩) hj hfsLen (·.hypothesis ℓ (fun _ => pt))
          (fun i t tl hi ht hkind =>
            let rfs := pr.rfsOf c hc j hj i t tl hi ht hkind
            lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
              appList (((List.range Kr).map cand).getD t pt)
                (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                  [appList (fs.getD i pt) xs]))
          pt (fun i t tl hi ht hkind => by
            simp only [RecField.hypothesis, mkBlockRecField]
            have hCandT : cand t = pt := by
              dsimp only [cand]; rw [dif_pos ht, hℓ]
              exact hLamZeroNe (by simp [hPreNe])
            refine lamTeleR_congr ℓ _ fun xs _ => ?_
            rw [hCandGet t ht, hCandT, appList_pt])
      have hRhsMem := hStepEq ▸ hMinor
      exact hLhsPt.trans (eq_pt_of_mem_univZero (hSound.target_zero hℓ _ hValidA) hRhsMem).symm
    · -- `ℓ ≠ 0`: direct `appList_lamTeleR_pos` + `Sound.apply` + `Sound.iota`!
      have hCandApply : ∀ t (ht : t < Kr) (is' : List V) (y' : V),
          FitsS (A.indices ⟨t, ht⟩) is' → y' ∈ˢ A.major ⟨t, ht⟩ is' →
          appList (((List.range Kr).map cand).getD t pt) (preVals ++ is' ++ [y']) =
            hSound.value ⟨⟨t, ht⟩, is', y'⟩ := by
        intro t ht is' y' his' hy'
        rw [hCandGet t ht, List.append_assoc, appList_append]
        simp only [cand, ht, ↓reduceDIte]
        rw [appList_lamTeleR_pos hℓ _ _ ((fitsS_teleOfFields (V := V) (ρ := ρ)).mpr hpreFit)]
        simp only [hpreFit, ↓reduceDIte]
        exact hSound.apply his' hy'
      rw [hCandApply c hc _ _ ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hisFitC) hMajMem,
        hSound.iota hValidA ⟨hj, hFsFit, rfl, rfl⟩]
      unfold Algebra.step
      have hMinV : A.minor ⟨c, hc⟩ j = slotVs.getD (pr.minSlotOf c hc j hj) pt := by
        simp only [A, blockAlgebra, hj, ↓reduceDIte]; rfl
      rw [hMinV]
      congr 2
      have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
      exact blockRecFields_map_eq (c := ⟨c, hc⟩) hj hfsLen (·.hypothesis ℓ hSound.value)
        (fun i t tl hi ht hkind =>
          let rfs := pr.rfsOf c hc j hj i t tl hi ht hkind
          lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
            appList (((List.range Kr).map cand).getD t pt)
              (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                [appList (fs.getD i pt) xs]))
        pt (fun i t tl hi ht hkind => by
          simp only [RecField.hypothesis, mkBlockRecField]
          let rfs := pr.rfsOf c hc j hj i t tl hi ht hkind
          refine lamTeleR_congr ℓ _ fun xs hxs => ?_
          have hXsFit := (fitsS_teleOfFields (V := V) (ρ := consList (fs.take i) σB)).mp hxs
          have hiCtd : i < ctd.x.nF := hi
          have hFsTakeFit : SpineFit σB ((ctd.fBs.take i).map (·.2.2)) (fs.take i) := by
            have h0 := spineFit_take (i := i) hFsFit (by rw [List.length_map, ctd.hfBsLen]; omega)
            rwa [← List.map_take] at h0
          have hRecFit := recFieldSem_idx_fit rfs hi hpFit hFsTakeFit hXsFit
          have hfiMem : fs.getD i pt ∈ˢ interp V (consList (fs.take i) σB) (ctd.fBs.getD i default).2.2 := by
            have h0 := spineFit_getElem hFsFit i (hfsLen ▸ hiCtd) (by rw [List.length_map, ctd.hfBsLen]; exact hiCtd)
            rw [List.getElem_map] at h0
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (hfsLen ▸ hiCtd), List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hiCtd)] using h0
          have hGetEq : fs.get ⟨i, hfsLen ▸ hi⟩ = fs.getD i pt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hfsLen ▸ hi), Option.getD_some]; rfl
          rw [hCandApply t ht _ _ ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hRecFit.1) (hRecFit.2 _ hfiMem)]
          simp only [RecField.call, hGetEq]; rfl)
  -- Invoke `RecLeaf.blockRecAVI_facts`!
  obtain ⟨a, haOk, haEqs⟩ := blockRecAVI_facts pr.sUniv Kr T eqs ρ hT heq cand hcand hceq
  refine ⟨fun c hc => ?_, fun c hc j hj preVals fs hpreFit hFsFit => ?_⟩
  · obtain ⟨hmem, hint, hwd⟩ := haOk c hc
    simp only [T, hc, ↓reduceDIte] at hmem
    exact ⟨hint.symm ▸ hmem, hwd⟩
  · have hEqMem := haEqs _ (blockRecEq_mem_blockRecEqs u h φC rb pr c hc j hj)
    have hUnpack := (hEqInterp ((List.range Kr).map a) (by simp) c hc j hj).mp hEqMem
      preVals fs hpreFit hFsFit
    have hGetA : ∀ t (ht : t < Kr), ((List.range Kr).map a).getD t pt = interp V ρ (blockRecLeafCore u h φC rb pr t) :=
      fun t ht => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
          Option.map_some, Option.getD_some]
        exact (haOk t ht).2.1.symm
    rw [hGetA c hc] at hUnpack
    refine hUnpack.trans ?_
    congr 2
    apply List.map_congr_left
    intro ⟨i, t, tl⟩ _
    dsimp only
    by_cases hRec : i < (pr.ctdOf c hc j hj).x.nF ∧ t < Kr ∧
        (pr.ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl)
    · rw [dif_pos hRec, dif_pos hRec]
      refine lamTeleR_congr ℓ _ fun xs _ => ?_
      rw [hGetA t hRec.2.1]
    · rw [dif_neg hRec, dif_neg hRec]


end BlockRecLeafSection

end Ix.Kernel.Model.Uniform
