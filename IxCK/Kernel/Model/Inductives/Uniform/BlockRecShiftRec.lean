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

section RecFieldSemSection
variable {V : Type w} [SetTheory V] {md : Mode}

/-- Build `RecFieldSem` from a back-substituted normal form `nfB` matching `(xs0, leaf0)` on binder
domains and index arguments and agreeing on target parameters. -/
private theorem recFieldSem_of_nfBack {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    {i t tl : Nat} (hi : i < ctd.x.nF) (cdT : ClassDatum u h φ rb t)
    {xs0 xsB : List (Expr md)} {leaf0 leafB nfB : Expr md} {nfBA : AnnotTerm} {usB : List Level}
    (hOpen0 : openPisAtFvars tl (ctd.ws.getD i default) (spec.nP + i) = some (xs0, leaf0))
    (hLeafArgsLen0 : leaf0.getAppArgs.length = cdT.ci.nPc + cdT.ci.nIdx)
    (hXsMf : ∀ xfv ∈ xs0, exprMemberFree spec.memberNames xfv.fvarTypeD = true)
    (hIdxMf : ∀ a ∈ leaf0.getAppArgs.drop cdT.ci.nPc, exprMemberFree spec.memberNames a = true)
    (hLbB : nfB.looseBVarsBounded 0 = true)
    (hWsB : Expr.WScoped (spec.nP + i) nfB)
    (hDenB : denoteMeta u.mp.base2.acval env φ (spec.nP + i) nfB = some nfBA)
    (hOpenB : openPisAtFvars tl nfB (spec.nP + i) = some (xsB, leafB))
    (hLeafFnB : leafB.getAppFn = .const cdT.ci.ind usB)
    (husBLen : usB.length = cdT.ci.lvls.length)
    (husBEval : ∀ φ' : LevelParam → Nat, usB.map (Level.eval φ') = cdT.ci.lvls.map (Level.eval φ'))
    (hLeafArgsLenB : leafB.getAppArgs.length = cdT.ci.nPc + cdT.ci.nIdx)
    (hXsEq : ∀ (q : Nat) fvB fv0, xsB[q]? = some fvB → xs0[q]? = some fv0 →
      ExprEqPW fvB.fvarTypeD fv0.fvarTypeD)
    (hIdxEq : ∀ (q : Nat) aB a0, (leafB.getAppArgs.drop cdT.ci.nPc)[q]? = some aB →
      (leaf0.getAppArgs.drop cdT.ci.nPc)[q]? = some a0 → ExprEqPW aB a0)
    (hSemB : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      ∀ (vs : List V), SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs →
        WellDenotedV V (consList vs (consList pVals ρ)) nfBA ∧
        interp V (consList vs (consList pVals ρ)) (ctd.fBs.getD i default).2.2 =
          interp V (consList vs (consList pVals ρ)) nfBA)
    (hParMatch : ∀ (p : Nat) (d₁ d₂ : Expr md) (a₁ a₂ : AnnotTerm),
      cdT.ci.ds[p]? = some d₁ → leafB.getAppArgs[p]? = some d₂ →
      denoteMeta u.mp.base2.acval env φ spec.nP d₁ = some a₁ →
      denoteMeta u.mp.base2.acval env φ (spec.nP + i + tl) d₂ = some a₂ →
      ∀ (ρ : Nat → V) (pVals vs xs : List V) (xDomAs : List AnnotTerm),
        xDomAs.length = tl →
        (∀ (q : Nat) fv xA, xsB[q]? = some fv → xDomAs[q]? = some xA →
          denoteMeta u.mp.base2.acval env φ (spec.nP + i + q) fv.fvarTypeD = some xA) →
        (∀ fv ∈ xsB, fv.fvarTypeD.looseBVarsBounded 0 = true) →
        (∀ (q : Nat) fv, xsB[q]? = some fv → fv.fvarTypeD.fvarsBelow (spec.nP + i + q)) →
        (∀ (q : Nat) xA, xDomAs[q]? = some xA →
          WellDenotedV V (consList (xs.take q) (consList vs (consList pVals ρ))) xA) →
        SpineFit ρ rb.paramAs pVals →
        SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs →
        SpineFit (consList vs (consList pVals ρ)) xDomAs xs →
        WellDenotedV V (consList xs (consList vs (consList pVals ρ))) a₂ →
        interp V (consList xs (consList vs (consList pVals ρ))) a₂ =
          interp V (consList xs (consList vs (consList pVals ρ))) (a₁.liftN (i + tl) 0)) :
    Nonempty (RecFieldSem u h φ rb cd ctd i t tl cdT) := by
  let m := u.mp.base2
  let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
  obtain ⟨xBs0, leafBA, hxBsLen, hnfBAEq, hleafBDen, hxBDoms⟩ := openPisAtFvars_denoteMeta hOpenB hDenB
  obtain ⟨hxsBLb, hleafBLb⟩ := openPisAtFvars_looseBVarsBounded hOpenB hLbB
  have hxs0Len : xs0.length = tl := openPisAtFvars_length hOpen0
  have hxsBLen : xsB.length = tl := openPisAtFvars_length hOpenB
  have hleafBDen' : denoteMeta m.acval env φ (spec.nP + i + tl)
      (Expr.mkAppN leafB.getAppFn leafB.getAppArgs) = some leafBA := by
    rwa [Ix.Kernel.Expr.mkAppN_getApp]
  obtain ⟨hdBA, argAsB, hhdBDen, hArgsBSp, hleafBAEq⟩ := denoteMeta_mkAppN_inv hleafBDen'
  have hhdBEq : hdBA = m.acval cdT.ci.ind ψT := by
    rw [hLeafFnB] at hhdBDen
    have hlenB : usB.length = cdT.cvC.levelParams.length := husBLen.trans cdT.hLvlsLen
    simp only [denoteMeta, cdT.hFind, ConstantInfo.toConstantVal, hlenB, ↓reduceIte,
      Option.some.injEq] at hhdBDen
    rw [← hhdBDen, level_substFn_eq_of_map_eval φ cdT.cvC.levelParams (husBEval φ)]
  subst hhdBEq
  have hArgsBLen : argAsB.length = cdT.ci.nPc + cdT.ci.nIdx := by
    rw [← denoteMetaSpine_length_eq hArgsBSp, hLeafArgsLenB]
  let parAsB := argAsB.take cdT.ci.nPc
  let idxAs0 := argAsB.drop cdT.ci.nPc
  have hparAsBLen : parAsB.length = cdT.ci.nPc := by simp [parAsB, hArgsBLen]
  have hidxAsLen : idxAs0.length = cdT.ci.nIdx := by simp [idxAs0, hArgsBLen]
  have hArgSplit : parAsB ++ idxAs0 = argAsB := List.take_append_drop _ _
  have hdsAsLen : cdT.dsAs.length = cdT.ci.nPc := by
    rw [← denoteMetaSpine_length_eq cdT.hDsSp, cdT.hDsLen]
  have hleafBArgsLb : ∀ a ∈ leafB.getAppArgs, a.looseBVarsBounded 0 = true := by
    have go : ∀ (fn : Expr md) (args : List (Expr md)),
        (Expr.mkAppN fn args).looseBVarsBounded 0 = true → ∀ a ∈ args, a.looseBVarsBounded 0 = true := by
      intro fn args; induction args generalizing fn with
      | nil => intro _ _ hm; exact nomatch hm
      | cons a rest ih =>
        intro hlb x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have go2 : ∀ (rs : List (Expr md)) (f0 : Expr md),
              (Expr.mkAppN f0 rs).looseBVarsBounded 0 = true → f0.looseBVarsBounded 0 = true := by
            intro rs; induction rs with
            | nil => intro _ h0; exact h0
            | cons b bs ihb =>
              intro f0 h0
              exact (Bool.and_eq_true _ _ ▸ ihb (.app f0 b) h0).1
          exact (Bool.and_eq_true _ _ ▸ go2 rest (.app fn x) hlb).2
        · exact ih (.app fn a) hlb x hx'
    exact go leafB.getAppFn leafB.getAppArgs (by rwa [Ix.Kernel.Expr.mkAppN_getApp])
  refine ⟨⟨xs0, leaf0, hOpen0, hxs0Len, hLeafArgsLen0, hXsMf, hIdxMf, xBs0, idxAs0, hxBsLen, hidxAsLen, ?_, ?_, ?_⟩⟩
  · intro q fv p hfv hp
    have hqLt : q < tl := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
    have hfvB : xsB[q]? = some (xsB[q]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hEq := hXsEq q _ fv hfvB hfv
    have hlbB := hxsBLb _ (List.mem_of_getElem? hfvB)
    have hdenB := (hxBDoms q _ p hfvB hp).2
    exact ⟨(hEq.looseBVarsBounded 0).symm.trans hlbB, (denoteMeta_of_exprEqPW hEq).symm.trans hdenB⟩
  · intro q a aa ha haa
    have hqLt : q < cdT.ci.nIdx := by
      have := (List.getElem?_eq_some_iff.mp haa).1; omega
    have haB : (leafB.getAppArgs.drop cdT.ci.nPc)[q]? =
        some ((leafB.getAppArgs.drop cdT.ci.nPc)[q]'(by simp [hLeafArgsLenB]; exact hqLt)) :=
      List.getElem?_eq_getElem (by simp [hLeafArgsLenB]; exact hqLt)
    have hEq := hIdxEq q _ a haB ha
    have hlbB := hleafBArgsLb _ (List.mem_of_mem_drop (List.mem_of_getElem? haB))
    rw [List.getElem?_drop] at haB
    simp only [idxAs0, List.getElem?_drop] at haa
    obtain ⟨aa', haa', hdenB⟩ := denoteMetaSpine_getElem? hArgsBSp (cdT.ci.nPc + q) _ haB
    have haaEq : aa' = aa := Option.some.inj (haa'.symm.trans haa)
    subst haaEq
    exact ⟨(hEq.looseBVarsBounded 0).symm.trans hlbB, (denoteMeta_of_exprEqPW hEq).symm.trans hdenB⟩
  · intro ρ pVals hfit vs hvs
    dsimp only
    obtain ⟨hwdB, heqB⟩ := hSemB ρ pVals hfit vs hvs
    rw [hnfBAEq, hleafBAEq, ← hArgSplit] at hwdB heqB
    have hvsLen : vs.length = i := by
      have h1 := SpineFit.length_eq hvs
      have hiLe : i ≤ ctd.fBs.length := by rw [ctd.hfBsLen]; omega
      simp [List.length_take, Nat.min_eq_left hiLe] at h1; exact h1
    have hSwap : WellDenotedV V (consList vs (consList pVals ρ))
          (mkPisAV xBs0 (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
            (cdT.dsAs.map (·.liftN (i + tl) 0) ++ idxAs0))) ∧
        interp V (consList vs (consList pVals ρ))
          (mkPisAV xBs0 (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
            (cdT.dsAs.map (·.liftN (i + tl) 0) ++ idxAs0))) =
        interp V (consList vs (consList pVals ρ))
          (mkPisAV xBs0 (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT) (parAsB ++ idxAs0))) := by
      refine wellDenotedV_mkPisAV_congr rfl hwdB (fun q p₁ p₂ hp₁ hp₂ => ?_) (fun xs hxs => ?_)
      · have hpeq : p₁ = p₂ := Option.some.inj (hp₁.symm.trans hp₂)
        subst hpeq
        refine ⟨rfl, rfl, fun xs hxs => ⟨?_, rfl⟩⟩
        have hqLt : q < xBs0.length := (List.getElem?_eq_some_iff.mp hp₁).1
        have hxsLen : xs.length = q := by
          have h1 := SpineFit.length_eq hxs
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hqLt)] at h1; exact h1
        have hdrop := wellDenotedV_mkPisAV_drop (as := xs) (by omega) hwdB (by rw [hxsLen]; exact hxs)
        rw [hxsLen, List.drop_eq_getElem_cons hqLt] at hdrop
        have hpEq : xBs0[q] = p₁ := Option.some.inj ((List.getElem?_eq_getElem hqLt).symm.trans hp₁)
        rw [hpEq] at hdrop
        exact ⟨(WellDenoted_pi V _ _ _ _ _ ▸ hdrop.1).1, (AnnotValid_pi V _ _ _ _ _ ▸ hdrop.2).1⟩
      · have hxsLen : xs.length = tl := by rw [SpineFit.length_eq hxs, List.length_map, hxBsLen]
        have hbodyWd : WellDenotedV V (consList xs (consList vs (consList pVals ρ)))
            (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT) (parAsB ++ idxAs0)) := by
          have hdrop := wellDenotedV_mkPisAV_drop (as := xs) (by omega) hwdB
            (by rw [List.take_of_length_le (by rw [hxBsLen]; omega)]; exact hxs)
          rwa [List.drop_of_length_le (by rw [hxBsLen]; omega), mkPisAV] at hdrop
        have hhdWd : WellDenotedV V (consList xs (consList vs (consList pVals ρ))) (m.acval cdT.ci.ind ψT) :=
          ⟨m.acval_wellDenoted _ _ _, u.mp.acval_validV _ _ _⟩
        have hargWd : ∀ (r : Nat) (a : AnnotTerm), (parAsB ++ idxAs0)[r]? = some a →
            WellDenotedV V (consList xs (consList vs (consList pVals ρ))) a := by
          have go : ∀ (hd : AnnotTerm) (as : List AnnotTerm),
              WellDenotedV V (consList xs (consList vs (consList pVals ρ))) (AnnotTerm.mkAppN hd as) →
              ∀ a ∈ as, WellDenotedV V (consList xs (consList vs (consList pVals ρ))) a := by
            intro hd as; induction as generalizing hd with
            | nil => intro _ _ hm; exact nomatch hm
            | cons a rest ih =>
              intro hw x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · have go2 : ∀ (rs : List AnnotTerm) (f0 : AnnotTerm),
                    WellDenotedV V (consList xs (consList vs (consList pVals ρ))) (AnnotTerm.mkAppN f0 rs) →
                    WellDenotedV V (consList xs (consList vs (consList pVals ρ))) f0 := by
                  intro rs; induction rs with
                  | nil => intro _ h0; exact h0
                  | cons b bs ihb =>
                    intro f0 h0
                    have h1 := ihb (.app f0 b) h0
                    exact ⟨(WellDenoted_app V _ _ _ ▸ h1.1).1, (AnnotValid_app V _ _ _ ▸ h1.2).1⟩
                have h1 := go2 rest (.app hd x) hw
                exact ⟨(WellDenoted_app V _ _ _ ▸ h1.1).2.1, (AnnotValid_app V _ _ _ ▸ h1.2).2⟩
              · exact ih (.app hd a) hw x hx'
          intro r a ha
          exact go _ _ hbodyWd a (List.mem_of_getElem? ha)
        refine wellDenotedV_mkAppN_congr (by simp [hparAsBLen, hdsAsLen]) hbodyWd hhdWd rfl
          fun r a₁ a₂ ha₁ ha₂ => ?_
        by_cases hr : r < cdT.ci.nPc
        · rw [List.getElem?_append_left (by omega)] at ha₁
          rw [List.getElem?_append_left (by simp [hdsAsLen]; exact hr), List.getElem?_map] at ha₂
          cases hda : cdT.dsAs[r]? with
          | none => simp [hda] at ha₂
          | some da =>
            simp only [hda, Option.map_some, Option.some.injEq] at ha₂; subst ha₂
            have hd1 : cdT.ci.ds[r]? = some (cdT.ci.ds[r]'(by rw [cdT.hDsLen]; exact hr)) :=
              List.getElem?_eq_getElem (by rw [cdT.hDsLen]; exact hr)
            obtain ⟨da', hda', hden1⟩ := denoteMetaSpine_getElem? cdT.hDsSp r _ hd1
            have hdaEq : da' = da := Option.some.inj (hda'.symm.trans hda)
            rw [hdaEq] at hden1
            have hd2 : leafB.getAppArgs[r]? = some (leafB.getAppArgs[r]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            obtain ⟨a₁', ha₁', hden2⟩ := denoteMetaSpine_getElem? hArgsBSp r _ hd2
            have ha₁Eq : a₁' = a₁ := by
              simp only [parAsB, List.getElem?_take_of_lt hr] at ha₁
              exact Option.some.inj (ha₁'.symm.trans ha₁)
            rw [ha₁Eq] at hden2
            have ha1Wd : WellDenotedV V (consList xs (consList vs (consList pVals ρ))) a₁ :=
              hargWd r a₁ (by rw [List.getElem?_append_left (by omega)]; exact ha₁)
            have hdaWd : WellDenotedV V (consList xs (consList vs (consList pVals ρ))) (da.liftN (i + tl) 0) := by
              have h1 := (cdT.hDsFit ρ pVals hfit).1 da (List.mem_of_getElem? hda)
              rw [show consList xs (consList vs (consList pVals ρ)) =
                    consList (vs ++ xs) (consList pVals ρ) by rw [consList_append]]
              have hlenVx : (vs ++ xs).length = i + tl := by simp [hvsLen, hxsLen]
              rw [← hlenVx]
              exact wellDenotedV_liftN_consList (vs ++ xs) (consList pVals ρ) da |>.mpr h1
            have hEq := hParMatch r _ _ da a₁ hd1 hd2 hden1 hden2 ρ pVals vs xs (xBs0.map (·.2.2))
              (by simp [hxBsLen]) (fun q fv xA hfv hxA => by
                rw [List.getElem?_map] at hxA
                cases hp : xBs0[q]? with
                | none => simp [hp] at hxA
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hxA; subst hxA
                  exact (hxBDoms q fv p hfv hp).2)
              hxsBLb
              (fun q fv hfv => ((openPisAtFvars_WScoped hOpenB hWsB).1 q fv hfv).fvarsBelow)
              (fun q xA hxA => by
                rw [List.getElem?_map] at hxA
                cases hp : xBs0[q]? with
                | none => simp [hp] at hxA
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hxA; subst hxA
                  have hqLt : q < xBs0.length := (List.getElem?_eq_some_iff.mp hp).1
                  have hxsTkLen : (xs.take q).length = q := by simp [hxsLen]; omega
                  have hxsTkFit : SpineFit (consList vs (consList pVals ρ)) ((xBs0.take q).map (·.2.2)) (xs.take q) := by
                    have hsp := spineFit_take hxs (i := q) (by simp; omega)
                    rwa [← List.map_take] at hsp
                  have hdrop := wellDenotedV_mkPisAV_drop (as := xs.take q) (by omega) hwdB
                    (by rw [hxsTkLen]; exact hxsTkFit)
                  rw [hxsTkLen, List.drop_eq_getElem_cons hqLt] at hdrop
                  have hpEq : xBs0[q] = p := Option.some.inj ((List.getElem?_eq_getElem hqLt).symm.trans hp)
                  rw [hpEq] at hdrop
                  exact ⟨(WellDenoted_pi V _ _ _ _ _ ▸ hdrop.1).1, (AnnotValid_pi V _ _ _ _ _ ▸ hdrop.2).1⟩)
              hfit hvs hxs ha1Wd
            exact ⟨hdaWd, hEq.symm⟩
        · rw [List.getElem?_append_right (by omega), hparAsBLen] at ha₁
          rw [List.getElem?_append_right (by simp [hdsAsLen]; omega), List.length_map, hdsAsLen] at ha₂
          have haEq : a₁ = a₂ := Option.some.inj (ha₁.symm.trans ha₂); subst haEq
          exact ⟨hargWd r a₁ (by rw [List.getElem?_append_right (by omega), hparAsBLen]; exact ha₁), rfl⟩
    exact ⟨hSwap.1, heqB.trans hSwap.2.symm⟩


/-- Pointwise parameter-argument agreement from `RecCtorCheckedJ`'s 3 arms (also covers `RecClassMatchJ`'s 2 arms). -/
private theorem recCtorParam_interp_eq {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    {i t tl : Nat} (hi : i < ctd.x.nF) (cdT : ClassDatum u h φ rb t)
    {xs0 xsB : List (Expr md)} {d₁ d₂ d₂B : Expr md} {a₁ a₂ : AnnotTerm}
    (hxs0Len : xs0.length = tl)
    (hxsBFb : ∀ (q : Nat) fv, xsB[q]? = some fv → fv.fvarTypeD.fvarsBelow (spec.nP + i + q))
    (hXsEq : ∀ (q : Nat) fvB fv0, xsB[q]? = some fvB → xs0[q]? = some fv0 →
      ExprEqPW fvB.fvarTypeD fv0.fvarTypeD)
    (hd₁Mem : d₁ ∈ cdT.ci.ds)
    (hd₂Eq : ExprEqPW d₂B d₂)
    (hden₁ : denoteMeta u.mp.base2.acval env φ spec.nP d₁ = some a₁)
    (hden₂ : denoteMeta u.mp.base2.acval env φ (spec.nP + i + tl) d₂B = some a₂)
    (hrel : ExprEqPW d₁ d₂ ∨
      (d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch w.g.params d₁ ∧
       d₂.looseBVarsBounded 0 = true ∧ FvarLeavesMatch (w.g.params ++ ctd.dfvs.take i ++ xs0) d₂ ∧
       (rulesJW (md := md)).defeq env (spec.nP + i + tl) d₁ d₂) ∨
      (d₂.fvarsBelow spec.nP ∧
       ∃ d₂', ExprEqPW d₂ d₂' ∧
         d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch w.g.params d₁ ∧
         d₂'.looseBVarsBounded 0 = true ∧ FvarLeavesMatch w.g.params d₂' ∧
         (rulesJW (md := md)).defeq env (spec.nP + spec.members.length)
           (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
             (Ix.Kernel.targetHoles w.memberSynTys spec.nP) d₁)
           (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
             (Ix.Kernel.targetHoles w.memberSynTys spec.nP) d₂')))
    {ρ : Nat → V} {pVals vs xs : List V} {xDomAs : List AnnotTerm}
    (hxDomLen : xDomAs.length = tl)
    (hxDomDen : ∀ (q : Nat) fv xA, xsB[q]? = some fv → xDomAs[q]? = some xA →
      denoteMeta u.mp.base2.acval env φ (spec.nP + i + q) fv.fvarTypeD = some xA)
    (hxsBLb : ∀ fv ∈ xsB, fv.fvarTypeD.looseBVarsBounded 0 = true)
    (hxsBLen : xsB.length = tl)
    (hxDomWd : ∀ (q : Nat) xA, xDomAs[q]? = some xA →
      WellDenotedV V (consList (xs.take q) (consList vs (consList pVals ρ))) xA)
    (hfit : SpineFit ρ rb.paramAs pVals)
    (hvs : SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs)
    (hxs : SpineFit (consList vs (consList pVals ρ)) xDomAs xs)
    (ha₁Wd : WellDenotedV V (consList pVals ρ) a₁)
    (ha₂Wd : WellDenotedV V (consList xs (consList vs (consList pVals ρ))) a₂) :
    interp V (consList xs (consList vs (consList pVals ρ))) a₂ =
      interp V (consList xs (consList vs (consList pVals ρ))) (a₁.liftN (i + tl) 0) := by
  let m := u.mp.base2
  have hd₁W := (cdT.hDsW d₁ hd₁Mem).1
  have hd₁Lb := (cdT.hDsW d₁ hd₁Mem).2.1
  have hden₁L : denoteMeta m.acval env φ (spec.nP + i + tl) d₁ = some (a₁.liftN (i + tl) 0) := by
    have h1 := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed (i + tl) hd₁W
    rw [show spec.nP + (i + tl) = spec.nP + i + tl by omega, hden₁, Option.map_some] at h1
    exact h1
  have hden₂0 : denoteMeta m.acval env φ (spec.nP + i + tl) d₂ = some a₂ :=
    (denoteMeta_of_exprEqPW hd₂Eq).symm.trans hden₂
  have hpValsLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
  have hvsLen : vs.length = i := by
    have h1 := SpineFit.length_eq hvs
    have hiLe : i ≤ ctd.fBs.length := by rw [ctd.hfBsLen]; omega
    simp [List.length_take, Nat.min_eq_left hiLe] at h1; exact h1
  have hxsLen : xs.length = tl := (SpineFit.length_eq hxs).trans hxDomLen
  rcases hrel with heqPW | ⟨_, hfm₁, hlb₂, hfm₂, hde⟩ | ⟨_, d₂', heq₂, _, hfm₁, hlb₂', hfm₂', hde⟩
  · rw [← denoteMeta_of_exprEqPW heqPW, hden₁L] at hden₂0
    cases hden₂0; rfl
  · -- Arm 2: `J.defeq env (spec.nP + i + tl) d₁ d₂`
    let fvsAll := w.g.params ++ ctd.dfvs.take i ++ xs0
    have hdfvsLen : ctd.dfvs.length = ctd.x.nF := openPisAtFvars_length ctd.hopD
    have hfvsAllLen : fvsAll.length = spec.nP + i + tl := by
      simp [fvsAll, h.g_params_len, hdfvsLen, hxs0Len]; omega
    let σ : Nat → V := fun r =>
      if r < spec.nP then pVals.getD r pt
      else if r < spec.nP + i then vs.getD (r - spec.nP) pt
      else if r < spec.nP + i + tl then xs.getD (r - (spec.nP + i)) pt
      else empty
    have hσRange : (List.range (spec.nP + i + tl)).map σ = pVals ++ vs ++ xs := by
      refine List.ext_getElem (by simp [hpValsLen, hvsLen, hxsLen]; omega) fun r hr1 hr2 => ?_
      have hrLt : r < spec.nP + i + tl := by simp at hr1; exact hr1
      simp only [List.getElem_map, List.getElem_range]
      by_cases h1 : r < spec.nP
      · simp only [σ, h1, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r < pVals.length), Option.getD_some]
        rw [List.getElem_append_left (by simp [hpValsLen]; omega),
            List.getElem_append_left (by omega)]
      · by_cases h2 : r < spec.nP + i
        · simp only [σ, h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : r - spec.nP < vs.length), Option.getD_some]
          rw [List.getElem_append_left (by simp [hpValsLen, hvsLen]; omega),
              List.getElem_append_right (by omega)]
          simp [hpValsLen]
        · simp only [σ, h1, h2, hrLt, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : r - (spec.nP + i) < xs.length), Option.getD_some]
          rw [List.getElem_append_right (by simp [hpValsLen, hvsLen]; omega)]
          simp [hpValsLen, hvsLen]
    have hConsAll : consList ((List.range (spec.nP + i + tl)).map σ) ρ =
        consList xs (consList vs (consList pVals ρ)) := by
      rw [hσRange, consList_append, consList_append]
    have hfvsAllInfo : ∀ (r : Nat) (fv : Expr md), fvsAll[r]? = some fv →
        ∃ (tyA : AnnotTerm),
          fv.fvarTypeD.fvarsBelow r ∧
          fv.fvarTypeD.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ r fv.fvarTypeD = some tyA ∧
          (r < spec.nP + i + tl →
            WellDenotedV V (consList xs (consList vs (consList pVals ρ)))
              (tyA.liftN (spec.nP + i + tl - r) 0) ∧
            σ r ∈ˢ interp V (consList xs (consList vs (consList pVals ρ)))
              (tyA.liftN (spec.nP + i + tl - r) 0)) := by
      intro r fv hfv
      by_cases h1 : r < spec.nP
      · rw [List.getElem?_append_left (by simp [h.g_params_len, hdfvsLen]; omega),
            List.getElem?_append_left (by rw [h.g_params_len]; exact h1)] at hfv
        have hpa : rb.paramAs[r]? = some (rb.paramAs[r]'(by rw [rb.hParamAsLen]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
        obtain ⟨_, hws, hlb, _, hden, hwd⟩ := rb.hParamsFvs r fv _ hfv hpa
        have hsatTake : Sat V (rb.paramAs.take r).reverse (consList (pVals.take r) ρ) :=
          sat_reverse_of_spineFit (spineFit_take hfit (by rw [rb.hParamAsLen]; omega))
        have hwdR : WellDenotedV V (consList (pVals.take r) ρ) (rb.paramAs[r]'(by rw [rb.hParamAsLen]; exact h1)) :=
          hwd _ hsatTake
        have hmemR : pVals[r]'(by omega) ∈ˢ interp V (consList (pVals.take r) ρ)
            (rb.paramAs[r]'(by rw [rb.hParamAsLen]; exact h1)) :=
          spineFit_getElem_mem hfit r (by rw [rb.hParamAsLen]; exact h1) (by omega)
        have hrest : consList xs (consList vs (consList pVals ρ)) =
            consList (pVals.drop r ++ vs ++ xs) (consList (pVals.take r) ρ) := by
          rw [consList_append, consList_append, ← consList_append (pVals.take r), List.take_append_drop]
        have hrestLen : (pVals.drop r ++ vs ++ xs).length = spec.nP + i + tl - r := by
          simp [hpValsLen, hvsLen, hxsLen]; omega
        refine ⟨rb.paramAs[r]'(by rw [rb.hParamAsLen]; exact h1), hws.fvarsBelow, hlb, hden, fun _ => ?_⟩
        rw [hrest, ← hrestLen]
        refine ⟨(wellDenotedV_liftN_consList _ _ _).mpr hwdR, ?_⟩
        rw [interp_liftN_consList]
        simpa [σ, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < pVals.length)] using hmemR
      · by_cases h2 : r < spec.nP + i
        · rw [List.getElem?_append_left (by simp [h.g_params_len, hdfvsLen]; omega),
              List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len,
              List.getElem?_take_of_lt (by omega)] at hfv
          have hrI : r - spec.nP < i := by omega
          have hfb : ctd.fBs[r - spec.nP]? = some (ctd.fBs[r - spec.nP]'(by rw [ctd.hfBsLen]; omega)) :=
            List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)
          obtain ⟨_, _, hlb, hws, hden⟩ := ctd.hfDoms (r - spec.nP) fv _ hfv hfb
          rw [show spec.nP + (r - spec.nP) = r by omega] at hws hden
          have hTyWd : WellDenotedV V (consList pVals ρ) (mkPisAV ctd.fBs _) := (ctd.hSem ρ pVals hfit).1
          have hvsTake : SpineFit (consList pVals ρ) ((ctd.fBs.take (r - spec.nP)).map (·.2.2)) (vs.take (r - spec.nP)) := by
            have hsp := spineFit_take hvs (i := r - spec.nP) (by simp [ctd.hfBsLen]; omega)
            rwa [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hrI)] at hsp
          have hvsTakeLen : (vs.take (r - spec.nP)).length = r - spec.nP := by simp [hvsLen]; omega
          have hdrop := wellDenotedV_mkPisAV_drop (as := vs.take (r - spec.nP))
            (by rw [hvsTakeLen, ctd.hfBsLen]; omega) hTyWd (by rw [hvsTakeLen]; exact hvsTake)
          rw [hvsTakeLen, List.drop_eq_getElem_cons (by rw [ctd.hfBsLen]; omega)] at hdrop
          have hwdR : WellDenotedV V (consList (vs.take (r - spec.nP)) (consList pVals ρ))
              (ctd.fBs[r - spec.nP]'(by rw [ctd.hfBsLen]; omega)).2.2 :=
            ⟨(WellDenoted_pi V _ _ _ _ _ ▸ hdrop.1).1, (AnnotValid_pi V _ _ _ _ _ ▸ hdrop.2).1⟩
          have hmemR : vs[r - spec.nP]'(by omega) ∈ˢ
              interp V (consList (vs.take (r - spec.nP)) (consList pVals ρ))
                (ctd.fBs[r - spec.nP]'(by rw [ctd.hfBsLen]; omega)).2.2 := by
            have hm := spineFit_getElem_mem hvs (r - spec.nP) (by simp [ctd.hfBsLen]; omega) (by omega)
            simp only [List.getElem_map, List.getElem_take] at hm
            exact hm
          have hrest : consList xs (consList vs (consList pVals ρ)) =
              consList (vs.drop (r - spec.nP) ++ xs) (consList (vs.take (r - spec.nP)) (consList pVals ρ)) := by
            rw [consList_append, ← consList_append (vs.take (r - spec.nP)), List.take_append_drop]
          have hrestLen : (vs.drop (r - spec.nP) ++ xs).length = spec.nP + i + tl - r := by
            simp [hvsLen, hxsLen]; omega
          refine ⟨(ctd.fBs[r - spec.nP]'(by rw [ctd.hfBsLen]; omega)).2.2, hws.fvarsBelow, hlb, hden, fun _ => ?_⟩
          rw [hrest, ← hrestLen]
          refine ⟨(wellDenotedV_liftN_consList _ _ _).mpr hwdR, ?_⟩
          rw [interp_liftN_consList]
          simpa [σ, h1, h2, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : r - spec.nP < vs.length)] using hmemR
        · rw [List.getElem?_append_right (by simp [h.g_params_len, hdfvsLen]; omega)] at hfv
          have hlen1 : (w.g.params ++ ctd.dfvs.take i).length = spec.nP + i := by
            simp [h.g_params_len, hdfvsLen]; omega
          rw [hlen1] at hfv
          have hqLt : r - (spec.nP + i) < tl := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
          have hfvB : xsB[r - (spec.nP + i)]? = some (xsB[r - (spec.nP + i)]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have hEqX := hXsEq (r - (spec.nP + i)) _ fv hfvB hfv
          have hxA : xDomAs[r - (spec.nP + i)]? = some (xDomAs[r - (spec.nP + i)]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have hdenB := hxDomDen (r - (spec.nP + i)) _ _ hfvB hxA
          have hden0 : denoteMeta m.acval env φ r fv.fvarTypeD = some (xDomAs[r - (spec.nP + i)]'(by omega)) := by
            have hrEq : spec.nP + i + (r - (spec.nP + i)) = r := by omega
            rw [hrEq] at hdenB
            exact (denoteMeta_of_exprEqPW hEqX).symm.trans hdenB
          have hlb0 : fv.fvarTypeD.looseBVarsBounded 0 = true :=
            (hEqX.looseBVarsBounded 0).symm.trans (hxsBLb _ (List.mem_of_getElem? hfvB))
          have hfb0 : fv.fvarTypeD.fvarsBelow r := by
            have hfbB := hxsBFb (r - (spec.nP + i)) _ hfvB
            rw [show spec.nP + i + (r - (spec.nP + i)) = r by omega] at hfbB
            exact (hEqX.fvarsBelow r).mp hfbB
          have hwdR := hxDomWd (r - (spec.nP + i)) _ hxA
          have hmemR : xs[r - (spec.nP + i)]'(by omega) ∈ˢ
              interp V (consList (xs.take (r - (spec.nP + i))) (consList vs (consList pVals ρ)))
                (xDomAs[r - (spec.nP + i)]'(by omega)) :=
            spineFit_getElem_mem hxs (r - (spec.nP + i)) (by omega) (by omega)
          have hrest : consList xs (consList vs (consList pVals ρ)) =
              consList (xs.drop (r - (spec.nP + i)))
                (consList (xs.take (r - (spec.nP + i))) (consList vs (consList pVals ρ))) := by
            rw [← consList_append (xs.take _), List.take_append_drop]
          have hrestLen : (xs.drop (r - (spec.nP + i))).length = spec.nP + i + tl - r := by
            simp [hxsLen]; omega
          refine ⟨xDomAs[r - (spec.nP + i)]'(by omega), hfb0, hlb0, hden0, fun h3 => ?_⟩
          rw [hrest, ← hrestLen]
          refine ⟨(wellDenotedV_liftN_consList _ _ _).mpr hwdR, ?_⟩
          rw [interp_liftN_consList]
          simpa [σ, h1, h2, h3, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : r - (spec.nP + i) < xs.length)] using hmemR
    have hfm₁All : FvarLeavesMatch fvsAll d₁ :=
      fvarLeavesMatch_mono_append (fvarLeavesMatch_mono_append hfm₁)
    have hfr₁ : Rules.Frame (spec.nP + i + tl) d₁ := by
      rw [← hfvsAllLen]
      exact ⟨fvarLeavesMatch_wscoped_of_fvarsBelow (fun r fv hfv => (hfvsAllInfo r fv hfv).choose_spec.1)
          fvsAll.length (fvarLeavesMatch_fvarsBelow hfm₁All) hfm₁All,
        hd₁Lb,
        fvarLeavesMatch_leavesBounded (fun r fv hfv => (hfvsAllInfo r fv hfv).choose_spec.2.1) hfm₁All⟩
    have hfr₂ : Rules.Frame (spec.nP + i + tl) d₂ := by
      rw [← hfvsAllLen]
      exact ⟨fvarLeavesMatch_wscoped_of_fvarsBelow (fun r fv hfv => (hfvsAllInfo r fv hfv).choose_spec.1)
          fvsAll.length (fvarLeavesMatch_fvarsBelow hfm₂) hfm₂,
        hlb₂,
        fvarLeavesMatch_leavesBounded (fun r fv hfv => (hfvsAllInfo r fv hfv).choose_spec.2.1) hfm₂⟩
    have hbv₁ : Term.bvarsBelow (spec.nP + i + tl) (a₁.liftN (i + tl) 0).erase :=
      denoteMeta_bvarsBelow m hfr₁.1 hfr₁.2.1 hden₁L
    have hbv₂ : Term.bvarsBelow (spec.nP + i + tl) a₂.erase :=
      denoteMeta_bvarsBelow m hfr₂.1 hfr₂.2.1 hden₂0
    have ha₁LiftWd : WellDenotedV V (consList xs (consList vs (consList pVals ρ))) (a₁.liftN (i + tl) 0) := by
      have h1 := (wellDenotedV_liftN_consList (vs ++ xs) (consList pVals ρ) a₁).mpr ha₁Wd
      rw [consList_append, List.length_append, hvsLen, hxsLen] at h1
      exact h1
    have hEq := defeq_pointwise_of_envModelM u.mp hde hfr₁ hfr₂ hden₁L hden₂0
      ((wellDenotedV_fvar_frame_iff_consList hbv₁ σ ρ).mpr (by rw [hConsAll]; exact ha₁LiftWd))
      ((wellDenotedV_fvar_frame_iff_consList hbv₂ σ ρ).mpr (by rw [hConsAll]; exact ha₂Wd))
      (fun l hl => by
        have hwsL : Expr.WScoped l.1 l.2 :=
          (List.mem_append.mp hl).elim
            (fun h1 => fvarLeaves_snd_wscoped hfr₁.1 l h1)
            (fun h2 => fvarLeaves_snd_wscoped hfr₂.1 l h2)
        have hfl : FvarLeavesMatch fvsAll d₁ ∧ FvarLeavesMatch fvsAll d₂ := ⟨hfm₁All, hfm₂⟩
        obtain ⟨fv, hget, hty⟩ :=
          (List.mem_append.mp hl).elim (fun h1 => hfl.1 l h1) (fun h2 => hfl.2 l h2)
        have hlLt : l.1 < spec.nP + i + tl := by
          have := (List.getElem?_eq_some_iff.mp hget).1; omega
        obtain ⟨tyA, _, hlb, hdenR, hwdMem⟩ := hfvsAllInfo l.1 fv hget
        obtain ⟨hwdL, hmemL⟩ := hwdMem hlLt
        have hdenL : denoteMeta m.acval env φ (spec.nP + i + tl) l.2 =
            some (tyA.liftN (spec.nP + i + tl - l.1) 0) := by
          have h1 := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed
            (spec.nP + i + tl - l.1) hwsL
          rw [show l.1 + (spec.nP + i + tl - l.1) = spec.nP + i + tl by omega] at h1
          rw [hty, hdenR, Option.map_some] at h1
          rwa [hty]
        have hbvL : Term.bvarsBelow (spec.nP + i + tl) (tyA.liftN (spec.nP + i + tl - l.1) 0).erase :=
          denoteMeta_bvarsBelow m (hwsL.mono (by omega)) (hty ▸ hlb) hdenL
        refine ⟨tyA.liftN (spec.nP + i + tl - l.1) 0, hdenL,
          (wellDenotedV_fvar_frame_iff_consList hbvL σ ρ).mpr (by rw [hConsAll]; exact hwdL), ?_⟩
        rw [interp_fvar_frame_eq_consList hbvL σ ρ, hConsAll]
        exact hmemL)
    rw [interp_fvar_frame_eq_consList hbv₁ σ ρ, interp_fvar_frame_eq_consList hbv₂ σ ρ, hConsAll] at hEq
    exact hEq.symm
  · -- Arm 3: `targetAbs` `J.defeq` at `spec.nP + k`
    have hd₂'Ws : Expr.WScoped spec.nP d₂' := by
      have h1 := fvarLeavesMatch_wscoped (fvs := w.g.params) (fun r fv hfv => by
        have hr : r < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp hfv).1
        exact (rb.hParamsFvs r fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hr))).2.1) hfm₂'
      rwa [h.g_params_len] at h1
    have hden₂' : denoteMeta m.acval env φ (spec.nP + i + tl) d₂' = some a₂ :=
      (denoteMeta_of_exprEqPW heq₂).symm.trans hden₂0
    have hweak := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed (i + tl) hd₂'Ws
    rw [show spec.nP + (i + tl) = spec.nP + i + tl by omega, hden₂'] at hweak
    obtain ⟨a₂₀, ha₂₀Den, ha₂Eq⟩ := Option.map_eq_some_iff.mp hweak.symm
    have ha₂₀Wd : WellDenotedV V (consList pVals ρ) a₂₀ := by
      have h1 : WellDenotedV V (consList (vs ++ xs) (consList pVals ρ)) (a₂₀.liftN (vs ++ xs).length 0) := by
        rw [consList_append, List.length_append, hvsLen, hxsLen, ha₂Eq]
        exact ha₂Wd
      exact (wellDenotedV_liftN_consList (vs ++ xs) (consList pVals ρ) a₂₀).mp h1
    have hMatch : RecClassMatchJ (rulesJW (md := md)) env spec w.memberSynTys w.g.params [] [d₁] [] [d₂'] := by
      refine ⟨rfl, fun _ => rfl, rfl, fun p hp => ?_⟩
      have hp0 : p = 0 := by simp at hp; exact hp
      subst hp0
      exact ⟨d₁, d₂', rfl, rfl, Or.inr ⟨d₂', ExprEqPW.refl d₂', hd₁Lb, hfm₁, hlb₂', hfm₂', hde⟩⟩
    have hEq := (recClassMatchJ_interp_eq u h φ rb hMatch hfit
      (DenoteMetaSpine.cons hden₁ .nil) (DenoteMetaSpine.cons ha₂₀Den .nil)
      (fun _ ha => by simp only [List.mem_singleton] at ha; subst ha; exact ha₁Wd)
      (fun _ ha => by simp only [List.mem_singleton] at ha; subst ha; exact ha₂₀Wd)).2
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
    have hLift₁ := interp_liftN_consList (V := V) a₁ (vs ++ xs) (consList pVals ρ)
    have hLift₂ := interp_liftN_consList (V := V) a₂₀ (vs ++ xs) (consList pVals ρ)
    rw [consList_append, List.length_append, hvsLen, hxsLen] at hLift₁ hLift₂
    rw [← ha₂Eq, hLift₂, hLift₁, hEq]

omit [SetTheory V] in
private theorem level_subst_nil : ∀ l : Level, l.subst [] [] = l
  | .zero => rfl
  | .succ l => by simp [Level.subst, level_subst_nil l]
  | .max a b => by simp [Level.subst, level_subst_nil a, level_subst_nil b]
  | .imax a b => by simp [Level.subst, level_subst_nil a, level_subst_nil b]
  | .param _ => rfl

omit [SetTheory V] in
private theorem exprEqPW_instantiateLevelParams_nil :
    ∀ e : Expr md, ExprEqPW (e.instantiateLevelParams [] []) e
  | .bvar _ | .lit _ => rfl
  | .fvar _ _ => rfl
  | .sort u => by intro φ; simp [level_subst_nil]
  | .const _ us => by
    refine ⟨rfl, by simp, fun φ => ?_⟩
    simp [List.map_congr_left (fun u _ => level_subst_nil u)]
  | .app f a => ⟨exprEqPW_instantiateLevelParams_nil f, exprEqPW_instantiateLevelParams_nil a⟩
  | .lam t b mb => ⟨exprEqPW_instantiateLevelParams_nil t, exprEqPW_instantiateLevelParams_nil b,
      fun φ => Ix.Kernel.Model.pwBit_substPW φ [] [] mb.pw⟩
  | .forallE t b mb => ⟨exprEqPW_instantiateLevelParams_nil t, exprEqPW_instantiateLevelParams_nil b,
      fun φ => Ix.Kernel.Model.pwBit_substPW φ [] [] mb.pw⟩
  | .letE t v b _ => ⟨exprEqPW_instantiateLevelParams_nil t, exprEqPW_instantiateLevelParams_nil v,
      exprEqPW_instantiateLevelParams_nil b⟩
  | .proj _ _ s => ⟨rfl, rfl, exprEqPW_instantiateLevelParams_nil s⟩

omit [SetTheory V] in
private theorem ExprEqPW.uReplaceFVars_self (f : Nat → Option (Expr md)) :
    ∀ {e₁ e₂ : Expr md}, ExprEqPW e₁ e₂ → ExprEqPW (uReplaceFVars f e₁) (uReplaceFVars f e₂)
  | .bvar _, .bvar _, h => by cases h; exact rfl
  | .fvar i _, .fvar j _, h => by
    cases h; simp only [uReplaceFVars]
    cases f i with
    | none => exact rfl
    | some r => exact ExprEqPW.refl r
  | .sort _, .sort _, h => h
  | .const _ _, .const _ _, h => h
  | .lit _, .lit _, h => h
  | .app _ _, .app _ _, h => ⟨ExprEqPW.uReplaceFVars_self f h.1, ExprEqPW.uReplaceFVars_self f h.2⟩
  | .lam _ _ _, .lam _ _ _, h => ⟨ExprEqPW.uReplaceFVars_self f h.1, ExprEqPW.uReplaceFVars_self f h.2.1, h.2.2⟩
  | .forallE _ _ _, .forallE _ _ _, h => ⟨ExprEqPW.uReplaceFVars_self f h.1, ExprEqPW.uReplaceFVars_self f h.2.1, h.2.2⟩
  | .letE _ _ _ _, .letE _ _ _ _, h => ⟨ExprEqPW.uReplaceFVars_self f h.1, ExprEqPW.uReplaceFVars_self f h.2.1, ExprEqPW.uReplaceFVars_self f h.2.2⟩
  | .proj _ _ _, .proj _ _ _, h => ⟨h.1, h.2.1, ExprEqPW.uReplaceFVars_self f h.2.2⟩
  | .bvar _, .fvar _ _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _ _, h | .bvar _, .forallE _ _ _, h | .bvar _, .letE _ _ _ _, h | .bvar _, .lit _, h | .bvar _, .proj _ _ _, h
  | .fvar _ _, .bvar _, h | .fvar _ _, .sort _, h | .fvar _ _, .const _ _, h | .fvar _ _, .app _ _, h
  | .fvar _ _, .lam _ _ _, h | .fvar _ _, .forallE _ _ _, h | .fvar _ _, .letE _ _ _ _, h | .fvar _ _, .lit _, h | .fvar _ _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _ _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _ _, h | .sort _, .forallE _ _ _, h | .sort _, .letE _ _ _ _, h | .sort _, .lit _, h | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _ _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _ _, h | .const _ _, .forallE _ _ _, h | .const _ _, .letE _ _ _ _, h | .const _ _, .lit _, h | .const _ _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _ _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _ _, h | .app _ _, .forallE _ _ _, h | .app _ _, .letE _ _ _ _, h | .app _ _, .lit _, h | .app _ _, .proj _ _ _, h
  | .lam _ _ _, .bvar _, h | .lam _ _ _, .fvar _ _, h | .lam _ _ _, .sort _, h | .lam _ _ _, .const _ _, h
  | .lam _ _ _, .app _ _, h | .lam _ _ _, .forallE _ _ _, h | .lam _ _ _, .letE _ _ _ _, h | .lam _ _ _, .lit _, h | .lam _ _ _, .proj _ _ _, h
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h | .forallE _ _ _, .const _ _, h
  | .forallE _ _ _, .app _ _, h | .forallE _ _ _, .lam _ _ _, h | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .proj _ _ _, h
  | .letE _ _ _ _, .bvar _, h | .letE _ _ _ _, .fvar _ _, h | .letE _ _ _ _, .sort _, h | .letE _ _ _ _, .const _ _, h
  | .letE _ _ _ _, .app _ _, h | .letE _ _ _ _, .lam _ _ _, h | .letE _ _ _ _, .forallE _ _ _, h | .letE _ _ _ _, .lit _, h | .letE _ _ _ _, .proj _ _ _, h
  | .lit _, .bvar _, h | .lit _, .fvar _ _, h | .lit _, .sort _, h | .lit _, .const _ _, h
  | .lit _, .app _ _, h | .lit _, .lam _ _ _, h | .lit _, .forallE _ _ _, h | .lit _, .letE _ _ _ _, h | .lit _, .proj _ _ _, h
  | .proj _ _ _, .bvar _, h | .proj _ _ _, .fvar _ _, h | .proj _ _ _, .sort _, h | .proj _ _ _, .const _ _, h
  | .proj _ _ _, .app _ _, h | .proj _ _ _, .lam _ _ _, h | .proj _ _ _, .forallE _ _ _, h | .proj _ _ _, .letE _ _ _ _, h | .proj _ _ _, .lit _, h =>
    False.elim h


/-- Shared back-substitution bridge for BOTH Regime 2 (Root) and Regime 3 (Aux):
from a `PosTeleD` derivation on `cur` at depth `base` whose hole back-substitution equals `ctd.x.tyD`,
every field `i < ctd.x.nF` has back-substituted normal form `nfBack_i` well-scoped, `lb0`,
denoted to `nfBA_i`, `WellDenotedV`, and interpreting identically to `(ctd.fBs.getD i default).2.2`. -/
private theorem posTeleD_nfBack_wd_interp {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    {ctx : PosCtx md} {base mH : Nat} {cur tyC : Expr md} {sC : Level}
    {ords : List Bool} {domNfs resArgs targets : List (Expr md)}
    {Δ_base : List AnnotTerm} {holeVs : (Nat → V) → List V → List V}
    (hbaseGe : spec.nP ≤ base)
    (hΔLen : Δ_base.length = base)
    (hTargLen : targets.length = base - spec.nP)
    (hHoleVsLen : ∀ ρ pVals, SpineFit ρ rb.paramAs pVals → (holeVs ρ pVals).length = base - spec.nP)
    (hCurFr : Rules.Frame base cur)
    (hCurCtx : CtxOk u.mp.base2 φ base Δ_base cur)
    (hCurInf : (rulesJW (md := md)).infer env base cur tyC)
    (_hCurSort : (rulesJW (md := md)).sort env base tyC sC)
    (hPT : PosTeleD (rulesJW (md := md)) env ctx base ctd.x.nF 0 cur ords domNfs mH resArgs)
    (hBackCur : ExprEqPW (uReplaceFVars (recNfBackMap spec.nP base targets []) cur) ctd.x.tyD)
    (hSatBase : ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
      Sat V Δ_base (consList (holeVs ρ pVals) (consList pVals ρ)))
    (hTargets : ∀ r, r < base - spec.nP → ∃ targ targA,
      targets[r]? = some targ ∧
      Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
      denoteMeta u.mp.base2.acval env φ spec.nP targ = some targA ∧
      ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
        WellDenotedV V (consList pVals ρ) targA ∧
        interp V (consList pVals ρ) targA = (holeVs ρ pVals).getD r pt)
    {i : Nat} (hi : i < ctd.x.nF) :
    let nfBack := uReplaceFVars (recNfBackMap spec.nP base targets ctd.dfvs) (domNfs.getD i default)
    Expr.WScoped (spec.nP + i) nfBack ∧
    nfBack.looseBVarsBounded 0 = true ∧
    ∃ nfBA : AnnotTerm,
      denoteMeta u.mp.base2.acval env φ (spec.nP + i) nfBack = some nfBA ∧
      ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
        ∀ (vs : List V), SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs →
          WellDenotedV V (consList vs (consList pVals ρ)) nfBA ∧
          interp V (consList vs (consList pVals ρ)) (ctd.fBs.getD i default).2.2 =
            interp V (consList vs (consList pVals ρ)) nfBA := by
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  obtain ⟨curA, hcurDen⟩ := hJ.accepted φ hCurInf hCurFr.1 hCurFr.2.1 hCurFr.2.2
  obtain ⟨tyCA, htyCDen⟩ := hJ.reads φ hCurInf hCurFr.1 hCurFr.2.1 hCurFr.2.2 hCurCtx hcurDen
  obtain ⟨hcurGr, _, _⟩ := hJ.infer φ hCurInf hCurFr.1 hCurFr.2.1 hCurFr.2.2 hCurCtx hcurDen htyCDen
  obtain ⟨abD, hdB, domAs, nfAs, resAs, hcurEq, habMap, hdomLen, hnfLen, _, hFieldsEq, hStep, _⟩ :=
    posTeleD_redJ_graded hJ hPT hCurFr hCurCtx hcurDen hcurGr
  have habDLen : abD.length = ctd.x.nF := by
    have := congrArg List.length habMap; simpa [hdomLen] using this
  -- Build total parameter+target map `f₀'` agreeing with `recNfBackMap spec.nP base targets []` up to `ExprEqPW`
  let f₀' : Nat → Option (Expr md) := fun r =>
    if r < spec.nP then w.g.params[r]? else targets[r - spec.nP]?
  let ra₀ : Nat → AnnotTerm := fun r =>
    if hr : r < spec.nP then .bvar (spec.nP - 1 - r)
    else if hr2 : r < base then (hTargets (r - spec.nP) (by omega)).choose_spec.choose
    else default
  have hf₀'Ok : ∀ r, r < base → ∃ res,
      f₀' r = some res ∧ Expr.WScoped spec.nP res ∧ res.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ spec.nP res = some (ra₀ r) := by
    intro r hr
    by_cases h1 : r < spec.nP
    · have hfv : w.g.params[r]? = some (w.g.params[r]'(by rw [h.g_params_len]; exact h1)) :=
        List.getElem?_eq_getElem (by rw [h.g_params_len]; exact h1)
      have hpa : rb.paramAs[r]? = some (rb.paramAs[r]'(by rw [rb.hParamAsLen]; exact h1)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
      obtain ⟨⟨dom, hfvEq⟩, hws, _, _, _, _⟩ := rb.hParamsFvs r _ _ hfv hpa
      rw [hfvEq] at hws; simp only [Expr.fvarTypeD] at hws
      refine ⟨w.g.params[r]'(by rw [h.g_params_len]; exact h1),
        by dsimp only [f₀']; simp only [h1, ↓reduceIte, hfv],
        by rw [hfvEq]; simp only [Expr.WScoped]; exact ⟨h1, hws⟩,
        by rw [hfvEq]; rfl, ?_⟩
      dsimp only [ra₀]; rw [dif_pos h1, hfvEq]; simp [denoteMeta]
    · have hr2 : r - spec.nP < base - spec.nP := by omega
      have hspec := (hTargets (r - spec.nP) hr2).choose_spec.choose_spec
      refine ⟨(hTargets (r - spec.nP) hr2).choose, ?_, hspec.2.1, hspec.2.2.1, ?_⟩
      · dsimp only [f₀']
        split
        · contradiction
        · exact hspec.1
      · dsimp only [ra₀]; rw [dif_neg h1, dif_pos hr]
        exact hspec.2.2.2.1
  have hf₀'All : ∀ r res, f₀' r = some res → Expr.WScoped spec.nP res ∧ res.looseBVarsBounded 0 = true := by
    intro r res hres
    by_cases h1 : r < spec.nP
    · dsimp only [f₀'] at hres; simp only [h1, ↓reduceIte] at hres
      obtain ⟨r', hr', hws, hlb, _⟩ := hf₀'Ok r (by omega)
      dsimp only [f₀'] at hr'; simp only [h1, ↓reduceIte] at hr'
      rw [hres] at hr'; cases hr'; exact ⟨hws, hlb⟩
    · dsimp only [f₀'] at hres; simp only [h1, ↓reduceIte] at hres
      have hr2 : r - spec.nP < base - spec.nP := by
        have := (List.getElem?_eq_some_iff.mp hres).1; omega
      obtain ⟨r', hr', hws, hlb, _⟩ := hf₀'Ok r (by omega)
      dsimp only [f₀'] at hr'; simp only [h1, ↓reduceIte] at hr'
      rw [hres] at hr'; cases hr'; exact ⟨hws, hlb⟩
  have hCurFvs : ∀ r ty, (r, ty) ∈ cur.fvarLeaves → r < base :=
    fun r ty hm => Expr.fvarLeaves_fst_lt hCurFr.1 (r, ty) hm
  have hCurEqPW : ExprEqPW (uReplaceFVars f₀' (cur.instantiateLevelParams [] [])) ctd.x.tyD := by
    refine ExprEqPW.trans (ExprEqPW.uReplaceFVars_self f₀' (exprEqPW_instantiateLevelParams_nil cur)) ?_
    refine ExprEqPW.trans (uReplaceFVars_exprEqPW_of_agree (M := base) (fun r hr => ?_) hCurFvs) hBackCur
    by_cases h1 : r < spec.nP
    · have hfv : w.g.params[r]? = some (w.g.params[r]'(by rw [h.g_params_len]; exact h1)) :=
        List.getElem?_eq_getElem (by rw [h.g_params_len]; exact h1)
      have hpa : rb.paramAs[r]? = some (rb.paramAs[r]'(by rw [rb.hParamAsLen]; exact h1)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
      obtain ⟨⟨dom, hfvEq⟩, _, _, _, _, _⟩ := rb.hParamsFvs r _ _ hfv hpa
      refine Or.inr (Or.inl ⟨by simp only [recNfBackMap, h1, ↓reduceIte], dom,
        by dsimp only [f₀']; simp only [h1, ↓reduceIte, hfv, hfvEq]⟩)
    · have hr2 : r - spec.nP < base - spec.nP := by omega
      have ht := (hTargets (r - spec.nP) hr2).choose_spec.choose_spec.1
      refine Or.inr (Or.inr (Or.inr ⟨(hTargets (r - spec.nP) hr2).choose,
        (hTargets (r - spec.nP) hr2).choose, ?_, ?_, ExprEqPW.refl _⟩))
      · dsimp only [f₀']; simp only [h1, ↓reduceIte]; exact ht
      · simp only [recNfBackMap, h1, hr, ↓reduceIte]; exact ht
  obtain ⟨fvsB', bres', hopB', _, _⟩ := ExprEqPW.openPis hCurEqPW.symm ctd.hopD
  let resAC := AnnotTerm.mkAppN
    (m.acval cd.ci.ind (Level.substFn φ cd.cvC.levelParams cd.ci.lvls)) (ctd.resParAs ++ ctd.resIdxAs)
  have hCurDen' : denoteMeta m.acval env φ spec.nP (uReplaceFVars f₀' (cur.instantiateLevelParams [] [])) =
      some (mkPisAV ctd.fBs resAC) :=
    (denoteMeta_of_exprEqPW hCurEqPW).trans ctd.hTyDDen
  have hcurDen' : denoteMeta m.acval env (Level.substFn φ [] []) base cur =
      some (mkPisAV abD (AnnotTerm.mkAppN hdB resAs)) := by
    simpa [Level.substFn, hcurEq] using hcurDen
  have ⟨hPisAgree, _⟩ := denoteMeta_uReplaceFVars_pis_agree (lps := []) (us := []) m
    habDLen ctd.hfBsLen hopB' hCurFvs hf₀'Ok hf₀'All rfl hcurDen' hCurDen'
  -- Extract step `i` from `hStep`
  obtain ⟨nf_i, nfa_i, hnfGet, hnfaGet, hnfDen, hnfFr, hnfGr⟩ := hStep i hi
  rw [Nat.add_zero] at hnfDen hnfFr
  have hnfDef : domNfs.getD i default = nf_i := by rw [List.getD_eq_getElem?_getD, hnfGet]; rfl
  -- Back-substitution map `f_i` at depth `base + i` → `spec.nP + i`
  let f_i := recNfBackMap spec.nP base targets ctd.dfvs
  let ra_i : Nat → AnnotTerm := fun r =>
    if hr1 : r < spec.nP then .bvar (spec.nP + i - 1 - r)
    else if hr2 : r < base then
      ((hTargets (r - spec.nP) (by omega)).choose_spec.choose).liftN i 0
    else .bvar (i - 1 - (r - base))
  have hdfvsLen : ctd.dfvs.length = ctd.x.nF := openPisAtFvars_length ctd.hopD
  have hf_iOk : ∀ r, r < base + i →
      (f_i r = none ∧ r < spec.nP + i ∧ ra_i r = .bvar (spec.nP + i - 1 - r)) ∨
      (∃ res, f_i r = some res ∧ Expr.WScoped (spec.nP + i) res ∧ res.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ (spec.nP + i) res = some (ra_i r)) := by
    intro r hr
    by_cases h1 : r < spec.nP
    · exact Or.inl ⟨by simp [f_i, recNfBackMap, h1], by omega, by simp [ra_i, h1]⟩
    · by_cases h2 : r < base
      · have hr2 : r - spec.nP < base - spec.nP := by omega
        have hspec := (hTargets (r - spec.nP) hr2).choose_spec.choose_spec
        refine Or.inr ⟨(hTargets (r - spec.nP) hr2).choose,
          by simp only [f_i, recNfBackMap, h1, h2, ↓reduceIte]; exact hspec.1,
          hspec.2.1.mono (by omega), hspec.2.2.1, ?_⟩
        simp only [ra_i, h1, h2, ↓reduceDIte]
        have hw := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed i hspec.2.1
        rw [hspec.2.2.2.1, Option.map_some] at hw; exact hw
      · have hr3 : r - base < i := by omega
        have hfv : ctd.dfvs[r - base]? = some (ctd.dfvs[r - base]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have hfb : ctd.fBs[r - base]? = some (ctd.fBs[r - base]'(by rw [ctd.hfBsLen]; omega)) :=
          List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)
        obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? ctd.hopD hfv
        obtain ⟨_, _, _, hwsDom, _⟩ := ctd.hfDoms (r - base) _ _ hfv hfb
        rw [hfvEq] at hwsDom; simp only [Expr.fvarTypeD] at hwsDom
        refine Or.inr ⟨ctd.dfvs[r - base]'(by omega),
          by simp only [f_i, recNfBackMap, h1, h2, ↓reduceIte, hfv],
          by rw [hfvEq]; simp only [Expr.WScoped]; exact ⟨by omega, hwsDom.mono (by omega)⟩,
          by rw [hfvEq]; rfl, ?_⟩
        simp only [ra_i, h1, h2, ↓reduceDIte, hfvEq, denoteMeta, Option.some.injEq]
        congr 1; omega
  have hf_iAll : ∀ r res, f_i r = some res → res.looseBVarsBounded 0 = true := by
    intro r res hres
    simp only [f_i, recNfBackMap] at hres
    split at hres
    · exact nomatch hres
    · split at hres
      · have hr2 : r - spec.nP < base - spec.nP := by omega
        have hspec := (hTargets (r - spec.nP) hr2).choose_spec.choose_spec
        rw [hspec.1] at hres; cases hres; exact hspec.2.2.1
      · obtain ⟨_, hEq⟩ := openPisAtFvars_getElem? ctd.hopD hres
        rw [hEq]; rfl
  have hnfWsBack : Expr.WScoped (spec.nP + i) (uReplaceFVars f_i nf_i) := by
    let f_i' : Nat → Option (Expr md) := fun r => if r < base + i then f_i r else none
    have heqF : uReplaceFVars f_i nf_i = uReplaceFVars f_i' nf_i :=
      uReplaceFVars_eq_of_eq_on (M := base + i) (fun r hr => by simp [f_i', hr])
        (fun r ty hm => Expr.fvarLeaves_fst_lt hnfFr.1 (r, ty) hm)
    rw [heqF]
    refine uReplaceFVars_wscoped (d := spec.nP + i) (f := f_i') ?_ ?_
    · intro r res hres
      by_cases hr : r < base + i
      · simp only [f_i', hr, ↓reduceIte] at hres
        rcases hf_iOk r hr with ⟨hnone, _, _⟩ | ⟨res', hsome, hws', _, _⟩
        · rw [hnone] at hres; exact nomatch hres
        · rw [hsome] at hres; cases hres; exact hws'
      · simp only [f_i', hr, ↓reduceIte] at hres; exact nomatch hres
    · intro r ty hm hnone
      have hrLt : r < base + i := Expr.fvarLeaves_fst_lt hnfFr.1 (r, ty) hm
      simp only [f_i', hrLt, ↓reduceIte] at hnone
      rcases hf_iOk r hrLt with ⟨_, hlt, _⟩ | ⟨_, hsome, _, _, _⟩
      · exact ⟨hlt, fvarLeaves_snd_wscoped hnfFr.1 (r, ty) hm⟩
      · rw [hsome] at hnone; exact nomatch hnone
  have hnfLbBack : (uReplaceFVars f_i nf_i).looseBVarsBounded 0 = true :=
    uReplaceFVars_looseBVarsBounded hf_iAll hnfFr.2.1
  obtain ⟨nfBA, hnfBADen0, hnfBASem⟩ := denoteMeta_uReplaceFVars_wd_interp u.mp (lps := []) (us := [])
    nf_i (base + i) (spec.nP + i) f_i ra_i nfa_i
    (fun r ty hm => Expr.fvarLeaves_fst_lt hnfFr.1 (r, ty) hm)
    hf_iOk hf_iAll (by simpa [Level.substFn] using hnfDen)
  have hnfBADen : denoteMeta m.acval env φ (spec.nP + i) (uReplaceFVars f_i nf_i) = some nfBA :=
    (denoteMeta_of_exprEqPW (ExprEqPW.uReplaceFVars_self f_i (exprEqPW_instantiateLevelParams_nil nf_i))).symm.trans hnfBADen0
  refine ⟨hnfDef ▸ hnfWsBack, hnfDef ▸ hnfLbBack, nfBA, hnfDef ▸ hnfBADen, fun ρ pVals hfit vs hvs => ?_⟩
  have hpValsLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
  have hHvsLen : (holeVs ρ pVals).length = base - spec.nP := hHoleVsLen ρ pVals hfit
  have hvsLen : vs.length = i := by
    have h1 := SpineFit.length_eq hvs
    have hiLe : i ≤ ctd.fBs.length := by rw [ctd.hfBsLen]; omega
    simp [List.length_take, Nat.min_eq_left hiLe] at h1; exact h1
  let σ_base := consList (holeVs ρ pVals) (consList pVals ρ)
  let σ_p := consList pVals ρ
  have hσ₀Agree : ∀ r, r < base → σ_base (base - 1 - r) = interp V σ_p (ra₀ r) := by
    intro r hr
    by_cases h1 : r < spec.nP
    · simp only [ra₀, h1, ↓reduceDIte, interp_bvar, σ_base, σ_p]
      rw [consList_get_ge _ _ _ (by omega), hHvsLen,
        show base - 1 - r - (base - spec.nP) = spec.nP - 1 - r by omega]
    · simp only [ra₀, h1, hr, ↓reduceDIte, σ_base]
      have hspec := (hTargets (r - spec.nP) (by omega)).choose_spec.choose_spec
      rw [(hspec.2.2.2.2 ρ pVals hfit).2,
        show base - 1 - r = (holeVs ρ pVals).length - 1 - (r - spec.nP) by omega,
        consList_getElem _ _ (r - spec.nP) (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r - spec.nP < (holeVs ρ pVals).length)]
  have hDomEqAt := (hPisAgree hσ₀Agree).2
  have hDomSpTake : ∀ (m : Nat), m ≤ i →
      SpineFit σ_base (domAs.take m) (vs.take m) := by
    intro m
    induction m with
    | zero => intro _; trivial
    | succ m ih =>
      intro hm
      have hmLt : m < i := by omega
      have hprev := ih (by omega)
      have hspTake : SpineFit σ_p ((ctd.fBs.take m).map (·.2.2)) (vs.take m) := by
        have h1 := spineFit_take hvs (i := m) (by simp [ctd.hfBsLen]; omega)
        rwa [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hmLt)] at h1
      have hvMem := spineFit_getElem_mem hvs m (by simp [ctd.hfBsLen]; omega) (by omega)
      simp only [List.getElem_map, List.getElem_take] at hvMem
      have hF_A : (abD.map (·.2.2))[m]? = some (domAs[m]'(by omega)) := by
        rw [habMap]; exact List.getElem?_eq_getElem (by omega)
      have hF_B : (ctd.fBs.map (·.2.2))[m]? = some (ctd.fBs[m]'(by rw [ctd.hfBsLen]; omega)).2.2 := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)]; rfl
      have hEqM := hDomEqAt m _ _ hF_A hF_B (vs.take m) (by simp [hvsLen]; omega)
      rw [← hEqM] at hvMem
      have hdt : domAs.take (m + 1) = domAs.take m ++ [domAs[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hvt : vs.take (m + 1) = vs.take m ++ [vs[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [hdt, hvt]
      exact hprev.append ⟨hvMem, trivial⟩
  have hvsDomFit : SpineFit σ_base (domAs.take i) vs := by
    simpa [List.take_of_length_le (by omega : vs.length ≤ i)] using hDomSpTake i (Nat.le_refl i)
  have hSatFull : Sat V ((domAs.take i).reverse ++ Δ_base) (consList vs σ_base) := by
    have h1 := sat_reverse_of_spineFit hvsDomFit
    have hsatB := hSatBase ρ pVals hfit
    -- Combine `Sat V (domAs.take i).reverse (consList vs σ_base)` and `Sat V Δ_base σ_base`
    have hApp : ∀ (A B : List AnnotTerm) (xs' : List V) (τ : Nat → V),
        A.length = xs'.length → Sat V A (consList xs' τ) → Sat V B τ → Sat V (A ++ B) (consList xs' τ) := by
      intro A B xs' τ hlen hA hB k F hk
      by_cases hkA : k < A.length
      · rw [List.getElem?_append_left hkA] at hk
        exact hA k F hk
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hkA)] at hk
        have hstep := hB (k - A.length) F hk
        have hsh : (fun j => consList xs' τ (j + k + 1)) = (fun j => τ (j + (k - A.length) + 1)) := by
          funext j; rw [consList_get_ge _ _ _ (by omega), hlen]; congr 1; omega
        have hget : consList xs' τ k = τ (k - A.length) := by
          rw [consList_get_ge _ _ _ (by omega), hlen]
        rw [hget, hsh]; exact hstep
    exact hApp _ _ vs σ_base (by simp [hdomLen, hvsLen]; omega) h1 hsatB
  have hσiAgree : ∀ r, r < base + i →
      WellDenotedV V (consList vs σ_p) (ra_i r) ∧
      (consList vs σ_base) (base + i - 1 - r) = interp V (consList vs σ_p) (ra_i r) := by
    intro r hr
    by_cases h1 : r < spec.nP
    · simp only [ra_i, h1, ↓reduceDIte, interp_bvar]
      refine ⟨by unfold WellDenotedV; simp, ?_⟩
      rw [consList_get_ge _ _ _ (by omega), consList_get_ge _ _ _ (by omega), hvsLen]
      dsimp only [σ_base]
      rw [consList_get_ge _ _ _ (by omega), hHvsLen]
      congr 1; omega
    · by_cases h2 : r < base
      · simp only [ra_i, h1, h2, ↓reduceDIte]
        have hspec := (hTargets (r - spec.nP) (by omega)).choose_spec.choose_spec
        obtain ⟨hwdT, heqT⟩ := hspec.2.2.2.2 ρ pVals hfit
        refine ⟨by rw [← hvsLen]; exact (wellDenotedV_liftN_consList vs σ_p _).mpr hwdT, ?_⟩
        rw [← hvsLen, interp_liftN_consList, heqT, consList_get_ge _ _ _ (by omega), hvsLen]
        dsimp only [σ_base]
        rw [show base + i - 1 - r - i = (holeVs ρ pVals).length - 1 - (r - spec.nP) by omega,
          consList_getElem _ _ (r - spec.nP) (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r - spec.nP < (holeVs ρ pVals).length)]
      · simp only [ra_i, h1, h2, ↓reduceDIte, interp_bvar]
        refine ⟨by unfold WellDenotedV; simp, ?_⟩
        rw [show base + i - 1 - r = vs.length - 1 - (r - base) by omega,
          consList_getElem _ _ (r - base) (by omega),
          show i - 1 - (r - base) = vs.length - 1 - (r - base) by omega,
          consList_getElem _ _ (r - base) (by omega)]
  obtain ⟨hWdIff, hInterpEq⟩ := hnfBASem (consList vs σ_base) (consList vs σ_p) hσiAgree
  have hwdNfA : WellDenotedV V (consList vs σ_base) nfa_i := hnfGr (consList vs σ_base) hSatFull
  have hEqFields : interp V (consList vs σ_base) (domAs[i]'(by omega)) =
      interp V (consList vs σ_base) nfa_i :=
    FieldsEqOn.interp_eq_of_spineFit hFieldsEq (hSatBase ρ pVals hfit) i _ _ vs
      (List.getElem?_eq_getElem (by omega)) hnfaGet hvsDomFit
  have hEqDom : interp V (consList vs σ_base) (domAs[i]'(by omega)) =
      interp V (consList vs σ_p) (ctd.fBs.getD i default).2.2 := by
    have hF_A : (abD.map (·.2.2))[i]? = some (domAs[i]'(by omega)) := by
      rw [habMap]; exact List.getElem?_eq_getElem (by omega)
    have hF_B : (ctd.fBs.map (·.2.2))[i]? = some (ctd.fBs.getD i default).2.2 := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)]; rfl
    exact hDomEqAt i _ _ hF_A hF_B vs hvsLen
  exact ⟨hWdIff.mpr hwdNfA, hEqDom.symm.trans (hEqFields.trans hInterpEq.symm)⟩


/-- Construct `ClassDatum` for every class `c < w.g.cls.length`.
Root classes `c < k` use `classDatum_root_exists`; auxiliary outside container classes
`k ≤ c < K` derive `dsAs`, `hDsSp`, and `hDsFit` directly from `h.aux_seeds c` and
`rootPosFrame_exists` via `denoteMeta_uReplaceFVars_wd_interp`. -/
theorem classDatum_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c : Nat} (hc : c < w.g.cls.length) :
    Nonempty (ClassDatum u h φ rb c) := by
  by_cases hck : c < spec.members.length
  · exact classDatum_root_exists u h φ rb hck
  · have hckGe : spec.members.length ≤ c := Nat.le_of_not_lt hck
    let m := u.mp.base2
    let hJ := judgeSoundW_rulesJW u.mp
    let k := spec.members.length
    obtain ⟨mSlot, hMSlot, hMSlotLt, _⟩ := h.motive_slots c hc
    have hCtxOfParams : ∀ {e : Expr md}, FvarLeavesMatch w.g.params e →
        CtxOk m φ spec.nP rb.paramAs.reverse e := by
      intro e hfm
      have hPre := fvarLeavesMatch_ctxOkPrefix (m := m) (φ := φ)
        (fvs := w.g.params) (As := rb.paramAs)
        (by rw [rb.hParamAsLen, h.g_params_len])
        (fun i fv a hfv ha => by
          obtain ⟨_, hws, _, _, hden, hwd⟩ := rb.hParamsFvs i fv a hfv ha
          exact ⟨hws, hden, hwd⟩) hfm
      rw [h.g_params_len] at hPre
      exact hPre.toCtxOk
    obtain ⟨ci, cvC, capsC, instTy, ibs, sC, hci, _, hneQ, _, hFind, hLvlsLen, hNParams,
      hDsLen, hDsMeta, hFT, hInstTy, hInstStrip, hsCEv, hCtorsLen0, hCtorsInf, _⟩ :=
      h.aux_classes c hckGe hc
    obtain ⟨D, mc, hDCanon, hDin, _, hmc, hInd⟩ :=
      findLfpFor_exists u hFind hneQ
    obtain ⟨hClause, hStored, hReads, hCtorReads⟩ := u.lfp_ok D hDin
    have hOwn : LfpOwn env D := u.lfpCover.own D hDin
    have hDlen : D.names.length = D.k := u.lfpCover.len D hDin
    have hDwid : D.N = D.k := u.lfpCover.wid D hDin
    let ψ := Level.substFn φ cvC.levelParams ci.lvls
    have hFormerSort := hOwn.formerSort mc hmc cvC capsC (hInd.symm ▸ hFind)
      cvC.levelParams ci.lvls ci.ds instTy ci.nIdx ibs sC rfl hLvlsLen
      (hDsLen.trans hNParams) hInstTy hInstStrip
    have hWaux : D.w ψ = spec.resSort.eval φ := by
      have h1 := (hFormerSort.2 φ).1
      rw [hsCEv φ] at h1
      exact h1.symm
    have hNIdxAux : ci.nIdx = (D.ids mc ψ).length := (hFormerSort.2 φ).2
    have hDsW : ∀ d ∈ ci.ds, Expr.WScoped spec.nP d ∧ d.looseBVarsBounded 0 = true ∧
        FvarLeavesMatch w.g.params d := fun d hd => by
      obtain ⟨hlb, hws, hfm, _⟩ := hDsMeta d hd
      exact ⟨hws, hlb, hfm⟩
    have hLbOfFm : ∀ {e : Expr md}, FvarLeavesMatch w.g.params e → Expr.LeavesBounded e :=
      fun hfm => fvarLeavesMatch_leavesBounded (fun i fv hfv => by
        have hi : i < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp hfv).1
        exact (rb.hParamsFvs i fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi))).2.2.1) hfm
    -- Unpack `h.aux_seeds c` to read `pArgs` at `spec.posCtx.hi` and transport to `ci.ds` at `spec.nP`.
    obtain ⟨ci', cvC', capsC', holes0, pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc,
      hci', hFind', _, _, _, _, hHolesLen, hHolesOk, _, hpArgsOk, hpArgsLen, hpArgsBack,
      _, hGrpIff, _, _, hcLocLt, _, _, ⟨tyF, hInf0⟩, hMems⟩ := h.aux_seeds c hckGe hc
    rw [hci] at hci'; cases hci'
    rw [hFind] at hFind'
    simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFind'
    obtain ⟨rfl, rfl⟩ := hFind'
    have rpf : RootPosFrame u h φ rb holes0 :=
      Classical.choice (rootPosFrame_exists u h φ rb hHolesLen hHolesOk)
    have hPosHi : spec.posCtx.hi = spec.nP + k := by
      simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
        UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs, k]
    have hAllEq : capsC.all = D.names :=
      u.lfpCover.all D hDin mc hmc cvC capsC (hInd.symm ▸ hFind)
    have h0Lt : 0 < grpNames.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hcLocLt
    have hmemD0 : grpNames[0] ∈ D.names := hAllEq ▸ (hGrpIff _).mp (List.getElem_mem h0Lt)
    obtain ⟨m0, hm0Len, hm0Eq⟩ := List.mem_iff_getElem.mp hmemD0
    have hm0 : m0 < D.k := by rw [← hDlen]; exact hm0Len
    have hm0Name : D.member m0 = grpNames.getD 0 default := by
      show D.names.getD m0 default = grpNames.getD 0 default
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hm0Len, List.getElem?_eq_getElem h0Lt]
      exact hm0Eq
    have hWsRoot : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
        Expr.WScoped spec.posCtx.hi e := by
      intro e hfm
      have h1 := fvarLeavesMatch_wscoped (fvs := w.g.params ++ holes0) (fun r fv hfv => by
        by_cases hr : r < spec.nP
        · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact hr)] at hfv
          exact (rb.hParamsFvs r fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hr))).2.1
        · rw [List.getElem?_append_right (by rw [h.g_params_len]; exact Nat.le_of_not_lt hr), h.g_params_len] at hfv
          have hrK : r - spec.nP < k := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
          have h2 := (rpf.hHoleDen (r - spec.nP) fv _ hfv
            (List.getElem?_eq_getElem (by rw [rpf.hHoleTyLen]; exact hrK))).1
          rwa [show spec.nP + (r - spec.nP) = r by omega] at h2) hfm
      rwa [List.length_append, h.g_params_len, hHolesLen, ← hPosHi] at h1
    let app0 := Expr.mkAppN (.const (grpNames.getD 0 default) ci.lvls) pArgs
    have hApp0Fm : FvarLeavesMatch (w.g.params ++ holes0) app0 := by
      have go : ∀ (fn : Expr md) (xs : List (Expr md)),
          FvarLeavesMatch (w.g.params ++ holes0) fn →
          (∀ a ∈ xs, FvarLeavesMatch (w.g.params ++ holes0) a) →
          FvarLeavesMatch (w.g.params ++ holes0) (Expr.mkAppN fn xs) := by
        intro fn xs; induction xs generalizing fn with
        | nil => intro h0 _; exact h0
        | cons a xs ih =>
          intro hfn hxs
          exact ih (.app fn a)
            (fun l hl => (List.mem_append.mp (by simpa [Expr.fvarLeaves] using hl)).elim (hfn l) (hxs a (.head _) l))
            (fun b hb => hxs b (.tail _ hb))
      exact go _ pArgs (fun _ hl => by simp [Expr.fvarLeaves] at hl) (fun d hd => (hpArgsOk d hd).2.2.1)
    have hApp0Lb : app0.looseBVarsBounded 0 = true :=
      mkAppN_lb0_of_parts rfl (fun d hd => (hpArgsOk d hd).1)
    have hApp0Fr : Rules.Frame spec.posCtx.hi app0 := ⟨hWsRoot hApp0Fm, hApp0Lb, rpf.hLb hApp0Fm⟩
    have hApp0Ctx : CtxOk m φ spec.posCtx.hi rpf.Δ_root app0 := rpf.hCtx hApp0Fm
    obtain ⟨app0A, happ0Den⟩ := hJ.accepted φ hInf0 hApp0Fr.1 hApp0Fr.2.1 hApp0Fr.2.2
    obtain ⟨tyFA, htyFDen⟩ := hJ.reads φ hInf0 hApp0Fr.1 hApp0Fr.2.1 hApp0Fr.2.2 hApp0Ctx happ0Den
    obtain ⟨happ0Gr, _, _⟩ := hJ.infer φ hInf0 hApp0Fr.1 hApp0Fr.2.1 hApp0Fr.2.2 hApp0Ctx happ0Den htyFDen
    obtain ⟨hd0A, pArgAs, hhd0Den, hPArgAsSp, happ0Eq⟩ := denoteMeta_mkAppN_inv happ0Den
    have hpArgAsLen : pArgAs.length = pArgs.length := (denoteMetaSpine_length_eq hPArgAsSp).symm
    have hPArgAsAny : ∀ σ_r : Nat → V, Sat V rpf.Δ_root σ_r →
        (∀ a ∈ pArgAs, WellDenotedV V σ_r a) ∧
        SpineFit σ_r (D.params ψ) (pArgAs.map (interp V σ_r)) := by
      have hMem0 := hMems 0 h0Lt
      cases hMem0 with
      | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv0 caps0 _ _ hf0 hlps0 _ _ _ _ _ _ _ =>
        have hFind0 : env.find? (D.member m0) = some (.indInfo cv0 caps0) := by
          rw [hm0Name]; exact hf0
        have hhd0Eq : hd0A = m.acval (D.member m0) ψ := by
          have hlen0 : ci.lvls.length = cv0.levelParams.length := by rw [hlps0]; exact hLvlsLen
          simp only [denoteMeta, hf0, ConstantInfo.toConstantVal, hlen0, ↓reduceIte,
            Option.some.injEq] at hhd0Den
          rw [← hhd0Den, hm0Name, hlps0]
        obtain ⟨cv0', caps0', hf0', hψ0⟩ := hReads m0 hm0
        rw [hFind0] at hf0'; simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hf0'
        obtain ⟨rfl, rfl⟩ := hf0'
        obtain ⟨ta0, ab0, hta0, hta0Eq, hab0Map, hab0Pos, _⟩ := hψ0 ψ
        have hName0 : cv0.name = D.member m0 := Ix.Kernel.Semantics.Env.find?_name hFind0
        have hCapsNPar0 : pArgs.length = caps0.nparams := by
          have h1 := (hOwn.capsCtors mc hmc cvC capsC (hInd.symm ▸ hFind)).2.2 ψ
          have h2 := (hOwn.capsCtors m0 hm0 cv0 caps0 hFind0).2.2 ψ
          omega
        have hParsLen0 : (D.pars m0 ψ).length = pArgs.length := by
          rw [hClause.parsLen m0 hm0 ψ, (hOwn.capsCtors m0 hm0 cv0 caps0 hFind0).2.2 ψ, ← hCapsNPar0]
        have hab0Len : ab0.length = pArgs.length + (D.ids m0 ψ).length := by
          have h1 := congrArg List.length hab0Map
          simp only [List.length_map, List.length_append, hParsLen0] at h1; exact h1
        intro σ_r hsatR
        have hwdApp := happ0Gr σ_r hsatR
        rw [happ0Eq, hhd0Eq] at hwdApp
        refine ⟨?_, ?_⟩
        · have go : ∀ (hd : AnnotTerm) (as : List AnnotTerm),
              WellDenotedV V σ_r (AnnotTerm.mkAppN hd as) →
              ∀ x ∈ as, WellDenotedV V σ_r x := by
            intro hd as; induction as generalizing hd with
            | nil => intro _ _ hm; exact nomatch hm
            | cons x xs ih =>
              intro hw y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · have go2 : ∀ (rs : List AnnotTerm) (f0 : AnnotTerm),
                    WellDenotedV V σ_r (AnnotTerm.mkAppN f0 rs) → WellDenotedV V σ_r f0 := by
                  intro rs; induction rs with
                  | nil => intro _ h0; exact h0
                  | cons b bs ihb =>
                    intro f0 h0
                    have h1 := ihb (.app f0 b) h0
                    exact ⟨(WellDenoted_app V _ _ _ ▸ h1.1).1, (AnnotValid_app V _ _ _ ▸ h1.2).1⟩
                have h1 := go2 xs (.app hd y) hw
                exact ⟨(WellDenoted_app V _ _ _ ▸ h1.1).2.1, (AnnotValid_app V _ _ _ ▸ h1.2).2⟩
              · exact ih (.app hd x) hw y hy'
          exact go _ pArgAs hwdApp
        · have hSplit0 : mkPisAV ab0 (.sort (D.w ψ)) =
              mkPisAV (ab0.take pArgs.length) (mkPisAV (ab0.drop pArgs.length) (.sort (D.w ψ))) := by
            rw [← mkPisAV_append, List.take_append_drop]
          have hMem0' : interp V σ_r (m.acval (D.member m0) ψ) ∈ˢ
              interp V σ_r (mkPisAV (ab0.take pArgs.length) (mkPisAV (ab0.drop pArgs.length) (.sort (D.w ψ)))) := by
            rw [← hSplit0, ← hta0Eq σ_r, ← hName0]
            exact u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hFind0) ψ ta0 hta0 σ_r
          have hspPar := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := σ_r)
            (ab := ab0.take pArgs.length) (ret := mkPisAV (ab0.drop pArgs.length) (.sort (D.w ψ)))
            (by rw [hpArgAsLen, List.length_take]; omega)
            (fun d hd => hab0Pos d (List.mem_of_mem_take hd)) hwdApp.1 hMem0'
          have hTakeMap0 : (ab0.take pArgs.length).map (·.2.2) = D.pars m0 ψ := by
            rw [List.map_take, hab0Map,
              List.take_append_of_le_length (by rw [hParsLen0]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [hParsLen0]; exact Nat.le_refl _)]
          rw [hTakeMap0] at hspPar
          have hsat := hClause.parsSatInv m0 hm0 ψ _ (sat_reverse_of_spineFit hspPar)
          exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hspPar, hClause.parsLen m0 hm0 ψ]) hsat
    -- Transport `pArgAs` at `spec.posCtx.hi` back to `ci.ds` at `spec.nP` via `denoteMeta_uReplaceFVars_wd_interp`.
    let fRoot := recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec w.g) []
    let raRoot : Nat → AnnotTerm := fun r =>
      if r < spec.nP then .bvar (spec.nP - 1 - r)
      else AnnotTerm.mkAppN (m.acval (rb.D₀.member (r - spec.nP)) φ)
        ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))
    have hfRootOk : ∀ r, r < spec.posCtx.hi →
        (fRoot r = none ∧ r < spec.nP ∧ raRoot r = .bvar (spec.nP - 1 - r)) ∨
        (∃ res, fRoot r = some res ∧ Expr.WScoped spec.nP res ∧ res.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ spec.nP res = some (raRoot r)) := by
      intro r hr
      by_cases h1 : r < spec.nP
      · exact Or.inl ⟨by simp only [fRoot, recNfBackMap, h1, ↓reduceIte], h1, by simp only [raRoot, h1, ↓reduceIte]⟩
      · have hrK : r - spec.nP < k := by omega
        have hget : (rootMemberTargets spec w.g)[r - spec.nP]? =
            some ((rootMemberTargets spec w.g).getD (r - spec.nP) default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrK)]; rfl
        obtain ⟨hws, hlb, hden, _⟩ := rpf.hBackTargets (r - spec.nP) hrK
        exact Or.inr ⟨_, by simp only [fRoot, recNfBackMap, h1, hr, ↓reduceIte, hget], hws, hlb,
          by simp only [raRoot, h1, ↓reduceIte]; exact hden⟩
    have hfRootAll : ∀ r res, fRoot r = some res → res.looseBVarsBounded 0 = true := by
      intro r res hres
      simp only [fRoot, recNfBackMap] at hres
      split at hres
      · exact nomatch hres
      · split at hres
        · have hrK : r - spec.nP < k := by omega
          have hget : (rootMemberTargets spec w.g)[r - spec.nP]? =
              some ((rootMemberTargets spec w.g).getD (r - spec.nP) default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrK)]; rfl
          rw [hget] at hres; cases hres
          exact (rpf.hBackTargets (r - spec.nP) hrK).2.1
        · simp at hres
    have hPerP : ∀ (p : Nat) (hp : p < ci.ds.length),
        ∃ dA : AnnotTerm,
          denoteMeta m.acval env φ spec.nP (ci.ds[p]'hp) = some dA ∧
          ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
            let rootVs := (List.range k).map fun mm =>
              rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
            WellDenotedV V (consList pVals ρ) dA ∧
            interp V (consList pVals ρ) dA =
              interp V (consList rootVs (consList pVals ρ)) (pArgAs[p]'(by omega)) := by
      intro p hp
      have hpLt : p < pArgs.length := hpArgsLen.symm ▸ hp
      have hpaGet : pArgs[p]? = some (pArgs[p]'hpLt) := List.getElem?_eq_getElem hpLt
      obtain ⟨paA, hpaA, hpaDen⟩ := denoteMetaSpine_getElem? hPArgAsSp p _ hpaGet
      have hpaAEq : pArgAs[p]'(by omega) = paA :=
        Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hpaA)
      have hpaWs : Expr.WScoped spec.posCtx.hi (pArgs[p]'hpLt) :=
        hWsRoot (hpArgsOk _ (List.getElem_mem hpLt)).2.2.1
      obtain ⟨eb, hebDen0, hebSem⟩ := denoteMeta_uReplaceFVars_wd_interp u.mp (lps := []) (us := [])
        (pArgs[p]'hpLt) spec.posCtx.hi spec.nP fRoot raRoot paA
        (fun r ty hm => Expr.fvarLeaves_fst_lt hpaWs (r, ty) hm) hfRootOk hfRootAll
        (by simpa [Level.substFn] using hpaDen)
      have hebDen : denoteMeta m.acval env φ spec.nP (uReplaceFVars fRoot (pArgs[p]'hpLt)) = some eb :=
        (denoteMeta_of_exprEqPW (ExprEqPW.uReplaceFVars_self fRoot (exprEqPW_instantiateLevelParams_nil _))).symm.trans hebDen0
      have hBackP := hpArgsBack p hp
      have hdGet : ci.ds[p]? = some (ci.ds[p]'hp) := List.getElem?_eq_getElem hp
      simp only [List.getD_eq_getElem?_getD, hpaGet, hdGet, Option.getD_some] at hBackP
      have hdDen : denoteMeta m.acval env φ spec.nP (ci.ds[p]'hp) = some eb :=
        (denoteMeta_of_exprEqPW hBackP).symm.trans hebDen
      refine ⟨eb, hdDen, fun ρ pVals hfit => ?_⟩
      dsimp only
      let rootVs := (List.range k).map fun mm =>
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
      have hσRoot : ∀ r, r < spec.posCtx.hi →
          WellDenotedV V (consList pVals ρ) (raRoot r) ∧
          (consList rootVs (consList pVals ρ)) (spec.posCtx.hi - 1 - r) =
            interp V (consList pVals ρ) (raRoot r) := by
        intro r hr
        by_cases h1 : r < spec.nP
        · simp only [raRoot, h1, ↓reduceIte, interp_bvar]
          refine ⟨by unfold WellDenotedV; simp, ?_⟩
          rw [consList_get_ge _ _ _ (by simp [rootVs]; omega)]
          simp only [rootVs, List.length_map, List.length_range]
          congr 1; omega
        · simp only [raRoot, h1, ↓reduceIte]
          have hrK : r - spec.nP < k := by omega
          obtain ⟨hwdT, heqT⟩ := (rpf.hBackTargets (r - spec.nP) hrK).2.2.2 ρ pVals hfit
          refine ⟨hwdT, ?_⟩
          rw [heqT, show spec.posCtx.hi - 1 - r = rootVs.length - 1 - (r - spec.nP) by simp [rootVs]; omega,
            consList_getElem _ _ (r - spec.nP) (by simp [rootVs]; exact hrK)]
          simp [rootVs]
      have hsatR : Sat V rpf.Δ_root (consList rootVs (consList pVals ρ)) := rpf.hSat ρ pVals hfit
      have hpaWd : WellDenotedV V (consList rootVs (consList pVals ρ)) paA :=
        (hPArgAsAny _ hsatR).1 paA (List.mem_of_getElem? hpaA)
      have hsem := hebSem (consList rootVs (consList pVals ρ)) (consList pVals ρ) hσRoot
      exact ⟨hsem.1.mpr hpaWd, by rw [hpaAEq]; exact hsem.2⟩
    let dsAs : List AnnotTerm :=
      (List.range ci.ds.length).map fun p => if hp : p < ci.ds.length then (hPerP p hp).choose else default
    have hDsSp : DenoteMetaSpine m.acval env φ spec.nP ci.ds dsAs := by
      have hgo : ∀ (n : Nat), n ≤ ci.ds.length →
          DenoteMetaSpine m.acval env φ spec.nP (ci.ds.drop (ci.ds.length - n))
            (dsAs.drop (ci.ds.length - n)) := by
        intro n
        induction n with
        | zero =>
          intro _
          rw [Nat.sub_zero, List.drop_of_length_le (Nat.le_refl _),
            List.drop_of_length_le (by simp [dsAs])]
          exact .nil
        | succ n ih =>
          intro hle
          have hidx : ci.ds.length - (n + 1) < ci.ds.length := by omega
          have hidxD : ci.ds.length - (n + 1) < dsAs.length := by simp [dsAs]; exact hidx
          rw [List.drop_eq_getElem_cons (l := ci.ds) hidx,
            List.drop_eq_getElem_cons (l := dsAs) hidxD]
          refine .cons ?_ ?_
          · simp only [dsAs, List.getElem_map, List.getElem_range, dif_pos hidx]
            exact (hPerP _ hidx).choose_spec.1
          · have hsub : ci.ds.length - (n + 1) + 1 = ci.ds.length - n := by omega
            rw [hsub]; exact ih (by omega)
      simpa using hgo ci.ds.length (Nat.le_refl _)
    have hDsFit : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
        (∀ a ∈ dsAs, WellDenotedV V (consList pVals ρ) a) ∧
        SpineFit ρ (D.params ψ) (dsAs.map (interp V (consList pVals ρ))) := by
      intro ρ pVals hfit
      let rootVs := (List.range k).map fun mm =>
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
      have hMapEq : dsAs.map (interp V (consList pVals ρ)) =
          pArgAs.map (interp V (consList rootVs (consList pVals ρ))) := by
        refine List.ext_getElem (by simp [dsAs, hpArgAsLen, hpArgsLen]) fun p hp1 hp2 => ?_
        have hpLt : p < ci.ds.length := by simp [dsAs] at hp1; exact hp1
        simp only [dsAs, List.getElem_map, List.getElem_range, dif_pos hpLt]
        exact ((hPerP p hpLt).choose_spec.2 ρ pVals hfit).2
      refine ⟨fun a ha => ?_, ?_⟩
      · obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp ha
        have hpLt : p < ci.ds.length := List.mem_range.mp hpMem
        simp only [dif_pos hpLt]
        exact ((hPerP p hpLt).choose_spec.2 ρ pVals hfit).1
      · rw [hMapEq]
        exact ((lfp_closed_params_ids m hReads hClause hmc ψ).1
          (consList rootVs (consList pVals ρ)) ρ _).mp
          (hPArgAsAny _ (rpf.hSat ρ pVals hfit)).2
    -- Use `denoteMeta_uInstPisWith_former` to read `instTy`!
    have hFormerPkg := denoteMeta_uInstPisWith_former (m := m) (φ := φ)
      (D := D) (lps := cvC.levelParams) (us := ci.lvls) (mc := mc) (d := spec.nP) (nI := ci.nIdx)
      (cvCm := cvC) (capsCm := capsC) (pArgs := ci.ds) (instTy := instTy) (ibs := ibs) (sC := sC)
      (Δ := rb.paramAs.reverse) (paAs := dsAs)
      (hInd.symm ▸ hFind) hmc rfl hLvlsLen (hDsLen.trans hNParams) hInstTy hInstStrip
      hOwn hReads hClause
      (fun ta hta => u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hFind) ψ ta hta)
      (by simp [rb.hParamAsLen])
      (fun a ha => ⟨(hDsW a ha).1, (hDsW a ha).2.1, hLbOfFm (hDsW a ha).2.2⟩)
      (fun a ha => hCtxOfParams (hDsW a ha).2.2) hDsSp
    obtain ⟨hFrInst, _, instTyA, abI, hInstDen0, habIMap, hInstSeq0, hInstEval⟩ := hFormerPkg
    let idxBs : List (Nat × Nat × AnnotTerm) :=
      abI.zipIdx.map fun p =>
        (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq dsAs (dsAs.length - 1 + p.2) p.1.2.2)
    obtain ⟨hIdxLen0, hInstSeqEq, hIdxSpEq⟩ :=
      mkPisAV_instSeq_sort (V := V) dsAs abI (D.w ψ)
    have hIdxLen : idxBs.length = ci.nIdx := by
      have h1 : abI.length = (D.ids mc ψ).length := by
        have := congrArg List.length habIMap; simpa using this
      dsimp only [idxBs]; rw [hIdxLen0, h1, ← hNIdxAux]
    have hInstDen : denoteMeta m.acval env φ spec.nP instTy =
        some (mkPisAV idxBs (.sort (spec.resSort.eval φ))) := by
      rw [← hWaux, ← hInstSeqEq, ← hInstSeq0]
      exact hInstDen0
    have hIdxOk : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
        let psC := dsAs.map (interp V (consList pVals ρ))
        WellDenotedV V (consList pVals ρ) (mkPisAV idxBs (.sort (spec.resSort.eval φ))) ∧
        (∀ is : List V,
          SpineFit (consList pVals ρ) (idxBs.map (·.2.2)) is ↔
            SpineFit (consList psC ρ) (D.ids mc ψ) is) ∧
        (∀ is : List V, SpineFit (consList psC ρ) (D.ids mc ψ) is →
          ci.nIdx = (D.ids mc ψ).length ∧
          D.w ψ = spec.resSort.eval φ ∧
          appList (interp V (consList pVals ρ)
            (AnnotTerm.mkAppN (m.acval ci.ind ψ) dsAs)) is =
            app (D.carrier ψ (consList psC ρ) mc) (tupW (D.u mc ψ) is)) := by
      intro ρ pVals hfit
      dsimp only
      obtain ⟨hpaWd, hpsFit⟩ := hDsFit ρ pVals hfit
      have hpsFit' : SpineFit (consList pVals ρ) (D.params ψ) (dsAs.map (interp V (consList pVals ρ))) :=
        ((lfp_closed_params_ids m hReads hClause hmc ψ).1 ρ (consList pVals ρ) _).mp hpsFit
      have hWdInst := (hInstEval (consList pVals ρ) hpaWd (sat_reverse_of_spineFit hpsFit')).1
      rw [hInstSeq0, hInstSeqEq, hWaux] at hWdInst
      refine ⟨hWdInst, fun is => ?_, fun is his => ⟨hNIdxAux, hWaux, ?_⟩⟩
      · rw [hIdxSpEq (consList pVals ρ) is, habIMap]
        exact (lfp_closed_params_ids m hReads hClause hmc ψ).2 (consList pVals ρ) ρ _ hpsFit' is
      · rw [interp_mkAppN, ← List.foldl_map (f := interp V (consList pVals ρ)) (g := app)]
        show is.foldl app ((dsAs.map (interp V (consList pVals ρ))).foldl app
          (interp V (consList pVals ρ) (m.acval ci.ind ψ))) = _
        rw [← List.foldl_append,
          interp_eq_of_closed (m.cval_closed ci.ind ψ) (consList pVals ρ) ρ, ← hInd]
        exact hClause.leaf mc hmc ψ ρ _ is hpsFit his
    have hCaps := hOwn.capsCtors mc hmc cvC capsC (hInd.symm ▸ hFind)
    have hCtorsLen : ci.ctors.length = D.nctors mc := hCtorsLen0.trans hCaps.1
    have hCtorsAlign : ∀ j, j < ci.ctors.length → ∃ cA,
        ci.ctors[j]? = some cA ∧ cA.1.name = D.ctorName mc j ∧
        env.find? cA.1.name = some (.ctorInfo cA.1 ci.nPc cA.2) := by
      intro j hj
      obtain ⟨cA, cn, hcn, hcA, hname, hfCtor⟩ := hCtorsInf j hj
      have hcnEq : cn = D.ctorName mc j := by
        have h1 := hCaps.2.1 j (hCtorsLen ▸ hj)
        rw [List.getD_eq_getElem?_getD, hcn] at h1
        exact h1
      exact ⟨cA, hcA, hname.trans hcnEq, hname.symm ▸ hfCtor⟩
    exact ⟨⟨ci, hci, D, hDin, hClause, hStored, hReads, hCtorReads, hOwn, hDlen, hDwid,
      mc, hmc, hInd, cvC, capsC, hFind, hLvlsLen, hNParams, hDsLen, hDsW, dsAs, hDsSp, hDsFit,
      cvC.type.instantiateLevelParams cvC.levelParams ci.lvls, hFT, instTy, hInstTy,
      hFrInst.1, hFrInst.2.1, idxBs, hIdxLen, hInstDen, hIdxOk,
      fun hlt => absurd hlt (Nat.not_lt.mpr hckGe), fun _ => ⟨hNIdxAux, hWaux⟩,
      hCtorsLen, hCtorsAlign, mSlot, hMSlot, hMSlotLt, hDCanon⟩⟩

/-- Build `AuxSeedFrame` for any auxiliary container class `k ≤ c < K`. -/
private theorem auxSeedFrame_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c : Nat} (hckGe : spec.members.length ≤ c) (hc : c < w.g.cls.length)
    (cd : ClassDatum u h φ rb c) :
    Nonempty (AuxSeedFrame u h φ rb cd) := by
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  let k := spec.members.length
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  obtain ⟨ci', cvC', capsC', holes0, pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc,
    hci', hFind', _, _, _, _, hHolesLen, hHolesOk, hpArgsN, hpArgsOk, hpArgsLen, hpArgsBack,
    hGrpNodup, hGrpIff, hcIdxsLen, hInstTysLen, hcLocLt, hGrpCLoc, hGrpClsCLoc,
    ⟨tyF, hInf0⟩, hMems⟩ := h.aux_seeds c hckGe hc
  have hciEq : ci' = cd.ci := Option.some.inj (hci'.symm.trans cd.hci)
  subst hciEq
  have hFindEq : cvC' = cd.cvC ∧ capsC' = cd.capsC := by
    rw [cd.hFind] at hFind'
    simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFind'
    exact ⟨hFind'.1.symm, hFind'.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hFindEq
  have rpf : RootPosFrame u h φ rb holes0 :=
    Classical.choice (rootPosFrame_exists u h φ rb hHolesLen hHolesOk)
  have hPosHi : spec.posCtx.hi = spec.nP + k := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs, k]
  have hAllEq : cd.capsC.all = cd.D.names :=
    u.lfpCover.all cd.D cd.hDin cd.mc cd.hmc cd.cvC cd.capsC (cd.hInd.symm ▸ cd.hFind)
  have hDNodup : cd.D.names.Nodup := u.lfpCover.nodup cd.D cd.hDin
  have hMLEx : ∀ cL, cL < grpNames.length →
      ∃ mL, mL < cd.D.k ∧ cd.D.member mL = grpNames.getD cL default := by
    intro cL hcL
    have hmemG : grpNames[cL] ∈ grpNames := List.getElem_mem hcL
    have hmemD : grpNames[cL] ∈ cd.D.names := hAllEq ▸ (hGrpIff _).mp hmemG
    obtain ⟨mL, hmL, hmEq⟩ := List.mem_iff_getElem.mp hmemD
    refine ⟨mL, by rw [← cd.hDlen]; exact hmL, ?_⟩
    show cd.D.names.getD mL default = grpNames.getD cL default
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hmL, List.getElem?_eq_getElem hcL]
    exact hmEq
  let mLOf : Nat → Nat := fun cL => if hcL : cL < grpNames.length then (hMLEx cL hcL).choose else 0
  have hMLOk : ∀ cL, cL < grpNames.length →
      mLOf cL < cd.D.k ∧ cd.D.member (mLOf cL) = grpNames.getD cL default := by
    intro cL hcL
    simp only [mLOf, dif_pos hcL]
    exact (hMLEx cL hcL).choose_spec
  have hMLCLoc : mLOf cLoc = cd.mc := by
    obtain ⟨hm1, hname1⟩ := hMLOk cLoc hcLocLt
    have hEq : cd.D.names[mLOf cLoc]'(by rw [cd.hDlen]; exact hm1) =
        cd.D.names[cd.mc]'(by rw [cd.hDlen]; exact cd.hmc) := by
      have h1 : cd.D.member (mLOf cLoc) = cd.D.member cd.mc :=
        hname1.trans (hGrpCLoc.trans cd.hInd.symm)
      simpa [LfpDatum.member, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [cd.hDlen]; exact hm1),
        List.getElem?_eq_getElem (by rw [cd.hDlen]; exact cd.hmc)] using h1
    have hNodupInj : ∀ (l : List (Key md)), l.Nodup → ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
        l[a]'ha = l[b]'hb → a = b := by
      intro l; induction l with
      | nil => intro _ _ _ ha; exact nomatch ha
      | cons _ _ ih =>
        intro hnd a b ha hb heq
        obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
        cases a with
        | zero =>
          cases b with
          | zero => rfl
          | succ b =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hmem := List.getElem_mem (Nat.lt_of_succ_lt_succ hb)
            rw [← heq] at hmem; exact absurd hmem hni
        | succ a =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hmem := List.getElem_mem (Nat.lt_of_succ_lt_succ ha)
            rw [heq] at hmem; exact absurd hmem hni
          | succ b => exact congrArg Nat.succ (ih hnd' a b (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq)
    exact hNodupInj cd.D.names hDNodup (mLOf cLoc) cd.mc _ _ hEq
  -- `WScoped` on `w.g.params ++ holes0`
  have hWsRoot : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
      Expr.WScoped spec.posCtx.hi e := by
    intro e hfm
    have h1 := fvarLeavesMatch_wscoped (fvs := w.g.params ++ holes0) (fun r fv hfv => by
      by_cases hr : r < spec.nP
      · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact hr)] at hfv
        exact (rb.hParamsFvs r fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hr))).2.1
      · rw [List.getElem?_append_right (by rw [h.g_params_len]; exact Nat.le_of_not_lt hr), h.g_params_len] at hfv
        have hrK : r - spec.nP < k := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
        have h2 := (rpf.hHoleDen (r - spec.nP) fv _ hfv
          (List.getElem?_eq_getElem (by rw [rpf.hHoleTyLen]; exact hrK))).1
        rwa [show spec.nP + (r - spec.nP) = r by omega] at h2) hfm
    rwa [List.length_append, h.g_params_len, hHolesLen, ← hPosHi] at h1
  -- Read `pArgs` from `hInf0`
  let app0 := Expr.mkAppN (.const (grpNames.getD 0 default) cd.ci.lvls) pArgs
  have hApp0Fm : FvarLeavesMatch (w.g.params ++ holes0) app0 := by
    have go : ∀ (fn : Expr md) (xs : List (Expr md)),
        FvarLeavesMatch (w.g.params ++ holes0) fn →
        (∀ a ∈ xs, FvarLeavesMatch (w.g.params ++ holes0) a) →
        FvarLeavesMatch (w.g.params ++ holes0) (Expr.mkAppN fn xs) := by
      intro fn xs; induction xs generalizing fn with
      | nil => intro h0 _; exact h0
      | cons a xs ih =>
        intro hfn hxs
        exact ih (.app fn a)
          (fun l hl => (List.mem_append.mp (by simpa [Expr.fvarLeaves] using hl)).elim (hfn l) (hxs a (.head _) l))
          (fun b hb => hxs b (.tail _ hb))
    exact go _ pArgs (fun _ hl => by simp [Expr.fvarLeaves] at hl) (fun d hd => (hpArgsOk d hd).2.2.1)
  have hApp0Lb : app0.looseBVarsBounded 0 = true :=
    mkAppN_lb0_of_parts rfl (fun d hd => (hpArgsOk d hd).1)
  have hApp0Fr : Rules.Frame spec.posCtx.hi app0 := ⟨hWsRoot hApp0Fm, hApp0Lb, rpf.hLb hApp0Fm⟩
  have hApp0Ctx : CtxOk m φ spec.posCtx.hi rpf.Δ_root app0 := rpf.hCtx hApp0Fm
  obtain ⟨app0A, happ0Den⟩ := hJ.accepted φ hInf0 hApp0Fr.1 hApp0Fr.2.1 hApp0Fr.2.2
  obtain ⟨tyFA, htyFDen⟩ := hJ.reads φ hInf0 hApp0Fr.1 hApp0Fr.2.1 hApp0Fr.2.2 hApp0Ctx happ0Den
  obtain ⟨happ0Gr, _, _⟩ := hJ.infer φ hInf0 hApp0Fr.1 hApp0Fr.2.1 hApp0Fr.2.2 hApp0Ctx happ0Den htyFDen
  obtain ⟨hd0A, pArgAs, hhd0Den, hPArgAsSp, happ0Eq⟩ := denoteMeta_mkAppN_inv happ0Den
  have hpArgAsLen : pArgAs.length = pArgs.length := (denoteMetaSpine_length_eq hPArgAsSp).symm
  -- At ANY `σ_r` satisfying `rpf.Δ_root`, `pArgAs` are `WellDenotedV` and fit `cd.D.params ψ`!
  have hPArgAsAny : ∀ σ_r : Nat → V, Sat V rpf.Δ_root σ_r →
      (∀ a ∈ pArgAs, WellDenotedV V σ_r a) ∧
      SpineFit σ_r (cd.D.params ψ) (pArgAs.map (interp V σ_r)) := by
    have h0Lt : 0 < grpNames.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hcLocLt
    obtain ⟨hm0, hm0Name⟩ := hMLOk 0 h0Lt
    have hMem0 := hMems 0 h0Lt
    cases hMem0 with
    | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv0 caps0 _ _ hf0 hlps0 _ _ _ _ _ _ _ =>
      have hFind0 : env.find? (cd.D.member (mLOf 0)) = some (.indInfo cv0 caps0) := by
        rw [hm0Name]; exact hf0
      have hhd0Eq : hd0A = m.acval (cd.D.member (mLOf 0)) ψ := by
        have hlen0 : cd.ci.lvls.length = cv0.levelParams.length := by rw [hlps0]; exact cd.hLvlsLen
        simp only [denoteMeta, hf0, ConstantInfo.toConstantVal, hlen0, ↓reduceIte,
          Option.some.injEq] at hhd0Den
        rw [← hhd0Den, hm0Name, hlps0]
      obtain ⟨cv0', caps0', hf0', hψ0⟩ := cd.hReads (mLOf 0) hm0
      rw [hFind0] at hf0'; simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hf0'
      obtain ⟨rfl, rfl⟩ := hf0'
      obtain ⟨ta0, ab0, hta0, hta0Eq, hab0Map, hab0Pos, _⟩ := hψ0 ψ
      have hName0 : cv0.name = cd.D.member (mLOf 0) := Ix.Kernel.Semantics.Env.find?_name hFind0
      have hCapsNPar0 : pArgs.length = caps0.nparams := by
        have h1 := (cd.hOwn.capsCtors cd.mc cd.hmc cd.cvC cd.capsC (cd.hInd.symm ▸ cd.hFind)).2.2 ψ
        have h2 := (cd.hOwn.capsCtors (mLOf 0) hm0 cv0 caps0 hFind0).2.2 ψ
        omega
      have hParsLen0 : (cd.D.pars (mLOf 0) ψ).length = pArgs.length := by
        rw [cd.hClause.parsLen (mLOf 0) hm0 ψ, (cd.hOwn.capsCtors (mLOf 0) hm0 cv0 caps0 hFind0).2.2 ψ, ← hCapsNPar0]
      have hab0Len : ab0.length = pArgs.length + (cd.D.ids (mLOf 0) ψ).length := by
        have h1 := congrArg List.length hab0Map
        simp only [List.length_map, List.length_append, hParsLen0] at h1; exact h1
      intro σ_r hsatR
      have hwdApp := happ0Gr σ_r hsatR
      rw [happ0Eq, hhd0Eq] at hwdApp
      refine ⟨?_, ?_⟩
      · have go : ∀ (hd : AnnotTerm) (as : List AnnotTerm),
            WellDenotedV V σ_r (AnnotTerm.mkAppN hd as) →
            ∀ x ∈ as, WellDenotedV V σ_r x := by
          intro hd as; induction as generalizing hd with
          | nil => intro _ _ hm; exact nomatch hm
          | cons x xs ih =>
            intro hw y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · have go2 : ∀ (rs : List AnnotTerm) (f0 : AnnotTerm),
                  WellDenotedV V σ_r (AnnotTerm.mkAppN f0 rs) → WellDenotedV V σ_r f0 := by
                intro rs; induction rs with
                | nil => intro _ h0; exact h0
                | cons b bs ihb =>
                  intro f0 h0
                  have h1 := ihb (.app f0 b) h0
                  exact ⟨(WellDenoted_app V _ _ _ ▸ h1.1).1, (AnnotValid_app V _ _ _ ▸ h1.2).1⟩
              have h1 := go2 xs (.app hd y) hw
              exact ⟨(WellDenoted_app V _ _ _ ▸ h1.1).2.1, (AnnotValid_app V _ _ _ ▸ h1.2).2⟩
            · exact ih (.app hd x) hw y hy'
        exact go _ pArgAs hwdApp
      · have hSplit0 : mkPisAV ab0 (.sort (cd.D.w ψ)) =
            mkPisAV (ab0.take pArgs.length) (mkPisAV (ab0.drop pArgs.length) (.sort (cd.D.w ψ))) := by
          rw [← mkPisAV_append, List.take_append_drop]
        have hMem0' : interp V σ_r (m.acval (cd.D.member (mLOf 0)) ψ) ∈ˢ
            interp V σ_r (mkPisAV (ab0.take pArgs.length) (mkPisAV (ab0.drop pArgs.length) (.sort (cd.D.w ψ)))) := by
          rw [← hSplit0, ← hta0Eq σ_r, ← hName0]
          exact u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hFind0) ψ ta0 hta0 σ_r
        have hspPar := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := σ_r)
          (ab := ab0.take pArgs.length) (ret := mkPisAV (ab0.drop pArgs.length) (.sort (cd.D.w ψ)))
          (by rw [hpArgAsLen, List.length_take]; omega)
          (fun d hd => hab0Pos d (List.mem_of_mem_take hd)) hwdApp.1 hMem0'
        have hTakeMap0 : (ab0.take pArgs.length).map (·.2.2) = cd.D.pars (mLOf 0) ψ := by
          rw [List.map_take, hab0Map,
            List.take_append_of_le_length (by rw [hParsLen0]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [hParsLen0]; exact Nat.le_refl _)]
        rw [hTakeMap0] at hspPar
        have hsat := cd.hClause.parsSatInv (mLOf 0) hm0 ψ _ (sat_reverse_of_spineFit hspPar)
        exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hspPar, cd.hClause.parsLen (mLOf 0) hm0 ψ]) hsat
  -- Show `pArgAs.map (interp V σ_root) = cd.dsAs.map (interp V (consList pVals ρ))` via `denoteMeta_uReplaceFVars_wd_interp`
  let fRoot := recNfBackMap spec.nP spec.posCtx.hi (rootMemberTargets spec w.g) []
  let raRoot : Nat → AnnotTerm := fun r =>
    if r < spec.nP then .bvar (spec.nP - 1 - r)
    else AnnotTerm.mkAppN (m.acval (rb.D₀.member (r - spec.nP)) φ)
      ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))
  have hfRootOk : ∀ r, r < spec.posCtx.hi →
      (fRoot r = none ∧ r < spec.nP ∧ raRoot r = .bvar (spec.nP - 1 - r)) ∨
      (∃ res, fRoot r = some res ∧ Expr.WScoped spec.nP res ∧ res.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ spec.nP res = some (raRoot r)) := by
    intro r hr
    by_cases h1 : r < spec.nP
    · exact Or.inl ⟨by simp only [fRoot, recNfBackMap, h1, ↓reduceIte], h1, by simp only [raRoot, h1, ↓reduceIte]⟩
    · have hrK : r - spec.nP < k := by omega
      have hget : (rootMemberTargets spec w.g)[r - spec.nP]? =
          some ((rootMemberTargets spec w.g).getD (r - spec.nP) default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrK)]; rfl
      obtain ⟨hws, hlb, hden, _⟩ := rpf.hBackTargets (r - spec.nP) hrK
      exact Or.inr ⟨_, by simp only [fRoot, recNfBackMap, h1, hr, ↓reduceIte, hget], hws, hlb,
        by simp only [raRoot, h1, ↓reduceIte]; exact hden⟩
  have hfRootAll : ∀ r res, fRoot r = some res → res.looseBVarsBounded 0 = true := by
    intro r res hres
    simp only [fRoot, recNfBackMap] at hres
    split at hres
    · exact nomatch hres
    · split at hres
      · have hrK : r - spec.nP < k := by omega
        have hget : (rootMemberTargets spec w.g)[r - spec.nP]? =
            some ((rootMemberTargets spec w.g).getD (r - spec.nP) default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrK)]; rfl
        rw [hget] at hres; cases hres
        exact (rpf.hBackTargets (r - spec.nP) hrK).2.1
      · simp at hres
  have hpArgAsEqDs : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      let rootVs := (List.range k).map fun mm =>
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
      pArgAs.map (interp V (consList rootVs (consList pVals ρ))) =
        cd.dsAs.map (interp V (consList pVals ρ)) := by
    intro ρ pVals hfit rootVs
    have hdsAsLen : cd.dsAs.length = cd.ci.ds.length := (denoteMetaSpine_length_eq cd.hDsSp).symm
    refine List.ext_getElem (by simp [hpArgAsLen, hdsAsLen, hpArgsLen]) fun p hp1 hp2 => ?_
    have hpLt : p < pArgs.length := by simp [hpArgAsLen] at hp1; exact hp1
    have hpLtD : p < cd.ci.ds.length := hpArgsLen ▸ hpLt
    simp only [List.getElem_map]
    have hpaGet : pArgs[p]? = some (pArgs[p]'hpLt) := List.getElem?_eq_getElem hpLt
    obtain ⟨paA, hpaA, hpaDen⟩ := denoteMetaSpine_getElem? hPArgAsSp p _ hpaGet
    have hpaAEq : pArgAs[p]'(by omega) = paA := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hpaA)
    have hdGet : cd.ci.ds[p]? = some (cd.ci.ds[p]'hpLtD) := List.getElem?_eq_getElem hpLtD
    obtain ⟨dA, hdA, hdDen⟩ := denoteMetaSpine_getElem? cd.hDsSp p _ hdGet
    have hdAEq : cd.dsAs[p]'(by omega) = dA := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdA)
    have hpaWs : Expr.WScoped spec.posCtx.hi (pArgs[p]'hpLt) := hWsRoot (hpArgsOk _ (List.getElem_mem hpLt)).2.2.1
    obtain ⟨eb, hebDen0, hebSem⟩ := denoteMeta_uReplaceFVars_wd_interp u.mp (lps := []) (us := [])
      (pArgs[p]'hpLt) spec.posCtx.hi spec.nP fRoot raRoot paA
      (fun r ty hm => Expr.fvarLeaves_fst_lt hpaWs (r, ty) hm) hfRootOk hfRootAll
      (by simpa [Level.substFn] using hpaDen)
    have hebDen : denoteMeta m.acval env φ spec.nP (uReplaceFVars fRoot (pArgs[p]'hpLt)) = some eb :=
      (denoteMeta_of_exprEqPW (ExprEqPW.uReplaceFVars_self fRoot (exprEqPW_instantiateLevelParams_nil _))).symm.trans hebDen0
    have hBackP := hpArgsBack p hpLtD
    simp only [List.getD_eq_getElem?_getD, hpaGet, hdGet, Option.getD_some] at hBackP
    have hebEq : eb = dA := Option.some.inj (((denoteMeta_of_exprEqPW hBackP).symm.trans hebDen).symm.trans hdDen)
    subst hebEq
    have hσRoot : ∀ r, r < spec.posCtx.hi →
        WellDenotedV V (consList pVals ρ) (raRoot r) ∧
        (consList rootVs (consList pVals ρ)) (spec.posCtx.hi - 1 - r) =
          interp V (consList pVals ρ) (raRoot r) := by
      intro r hr
      by_cases h1 : r < spec.nP
      · simp only [raRoot, h1, ↓reduceIte, interp_bvar]
        refine ⟨by unfold WellDenotedV; simp, ?_⟩
        rw [consList_get_ge _ _ _ (by simp [rootVs]; omega)]
        simp only [rootVs, List.length_map, List.length_range]
        congr 1; omega
      · simp only [raRoot, h1, ↓reduceIte]
        have hrK : r - spec.nP < k := by omega
        obtain ⟨hwdT, heqT⟩ := (rpf.hBackTargets (r - spec.nP) hrK).2.2.2 ρ pVals hfit
        refine ⟨hwdT, ?_⟩
        rw [heqT, show spec.posCtx.hi - 1 - r = rootVs.length - 1 - (r - spec.nP) by simp [rootVs]; omega,
          consList_getElem _ _ (r - spec.nP) (by simp [rootVs]; exact hrK)]
        simp [rootVs]
    rw [hpaAEq, hdAEq]
    exact (hebSem _ _ hσRoot).2.symm
  -- Read `instTys[cL]` via `denoteMeta_uInstPisWith_former` for EVERY `σ_r` satisfying `rpf.Δ_root`!
  have hInstRead : ∀ cL, cL < grpNames.length →
      ∃ instTyA : AnnotTerm,
        Rules.Frame spec.posCtx.hi (instTys.getD cL default) ∧
        denoteMeta m.acval env φ spec.posCtx.hi (instTys.getD cL default) = some instTyA ∧
        ∀ σ_r : Nat → V, Sat V rpf.Δ_root σ_r →
          let psC := pArgAs.map (interp V σ_r)
          WellDenotedV V σ_r instTyA ∧
          cd.D.holeVal ψ (consList psC σ_r) (cd.D.carrier ψ (consList psC σ_r)) (mLOf cL) ∈ˢ
            interp V σ_r instTyA := by
    intro cL hcL
    have hMem := hMems cL hcL
    cases hMem with
    | @mk _ _ _ _ _ _ _ _ _ _ sM _ _ _ _ cvCm capsCm ibs _ hfM hlpsM hinstM hstripM _ _ _ _ _ =>
      obtain ⟨hmL, hmName⟩ := hMLOk cL hcL
      have hFindML : env.find? (cd.D.member (mLOf cL)) = some (.indInfo cvCm capsCm) := by
        rw [hmName]; exact hfM
      have hCapsNPar : pArgs.length = capsCm.nparams := by
        have h1 := (cd.hOwn.capsCtors cd.mc cd.hmc cd.cvC cd.capsC (cd.hInd.symm ▸ cd.hFind)).2.2 ψ
        have h2 := (cd.hOwn.capsCtors (mLOf cL) hmL cvCm capsCm hFindML).2.2 ψ
        omega
      have hPkg := denoteMeta_uInstPisWith_former (m := m) (φ := φ)
        (D := cd.D) (lps := cd.cvC.levelParams) (us := cd.ci.lvls)
        (mc := mLOf cL) (d := spec.posCtx.hi) (nI := cIdxs.getD cL 0)
        (cvCm := cvCm) (capsCm := capsCm) (pArgs := pArgs) (instTy := instTys.getD cL default)
        (ibs := ibs) (sC := sM) (Δ := rpf.Δ_root) (paAs := pArgAs)
        hFindML hmL hlpsM cd.hLvlsLen hCapsNPar hinstM hstripM
        cd.hOwn cd.hReads cd.hClause
        (fun ta hta => u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hFindML) ψ ta hta)
        rpf.hΔLen
        (fun a ha => ⟨hWsRoot (hpArgsOk a ha).2.2.1, (hpArgsOk a ha).1, rpf.hLb (hpArgsOk a ha).2.2.1⟩)
        (fun a ha => rpf.hCtx (hpArgsOk a ha).2.2.1) hPArgAsSp
      obtain ⟨hFrI, _, instTyA, _, hDenI, _, _, hEvalI⟩ := hPkg
      refine ⟨instTyA, hFrI, hDenI, fun σ_r hsatR => ?_⟩
      dsimp only
      obtain ⟨hpaWd, hpsFit⟩ := hPArgAsAny σ_r hsatR
      obtain ⟨hwdI, hmemI⟩ := hEvalI σ_r hpaWd (sat_reverse_of_spineFit hpsFit)
      exact ⟨hwdI, hmemI (cd.D.carrier ψ (consList (pArgAs.map (interp V σ_r)) σ_r)) (lfpTuple_mem _ _ _ _)⟩
  let contHoles := (List.range grpNames.length).map fun c' =>
    Expr.fvar (spec.posCtx.hi + c') (instTys.getD c' default)
  let contHoleTyAs := (List.range grpNames.length).map fun cL =>
    if hcL : cL < grpNames.length then (hInstRead cL hcL).choose.liftN cL 0 else default
  have hContHoleTyLen : contHoleTyAs.length = grpNames.length := by simp [contHoleTyAs]
  let Δ_aux := contHoleTyAs.reverse ++ rpf.Δ_root
  have hΔAuxLen : Δ_aux.length = spec.posCtx.hi + grpNames.length := by
    simp [Δ_aux, hContHoleTyLen, rpf.hΔLen]; omega
  -- Lifting & framing helpers for `contHoles`
  have hContHoleDen : ∀ (cL : Nat) (fv : Expr md) (ta : AnnotTerm),
      contHoles[cL]? = some fv → contHoleTyAs[cL]? = some ta →
      Expr.WScoped (spec.posCtx.hi + cL) fv.fvarTypeD ∧
      fv.fvarTypeD.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ (spec.posCtx.hi + cL) fv.fvarTypeD = some ta := by
    intro cL fv ta hfv hta
    have hcL : cL < grpNames.length := by
      have := (List.getElem?_eq_some_iff.mp hfv).1; simp [contHoles] at this; exact this
    simp only [contHoles, List.getElem?_map, List.getElem?_range hcL, Option.map_some, Option.some.injEq] at hfv
    simp only [contHoleTyAs, List.getElem?_map, List.getElem?_range hcL, Option.map_some,
      dif_pos hcL, Option.some.injEq] at hta
    subst hfv; subst hta
    have hsp := (hInstRead cL hcL).choose_spec
    have hweak := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed cL hsp.1.1
    rw [hsp.2.1, Option.map_some] at hweak
    exact ⟨hsp.1.1.mono (by omega), hsp.1.2.1, hweak⟩
  let holeVsAux : (Nat → V) → List V → List V := fun ρ pVals =>
    ((List.range k).map fun mm =>
      rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm) ++
    ((List.range grpNames.length).map fun cL =>
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      cd.D.holeVal ψ (consList psC ρ) (cd.D.carrier ψ (consList psC ρ)) (mLOf cL))
  have hHoleVsAuxLen : ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
      (holeVsAux ρ pVals).length = k + grpNames.length := by
    intro ρ pVals _; simp [holeVsAux]
  -- Each container hole value equals `interp V (consList pVals ρ) (mkAppN (acval (D.member (mLOf cL)) ψ) cd.dsAs)`
  have hContValEq : ∀ (cL : Nat) (hcL : cL < grpNames.length) (ρ : Nat → V) (pVals : List V)
      (hfit : SpineFit ρ rb.paramAs pVals) (τ : Nat → V),
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      cd.D.holeVal ψ (consList psC τ) (cd.D.carrier ψ (consList psC τ)) (mLOf cL) =
        interp V (consList pVals ρ) (AnnotTerm.mkAppN (m.acval (cd.D.member (mLOf cL)) ψ) cd.dsAs) := by
    intro cL hcL ρ pVals hfit τ psC
    obtain ⟨hmL, _⟩ := hMLOk cL hcL
    have hpsFitτ : SpineFit τ (cd.D.params ψ) psC :=
      ((lfp_closed_params_ids m cd.hReads cd.hClause cd.hmc ψ).1 ρ τ _).mp (cd.hDsFit ρ pVals hfit).2
    have h1 := lfpClause_foldl_leaf_eq_holeVal u cd.hDin hmL ψ τ psC hpsFitτ
    rw [interp_mkAppN, ← List.foldl_map (f := interp V (consList pVals ρ)) (g := app),
        interp_eq_of_closed (m.cval_closed _ _) (consList pVals ρ) τ]
    exact h1.symm
  -- Prove `hSatAux`
  have hSatAux : ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
      Sat V Δ_aux (consList (holeVsAux ρ pVals) (consList pVals ρ)) := by
    intro ρ pVals hfit
    let rootVs := (List.range k).map fun mm =>
      rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
    let contVs := (List.range grpNames.length).map fun cL =>
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      cd.D.holeVal ψ (consList psC ρ) (cd.D.carrier ψ (consList psC ρ)) (mLOf cL)
    let σ_r := consList rootVs (consList pVals ρ)
    have hSpCont : SpineFit σ_r contHoleTyAs contVs := by
      have hgo : ∀ (n : Nat), n ≤ grpNames.length →
          SpineFit (consList (contVs.take (grpNames.length - n)) σ_r)
            (contHoleTyAs.drop (grpNames.length - n))
            (contVs.drop (grpNames.length - n)) := by
        intro n
        induction n with
        | zero =>
          intro _
          rw [Nat.sub_zero, List.drop_of_length_le (by simp [hContHoleTyLen]),
              List.drop_of_length_le (by simp [contVs])]
          trivial
        | succ n ih =>
          intro hle
          let cL := grpNames.length - (n + 1)
          have hcL : cL < grpNames.length := by omega
          have hdropT : contHoleTyAs.drop cL = contHoleTyAs[cL]'(by omega) :: contHoleTyAs.drop (cL + 1) :=
            List.drop_eq_getElem_cons (by omega)
          have hdropV : contVs.drop cL = contVs[cL]'(by simp [contVs]; exact hcL) :: contVs.drop (cL + 1) :=
            List.drop_eq_getElem_cons (by simp [contVs]; exact hcL)
          rw [hdropT, hdropV]
          refine ⟨?_, ?_⟩
          · have hTval : contHoleTyAs[cL]'(by omega) = (hInstRead cL hcL).choose.liftN cL 0 :=
              Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans (by
                simp only [contHoleTyAs, List.getElem?_map, List.getElem?_range hcL,
                  Option.map_some, dif_pos hcL]))
            have htkLen : (contVs.take cL).length = cL := by simp [contVs]; omega
            have hLiftEq : interp V (consList (contVs.take cL) σ_r) ((hInstRead cL hcL).choose.liftN cL 0) =
                interp V σ_r (hInstRead cL hcL).choose := by
              have h1 := interp_liftN_consList (V := V) (hInstRead cL hcL).choose (contVs.take cL) σ_r
              rwa [htkLen] at h1
            rw [hTval, hLiftEq]
            have hmem := ((hInstRead cL hcL).choose_spec.2.2 σ_r (rpf.hSat ρ pVals hfit)).2
            rw [hpArgAsEqDs ρ pVals hfit] at hmem
            have hvEq : contVs[cL]'(by simp [contVs]; exact hcL) =
                cd.D.holeVal ψ (consList (cd.dsAs.map (interp V (consList pVals ρ))) σ_r)
                  (cd.D.carrier ψ (consList (cd.dsAs.map (interp V (consList pVals ρ))) σ_r)) (mLOf cL) := by
              simp only [contVs, List.getElem_map, List.getElem_range]
              rw [hContValEq cL hcL ρ pVals hfit ρ, hContValEq cL hcL ρ pVals hfit σ_r]
            rwa [hvEq]
          · have hsub : cL + 1 = grpNames.length - n := by omega
            have hsnoc : cons (contVs[cL]'(by simp [contVs]; exact hcL)) (consList (contVs.take cL) σ_r) =
                consList (contVs.take (grpNames.length - n)) σ_r := by
              rw [← hsub, List.take_succ_eq_append_getElem (by simp [contVs]; exact hcL), consList_append]; rfl
            rw [hsub, hsnoc]; exact ih (by omega)
      simpa [consList] using hgo grpNames.length (Nat.le_refl _)
    have hSatC := sat_reverse_of_spineFit hSpCont
    have hSatR := rpf.hSat ρ pVals hfit
    have hApp : ∀ (A B : List AnnotTerm) (xs' : List V) (τ : Nat → V),
        A.length = xs'.length → Sat V A (consList xs' τ) → Sat V B τ → Sat V (A ++ B) (consList xs' τ) := by
      intro A B xs' τ hlen hA hB q F hq
      by_cases hqA : q < A.length
      · rw [List.getElem?_append_left hqA] at hq; exact hA q F hq
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hqA)] at hq
        have hstep := hB (q - A.length) F hq
        have hsh : (fun j => consList xs' τ (j + q + 1)) = (fun j => τ (j + (q - A.length) + 1)) := by
          funext j; rw [consList_get_ge _ _ _ (by omega), hlen]; congr 1; omega
        have hget : consList xs' τ q = τ (q - A.length) := by
          rw [consList_get_ge _ _ _ (by omega), hlen]
        rw [hget, hsh]; exact hstep
    have hcons : consList (holeVsAux ρ pVals) (consList pVals ρ) = consList contVs σ_r := by
      simp only [holeVsAux, rootVs, contVs, σ_r, consList_append]
    rw [hcons]
    exact hApp _ _ contVs σ_r (by simp [hContHoleTyLen, contVs]) hSatC hSatR
  -- Prove `hCtxAux`, `hLbAux`, `hWScopedAux`
  have hSatDrop : ∀ (A B : List AnnotTerm) (σ : Nat → V),
      Sat V (A ++ B) σ → Sat V B (shiftE A.length 0 σ) := by
    intro A
    induction A with
    | nil => intro B σ h0; simpa [shiftE_zero_zero] using h0
    | cons a A ih =>
      intro B σ h0
      have h1 := ih B (fun j => σ (j + 1)) (Sat_tail h0)
      have hsh : shiftE (a :: A).length 0 σ = shiftE A.length 0 (fun j => σ (j + 1)) := by
        funext j; simp only [shiftE, List.length_cons, Nat.not_lt_zero, ↓reduceIte]; congr 1
      rwa [hsh]
  have hFrameEq : ∀ (n : Nat) (σ : Nat → V),
      consList (Ix.Kernel.Semantics.frameIdx n σ) (shiftE n 0 σ) = σ := by
    intro n σ; funext j
    by_cases hj : j < n
    · rw [show j = (Ix.Kernel.Semantics.frameIdx n σ).length - 1 - (n - 1 - j) by
          rw [frameIdx_length]; omega,
        consList_getElem _ _ (n - 1 - j) (by rw [frameIdx_length]; omega)]
      simp [Ix.Kernel.Semantics.frameIdx, show n - 1 - (n - 1 - j) = j by omega]
    · rw [consList_get_ge _ _ _ (by rw [frameIdx_length]; omega), frameIdx_length]
      simp [shiftE, show j - n + n = j by omega]
  have hAllFvsLen : (w.g.params ++ holes0 ++ contHoles).length = spec.posCtx.hi + grpNames.length := by
    simp [h.g_params_len, hHolesLen, contHoles]; omega
  have hAllAsLen : (rb.paramAs ++ rpf.holeTyAs ++ contHoleTyAs).length = spec.posCtx.hi + grpNames.length := by
    simp [rb.hParamAsLen, rpf.hHoleTyLen, hContHoleTyLen]; omega
  have hCtxAux : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) e →
      CtxOk m φ (spec.posCtx.hi + grpNames.length) Δ_aux e := by
    intro e hfm
    have h1 := fvarLeavesMatch_ctxOkPrefix (m := m) (φ := φ)
      (fvs := w.g.params ++ holes0 ++ contHoles)
      (As := rb.paramAs ++ rpf.holeTyAs ++ contHoleTyAs)
      (by rw [hAllAsLen, hAllFvsLen])
      (fun r fv a hfv ha => by
        have hlen1 : (w.g.params ++ holes0).length = spec.posCtx.hi := by
          simp [h.g_params_len, hHolesLen]; omega
        have hlen2 : (rb.paramAs ++ rpf.holeTyAs).length = spec.posCtx.hi := by
          simp [rb.hParamAsLen, rpf.hHoleTyLen]; omega
        by_cases h1 : r < spec.posCtx.hi
        · rw [List.getElem?_append_left (by omega)] at hfv
          rw [List.getElem?_append_left (by omega)] at ha
          have htake : ((rb.paramAs ++ rpf.holeTyAs ++ contHoleTyAs).take r).reverse =
              ((rb.paramAs ++ rpf.holeTyAs).take r).reverse := by
            rw [List.take_append_of_le_length (by omega)]
          by_cases h2 : r < spec.nP
          · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact h2)] at hfv
            rw [List.getElem?_append_left (by rw [rb.hParamAsLen]; exact h2)] at ha
            obtain ⟨_, hws, _, _, hden, hwd⟩ := rb.hParamsFvs r fv a hfv ha
            refine ⟨hws, hden, fun σ hsat => hwd σ ?_⟩
            rw [htake, List.take_append_of_le_length (by rw [rb.hParamAsLen]; omega)] at hsat
            exact hsat
          · rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len] at hfv
            rw [List.getElem?_append_right (by rw [rb.hParamAsLen]; omega), rb.hParamAsLen] at ha
            have hlt : r - spec.nP < k := by omega
            obtain ⟨hws, _, hden⟩ := rpf.hHoleDen (r - spec.nP) fv a hfv ha
            rw [show spec.nP + (r - spec.nP) = r by omega] at hws hden
            refine ⟨hws, hden, fun σ hsat => ?_⟩
            rw [htake] at hsat
            have htake2 : ((rb.paramAs ++ rpf.holeTyAs).take r).reverse =
                (rpf.holeTyAs.take (r - spec.nP)).reverse ++ rb.paramAs.reverse := by
              rw [List.take_append, List.take_of_length_le (by rw [rb.hParamAsLen]; omega),
                  rb.hParamAsLen, List.reverse_append]
            rw [htake2] at hsat
            have hlenPre : (rpf.holeTyAs.take (r - spec.nP)).reverse.length = r - spec.nP := by
              simp [rpf.hHoleTyLen]; omega
            have hsatP : Sat V rb.paramAs.reverse (shiftE (r - spec.nP) 0 σ) := by
              rw [← hlenPre]; exact hSatDrop _ _ _ hsat
            have hspP : SpineFit (shiftE spec.nP 0 (shiftE (r - spec.nP) 0 σ)) rb.paramAs
                (Ix.Kernel.Semantics.frameIdx spec.nP (shiftE (r - spec.nP) 0 σ)) := by
              have h3 := spineFit_frameIdx_of_sat hsatP
              rwa [rb.hParamAsLen] at h3
            have hEqσ : σ = consList (Ix.Kernel.Semantics.frameIdx (r - spec.nP) σ)
                (consList (Ix.Kernel.Semantics.frameIdx spec.nP (shiftE (r - spec.nP) 0 σ))
                  (shiftE spec.nP 0 (shiftE (r - spec.nP) 0 σ))) := by
              rw [hFrameEq spec.nP, hFrameEq (r - spec.nP)]
            rw [hEqσ]
            exact rpf.hHoleTyWd (r - spec.nP) a ha _ _ _ hspP (frameIdx_length _ _)
        · rw [List.getElem?_append_right (by omega), hlen1] at hfv
          rw [List.getElem?_append_right (by omega), hlen2] at ha
          have hcL : r - spec.posCtx.hi < grpNames.length := by
            have := (List.getElem?_eq_some_iff.mp hfv).1; simp [contHoles] at this; exact this
          obtain ⟨hws, _, hden⟩ := hContHoleDen (r - spec.posCtx.hi) fv a hfv ha
          rw [show spec.posCtx.hi + (r - spec.posCtx.hi) = r by omega] at hws hden
          refine ⟨hws, hden, fun σ hsat => ?_⟩
          have htake : ((rb.paramAs ++ rpf.holeTyAs ++ contHoleTyAs).take r).reverse =
              (contHoleTyAs.take (r - spec.posCtx.hi)).reverse ++ rpf.Δ_root := by
            rw [List.take_append, List.take_of_length_le (by omega), hlen2,
                List.reverse_append, List.reverse_append, rpf.hΔEq]
          rw [htake] at hsat
          have hlenPre : (contHoleTyAs.take (r - spec.posCtx.hi)).reverse.length = r - spec.posCtx.hi := by
            simp [hContHoleTyLen]; omega
          have hsatR : Sat V rpf.Δ_root (shiftE (r - spec.posCtx.hi) 0 σ) := by
            rw [← hlenPre]; exact hSatDrop _ _ _ hsat
          have haEq : a = (hInstRead (r - spec.posCtx.hi) hcL).choose.liftN (r - spec.posCtx.hi) 0 := by
            simp only [contHoleTyAs, List.getElem?_map, List.getElem?_range hcL, Option.map_some,
              dif_pos hcL, Option.some.injEq] at ha
            exact ha.symm
          have hwdR := ((hInstRead (r - spec.posCtx.hi) hcL).choose_spec.2.2 _ hsatR).1
          have hEqσ : σ = consList (Ix.Kernel.Semantics.frameIdx (r - spec.posCtx.hi) σ)
              (shiftE (r - spec.posCtx.hi) 0 σ) := (hFrameEq _ _).symm
          have hwdLift := (wellDenotedV_liftN_consList
            (Ix.Kernel.Semantics.frameIdx (r - spec.posCtx.hi) σ)
            (shiftE (r - spec.posCtx.hi) 0 σ)
            (hInstRead (r - spec.posCtx.hi) hcL).choose).mpr hwdR
          rw [frameIdx_length, ← hEqσ, ← haEq] at hwdLift
          exact hwdLift) hfm
    have hrev : (rb.paramAs ++ rpf.holeTyAs ++ contHoleTyAs).reverse = Δ_aux := by
      simp [Δ_aux, rpf.hΔEq, List.reverse_append]
    rw [hAllFvsLen, hrev] at h1
    exact h1.toCtxOk
  have hLbAux : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) e →
      Expr.LeavesBounded e := by
    intro e hfm
    have hlen1 : (w.g.params ++ holes0).length = spec.posCtx.hi := by
      simp [h.g_params_len, hHolesLen]; omega
    refine fvarLeavesMatch_leavesBounded (fun r fv hfv => ?_) hfm
    by_cases h1 : r < spec.posCtx.hi
    · rw [List.getElem?_append_left (by omega)] at hfv
      by_cases h2 : r < spec.nP
      · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact h2)] at hfv
        exact (rb.hParamsFvs r fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h2))).2.2.1
      · rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len] at hfv
        exact (rpf.hHoleDen (r - spec.nP) fv _ hfv
          (List.getElem?_eq_getElem (by rw [rpf.hHoleTyLen]; omega))).2.1
    · rw [List.getElem?_append_right (by omega), hlen1] at hfv
      have hcL : r - spec.posCtx.hi < grpNames.length := by
        have := (List.getElem?_eq_some_iff.mp hfv).1; simp [contHoles] at this; exact this
      exact (hContHoleDen (r - spec.posCtx.hi) fv _ hfv
        (List.getElem?_eq_getElem (by rw [hContHoleTyLen]; exact hcL))).2.1
  have hWScopedAux : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) e →
      Expr.WScoped (spec.posCtx.hi + grpNames.length) e := by
    intro e hfm
    have hlen1 : (w.g.params ++ holes0).length = spec.posCtx.hi := by
      simp [h.g_params_len, hHolesLen]; omega
    have h1 := fvarLeavesMatch_wscoped (fvs := w.g.params ++ holes0 ++ contHoles) (fun r fv hfv => by
      by_cases h1 : r < spec.posCtx.hi
      · rw [List.getElem?_append_left (by omega)] at hfv
        by_cases h2 : r < spec.nP
        · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact h2)] at hfv
          exact (rb.hParamsFvs r fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h2))).2.1
        · rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len] at hfv
          have hws := (rpf.hHoleDen (r - spec.nP) fv _ hfv
            (List.getElem?_eq_getElem (by rw [rpf.hHoleTyLen]; omega))).1
          rwa [show spec.nP + (r - spec.nP) = r by omega] at hws
      · rw [List.getElem?_append_right (by omega), hlen1] at hfv
        have hcL : r - spec.posCtx.hi < grpNames.length := by
          have := (List.getElem?_eq_some_iff.mp hfv).1; simp [contHoles] at this; exact this
        have hws := (hContHoleDen (r - spec.posCtx.hi) fv _ hfv
          (List.getElem?_eq_getElem (by rw [hContHoleTyLen]; exact hcL))).1
        rwa [show spec.posCtx.hi + (r - spec.posCtx.hi) = r by omega] at hws) hfm
    rwa [hAllFvsLen] at h1
  -- Prove `hTargetsAux`
  let pArgsBack := pArgs.map (uReplaceFVars fRoot)
  have hpArgsBackOk : ∀ p (hp : p < pArgs.length),
      Expr.WScoped spec.nP (pArgsBack[p]'(by simp [pArgsBack]; exact hp)) ∧
      (pArgsBack[p]'(by simp [pArgsBack]; exact hp)).looseBVarsBounded 0 = true ∧
      ExprEqPW (pArgsBack[p]'(by simp [pArgsBack]; exact hp))
        (cd.ci.ds[p]'(hpArgsLen ▸ hp)) := by
    intro p hp
    simp only [pArgsBack, List.getElem_map]
    have hws0 : Expr.WScoped spec.posCtx.hi (pArgs[p]'hp) := hWsRoot (hpArgsOk _ (List.getElem_mem hp)).2.2.1
    have hwsB : Expr.WScoped spec.nP (uReplaceFVars fRoot (pArgs[p]'hp)) := by
      refine uReplaceFVars_wscoped (d := spec.nP) (f := fRoot) (fun r res hres => ?_) (fun r ty hm hnone => ?_)
      · simp only [fRoot, recNfBackMap] at hres
        split at hres
        · exact nomatch hres
        · split at hres
          · have hrK : r - spec.nP < k := by omega
            have hget : (rootMemberTargets spec w.g)[r - spec.nP]? =
                some ((rootMemberTargets spec w.g).getD (r - spec.nP) default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrK)]; rfl
            rw [hget] at hres; cases hres
            exact (rpf.hBackTargets (r - spec.nP) hrK).1
          · simp at hres
      · have hrLt : r < spec.posCtx.hi := Expr.fvarLeaves_fst_lt hws0 (r, ty) hm
        rcases hfRootOk r hrLt with ⟨_, hlt, _⟩ | ⟨_, hsome, _, _, _⟩
        · exact ⟨hlt, fvarLeaves_snd_wscoped hws0 (r, ty) hm⟩
        · rw [hsome] at hnone; exact nomatch hnone
    have hlbB : (uReplaceFVars fRoot (pArgs[p]'hp)).looseBVarsBounded 0 = true :=
      uReplaceFVars_looseBVarsBounded hfRootAll (hpArgsOk _ (List.getElem_mem hp)).1
    have hEqP := hpArgsBack p (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      List.getElem?_eq_getElem (by omega : p < cd.ci.ds.length), Option.getD_some] at hEqP
    exact ⟨hwsB, hlbB, hEqP⟩
  have hTargetsAux : ∀ r, r < k + grpNames.length →
      ∃ targ targA,
        (recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
          cd.ci.lvls pArgs grpNames)[r]? = some targ ∧
        Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ spec.nP targ = some targA ∧
        ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
          WellDenotedV V (consList pVals ρ) targA ∧
          interp V (consList pVals ρ) targA = (holeVsAux ρ pVals).getD r pt := by
    intro r hr
    have hrtLen : (rootMemberTargets spec w.g).length = k := by simp [rootMemberTargets, k]
    by_cases hrK : r < k
    · have hget : (recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
          cd.ci.lvls pArgs grpNames)[r]? = some ((rootMemberTargets spec w.g).getD r default) := by
        simp only [recContTargets]
        rw [List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega)]; rfl
      obtain ⟨hws, hlb, hden, hsem⟩ := rpf.hBackTargets r hrK
      refine ⟨_, _, hget, hws, hlb, hden, fun ρ pVals hfit => ?_⟩
      obtain ⟨hwd, heq⟩ := hsem ρ pVals hfit
      refine ⟨hwd, heq.trans ?_⟩
      simp only [holeVsAux, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; exact hrK), List.getElem?_map, List.getElem?_range hrK]; rfl
    · let cL := r - k
      have hcL : cL < grpNames.length := by omega
      have hget : (recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
          cd.ci.lvls pArgs grpNames)[r]? =
          some (Expr.mkAppN (.const (grpNames.getD cL default) cd.ci.lvls) pArgsBack) := by
        simp only [recContTargets]
        rw [List.getElem?_append_right (by omega), hrtLen, List.getElem?_map,
            List.getElem?_eq_getElem hcL, Option.map_some, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hcL]; rfl
      obtain ⟨hmL, hmName⟩ := hMLOk cL hcL
      obtain ⟨cvM, capsM, hfM, hψM⟩ := cd.hReads (mLOf cL) hmL
      obtain ⟨taM, abM, htaM, htaMEq, habMMap, habMPos, _⟩ := hψM ψ
      have hMemC := hMems cL hcL
      have hlpsM : cvM.levelParams = cd.cvC.levelParams := by
        cases hMemC with
        | mk hf' hlps' _ _ _ _ _ _ _ =>
          rw [← hmName, hfM] at hf'; simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hf'
          rw [hf'.1]; exact hlps'
      have hCapsNParM : pArgs.length = capsM.nparams := by
        have h1 := (cd.hOwn.capsCtors cd.mc cd.hmc cd.cvC cd.capsC (cd.hInd.symm ▸ cd.hFind)).2.2 ψ
        have h2 := (cd.hOwn.capsCtors (mLOf cL) hmL cvM capsM hfM).2.2 ψ
        omega
      let targ := Expr.mkAppN (.const (grpNames.getD cL default) cd.ci.lvls) pArgsBack
      let targA := AnnotTerm.mkAppN (m.acval (cd.D.member (mLOf cL)) ψ) cd.dsAs
      have hTargWs : Expr.WScoped spec.nP targ := by
        have go : ∀ (fn : Expr md) (xs : List (Expr md)), Expr.WScoped spec.nP fn →
            (∀ a ∈ xs, Expr.WScoped spec.nP a) → Expr.WScoped spec.nP (Expr.mkAppN fn xs) := by
          intro fn xs; induction xs generalizing fn with
          | nil => intro h0 _; exact h0
          | cons a xs ih =>
            intro hfn hxs
            exact ih (.app fn a) (by simp [Expr.WScoped, hfn, hxs a (.head _)])
              (fun b hb => hxs b (.tail _ hb))
        refine go _ pArgsBack (by simp [Expr.WScoped]) fun a ha => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
        have hp' : p < pArgs.length := by simp [pArgsBack] at hp; exact hp
        exact (hpArgsBackOk p hp').1
      have hTargLb : targ.looseBVarsBounded 0 = true := by
        refine mkAppN_lb0_of_parts rfl fun a ha => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
        have hp' : p < pArgs.length := by simp [pArgsBack] at hp; exact hp
        exact (hpArgsBackOk p hp').2.1
      have hTargDen : denoteMeta m.acval env φ spec.nP targ = some targA := by
        refine denoteMeta_mkAppN (by simp [pArgsBack, hpArgsLen, denoteMetaSpine_length_eq cd.hDsSp]) ?_
          fun p a aa ha haa => ?_
        · have hlenM : cd.ci.lvls.length = cvM.levelParams.length := by rw [hlpsM]; exact cd.hLvlsLen
          simp only [denoteMeta, ← hmName, hfM, ConstantInfo.toConstantVal, hlenM, ↓reduceIte,
            hlpsM]; rfl
        · have hpLt : p < pArgs.length := by have := (List.getElem?_eq_some_iff.mp ha).1; simp [pArgsBack] at this; exact this
          have hEqA : a = pArgsBack[p]'(by simp [pArgsBack]; exact hpLt) :=
            Option.some.inj (ha.symm.trans (List.getElem?_eq_getElem (by simp [pArgsBack]; exact hpLt)))
          subst hEqA
          have hdGet : cd.ci.ds[p]? = some (cd.ci.ds[p]'(by omega)) := List.getElem?_eq_getElem (by omega)
          obtain ⟨aa', haa', hdDen⟩ := denoteMetaSpine_getElem? cd.hDsSp p _ hdGet
          have haaEq : aa' = aa := Option.some.inj (haa'.symm.trans haa); subst haaEq
          exact (denoteMeta_of_exprEqPW (hpArgsBackOk p hpLt).2.2).trans hdDen
      refine ⟨targ, targA, hget, hTargWs, hTargLb, hTargDen, fun ρ pVals hfit => ?_⟩
      have hValEq : interp V (consList pVals ρ) targA = (holeVsAux ρ pVals).getD r pt := by
        rw [← hContValEq cL hcL ρ pVals hfit ρ]
        simp only [holeVsAux, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range, List.getElem?_map,
          List.getElem?_range hcL, Option.map_some, Option.getD_some, cL]
      have hParsLenM : (cd.D.pars (mLOf cL) ψ).length = cd.ci.nPc := by
        rw [cd.hClause.parsLen (mLOf cL) hmL ψ, (cd.hOwn.capsCtors (mLOf cL) hmL cvM capsM hfM).2.2 ψ,
            ← hCapsNParM, hpArgsLen, cd.hDsLen]
      have habMLen : abM.length = cd.ci.nPc + (cd.D.ids (mLOf cL) ψ).length := by
        have h1 := congrArg List.length habMMap
        simp only [List.length_map, List.length_append, hParsLenM] at h1; exact h1
      have hSplitM : mkPisAV abM (.sort (cd.D.w ψ)) =
          mkPisAV (abM.take cd.ci.nPc) (mkPisAV (abM.drop cd.ci.nPc) (.sort (cd.D.w ψ))) := by
        rw [← mkPisAV_append, List.take_append_drop]
      have hNameM : cvM.name = cd.D.member (mLOf cL) := Ix.Kernel.Semantics.Env.find?_name hfM
      have hMemM : interp V (consList pVals ρ) (m.acval (cd.D.member (mLOf cL)) ψ) ∈ˢ
          interp V (consList pVals ρ) (mkPisAV (abM.take cd.ci.nPc)
            (mkPisAV (abM.drop cd.ci.nPc) (.sort (cd.D.w ψ)))) := by
        rw [← hSplitM, ← htaMEq (consList pVals ρ), ← hNameM]
        exact u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfM) ψ taM htaM (consList pVals ρ)
      have hSpParM : SpineFit (consList pVals ρ) ((abM.take cd.ci.nPc).map (·.2.2))
          (cd.dsAs.map (interp V (consList pVals ρ))) := by
        have hTakeMap : (abM.take cd.ci.nPc).map (·.2.2) = cd.D.pars (mLOf cL) ψ := by
          rw [List.map_take, habMMap,
            List.take_append_of_le_length (by rw [hParsLenM]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [hParsLenM]; exact Nat.le_refl _)]
        rw [hTakeMap]
        have hpsFit := ((lfp_closed_params_ids m cd.hReads cd.hClause cd.hmc ψ).1 ρ (consList pVals ρ) _).mp
          (cd.hDsFit ρ pVals hfit).2
        have hsat := cd.hClause.parsSat (mLOf cL) hmL ψ _ (sat_reverse_of_spineFit hpsFit)
        exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hpsFit, ← cd.hClause.parsLen (mLOf cL) hmL ψ]) hsat
      have hWdTarg := wellDenotedV_mkAppN_of_mkPisAV
        (ab := abM.take cd.ci.nPc) (B := mkPisAV (abM.drop cd.ci.nPc) (.sort (cd.D.w ψ)))
        (f := m.acval (cd.D.member (mLOf cL)) ψ) (args := cd.dsAs)
        (by rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen, List.length_take, habMLen]; omega)
        ⟨m.acval_wellDenoted _ _ _, u.mp.acval_validV _ _ _⟩
        hMemM (cd.hDsFit ρ pVals hfit).1 hSpParM
        (fun q pq hpq hq0 => absurd hq0 (habMPos pq (List.mem_of_mem_take (List.mem_of_getElem? hpq))))
      exact ⟨hWdTarg.1, hValEq⟩
  -- Prove `hInstCurOk`
  have hInstCurOk : ∀ (j : Nat) (ctd : CtorDatum u h φ rb cd j)
      {cvCj : ConstantVal md} {instCur : Expr md},
      env.find? ctd.x.cv.name = some (.ctorInfo cvCj cd.capsC.nparams ctd.x.nF) →
      uNestCrest grpNames cd.ci.lvls pArgs contHoles
        (cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls) = some instCur →
      FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) instCur ∧
      instCur.looseBVarsBounded 0 = true ∧
      ExprEqPW (uReplaceFVars (recNfBackMap spec.nP (spec.posCtx.hi + grpNames.length)
        (recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
          cd.ci.lvls pArgs grpNames) []) instCur) ctd.x.tyD := by
    intro j ctd cvCj instCur hfCj hCrest
    have hwfCj := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfCj)
    have hctyNf : cvCj.type.hasFvar = false := hwfCj.1
    have hctyLb : cvCj.type.looseBVarsBounded 0 = true := hwfCj.2.2.2.1
    have hInstNf : (cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls).fvarLeaves = [] :=
      fvarLeaves_instantiateLevelParams_eq_nil hctyNf
    have hInstLb : (cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls).looseBVarsBounded 0 = true :=
      looseBVarsBounded_instantiateLevelParams hctyLb
    simp only [uNestCrest, uNestCanonCrest, Option.map_eq_some_iff] at hCrest
    obtain ⟨canon, ⟨body0, hbody0, rfl⟩, rfl⟩ := hCrest
    have hbody0Fvs : ∀ r ty, (r, ty) ∈ body0.fvarLeaves → r < pArgs.length := by
      intro r ty hm
      rcases uInstPisWith_fvarLeaves (uNestPhs pArgs.length) hbody0 (r, ty) hm with h1 | ⟨a, ha, h1⟩
      · rw [hInstNf] at h1; exact nomatch h1
      · exact uNestPhs_fvarLeaves_lt a ha r ty h1
    have hcanonFvs : ∀ r ty, (r, ty) ∈ (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0).fvarLeaves →
        r < pArgs.length + grpNames.length := by
      refine uReplaceApps_fvarLeaves_lt (fun c' us' r' hsub i ty hm => ?_)
        (fun r ty hm => Nat.lt_of_lt_of_le (hbody0Fvs r ty hm) (Nat.le_add_right _ _))
      simp only [uNestCanonSub] at hsub
      split at hsub
      · simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨idx, hidx, rfl⟩ := hsub
        have hlt := (findIdx?_eq_some_getElem hidx).1
        simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, _⟩ := Prod.mk.inj hm; omega
      · exact nomatch hsub
    have hInstTyFm : ∀ c', c' < grpNames.length →
        FvarLeavesMatch (w.g.params ++ holes0) (instTys.getD c' default) := by
      intro c' hc'
      have hMem := hMems c' hc'
      cases hMem with
      | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfM _ hinstM _ _ _ _ _ _ =>
        have hnfI := fvarLeaves_instantiateLevelParams_eq_nil
          (lps := cd.cvC.levelParams) (us := cd.ci.lvls)
          (m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfM)).1
        simp only [ConstantInfo.toConstantVal] at hnfI
        intro l hl
        rcases uInstPisWith_fvarLeaves pArgs hinstM l hl with h1 | ⟨d, hd, h1⟩
        · rw [hnfI] at h1; exact nomatch h1
        · exact (hpArgsOk d hd).2.2.1 l h1
    have hFmCur : FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles)
        (uReplaceFVars (uNestKeyMap pArgs contHoles)
          (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0)) := by
      intro l hl
      obtain ⟨idx, r, hidxLt, hkey, hmemR⟩ :=
        uReplaceFVars_fvarLeaves_of_total (M := pArgs.length + grpNames.length)
          (fun q hq => by
            by_cases h1 : q < pArgs.length
            · simp [uNestKeyMap, h1]
            · simp [uNestKeyMap, h1, contHoles]; omega)
          hcanonFvs hl
      by_cases h1 : idx < pArgs.length
      · simp only [uNestKeyMap, h1, ↓reduceIte] at hkey
        have hrMem : r ∈ pArgs := List.mem_of_getElem? hkey
        exact fvarLeavesMatch_mono_append (hpArgsOk r hrMem).2.2.1 l hmemR
      · simp only [uNestKeyMap, h1, ↓reduceIte] at hkey
        have hc' : idx - pArgs.length < grpNames.length := by omega
        simp only [contHoles, List.getElem?_map, List.getElem?_range hc', Option.map_some, Option.some.injEq] at hkey
        subst hkey
        simp only [Expr.fvarLeaves, List.mem_cons] at hmemR
        rcases hmemR with rfl | hmemR
        · refine ⟨.fvar (spec.posCtx.hi + (idx - pArgs.length)) (instTys.getD (idx - pArgs.length) default), ?_, rfl⟩
          rw [List.getElem?_append_right (by simp [h.g_params_len, hHolesLen]; omega)]
          rw [show (w.g.params ++ holes0).length = spec.posCtx.hi by simp [h.g_params_len, hHolesLen]; omega]
          simp [contHoles, List.getElem?_map, List.getElem?_range hc']
        · exact fvarLeavesMatch_mono_append (hInstTyFm (idx - pArgs.length) hc') l hmemR
    have hLbCur : (uReplaceFVars (uNestKeyMap pArgs contHoles)
        (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0)).looseBVarsBounded 0 = true := by
      have hbody0Lb : body0.looseBVarsBounded 0 = true :=
        uInstPisWith_looseBVarsBounded (uNestPhs pArgs.length)
          (fun a ha => by
            simp only [uNestPhs, List.mem_map, List.mem_range] at ha
            obtain ⟨_, _, rfl⟩ := ha; rfl)
          hInstLb hbody0
      have hcanonLb : (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0).looseBVarsBounded 0 = true := by
        refine uReplaceApps_looseBVarsBounded (fun c' us' r' hsub => ?_) hbody0Lb
        simp only [uNestCanonSub] at hsub
        split at hsub
        · simp only [Option.map_eq_some_iff] at hsub
          obtain ⟨_, _, rfl⟩ := hsub; rfl
        · exact nomatch hsub
      refine uReplaceFVars_looseBVarsBounded (fun q r hkey => ?_) hcanonLb
      by_cases h1 : q < pArgs.length
      · simp only [uNestKeyMap, h1, ↓reduceIte] at hkey
        exact (hpArgsOk r (List.mem_of_getElem? hkey)).1
      · simp only [uNestKeyMap, h1, ↓reduceIte] at hkey
        have hc' : q - pArgs.length < grpNames.length := by
          have := (List.getElem?_eq_some_iff.mp hkey).1; simp [contHoles] at this; exact this
        simp only [contHoles, List.getElem?_map, List.getElem?_range hc', Option.map_some, Option.some.injEq] at hkey
        subst hkey; rfl
    -- Back-substitution cancellation via `uReplaceFVars_compose` + `uReplaceFVars_uReplaceApps_cancel_raw` + `ExprEqPW.uInstPis`
    let contTargets := recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g) cd.ci.lvls pArgs grpNames
    let fAux := recNfBackMap spec.nP (spec.posCtx.hi + grpNames.length) contTargets []
    have hComp : uReplaceFVars fAux (uReplaceFVars (uNestKeyMap pArgs contHoles)
        (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0)) =
        uReplaceFVars (uNestKeyMap pArgsBack (grpNames.map fun gN => Expr.mkAppN (.const gN cd.ci.lvls) pArgsBack))
          (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0) := by
      rw [uReplaceFVars_compose]
      refine uReplaceFVars_eq_of_eq_on (M := pArgs.length + grpNames.length) (fun q hq => ?_) hcanonFvs
      by_cases h1 : q < pArgs.length
      · have hpGet : pArgs[q]? = some (pArgs[q]'h1) := List.getElem?_eq_getElem h1
        have hpaWs : Expr.WScoped spec.posCtx.hi (pArgs[q]'h1) := hWsRoot (hpArgsOk _ (List.getElem_mem h1)).2.2.1
        have hEqOn : uReplaceFVars fAux (pArgs[q]'h1) = uReplaceFVars fRoot (pArgs[q]'h1) := by
          refine uReplaceFVars_eq_of_eq_on (M := spec.posCtx.hi) (fun r hr => ?_)
            (fun r ty hm => Expr.fvarLeaves_fst_lt hpaWs (r, ty) hm)
          by_cases hrP : r < spec.nP
          · simp [fAux, fRoot, recNfBackMap, hrP]
          · simp only [fAux, fRoot, recNfBackMap, hrP, hr, ↓reduceIte,
              show r < spec.posCtx.hi + grpNames.length by omega, contTargets, recContTargets]
            rw [List.getElem?_append_left (by simp [rootMemberTargets]; omega)]
        simp only [uNestKeyMap, h1, hpGet, ↓reduceIte, pArgsBack, List.length_map, List.getElem?_map,
          Option.map_some, hEqOn]
      · have hc' : q - pArgs.length < grpNames.length := by omega
        have hchGet : contHoles[q - pArgs.length]? =
            some (.fvar (spec.posCtx.hi + (q - pArgs.length)) (instTys.getD (q - pArgs.length) default)) := by
          simp [contHoles, List.getElem?_map, List.getElem?_range hc']
        have hrtLen : (rootMemberTargets spec w.g).length = k := by simp [rootMemberTargets, k]
        have hctGet : contTargets[spec.posCtx.hi + (q - pArgs.length) - spec.nP]? =
            some (Expr.mkAppN (.const (grpNames[q - pArgs.length]'hc') cd.ci.lvls) pArgsBack) := by
          simp only [contTargets, recContTargets]
          rw [List.getElem?_append_right (by omega), hrtLen,
              show spec.posCtx.hi + (q - pArgs.length) - spec.nP - k = q - pArgs.length by omega,
              List.getElem?_map, List.getElem?_eq_getElem hc']; rfl
        simp only [uNestKeyMap, h1, hchGet, ↓reduceIte, pArgsBack, List.length_map,
          uReplaceFVars, fAux, recNfBackMap,
          show ¬(spec.posCtx.hi + (q - pArgs.length) < spec.nP) by omega,
          show spec.posCtx.hi + (q - pArgs.length) < spec.posCtx.hi + grpNames.length by omega,
          hctGet, Option.getD_some, List.getElem?_map, List.getElem?_eq_getElem hc', Option.map_some]
    have hCancel : uReplaceFVars fAux (uReplaceFVars (uNestKeyMap pArgs contHoles)
        (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0)) =
        uReplaceFVars (uNestKeyMap pArgsBack []) body0 := by
      rw [hComp]
      have hlenPB : pArgsBack.length = pArgs.length := by simp [pArgsBack]
      have h0 := uReplaceFVars_uReplaceApps_cancel_raw (names := grpNames) (us := cd.ci.lvls)
        (ds := pArgsBack) body0 (by rwa [hlenPB])
      simpa [hlenPB] using h0
    have hInstPB : uInstPisWith pArgsBack (cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls) =
        some (uReplaceFVars (uNestKeyMap pArgsBack []) body0) := by
      have hphs := uInstPisWith_uReplaceFVars_phs_go pArgsBack (k := 0) (g := fun _ => none)
        (f := uNestKeyMap pArgsBack [])
        (fun i ty hm => by rw [hInstNf] at hm; exact nomatch hm)
        (fun a ha => by
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
          have hp' : p < pArgs.length := by simp [pArgsBack] at hp; exact hp
          exact (hpArgsBackOk p hp').2.1)
        (fun _ _ h0 => nomatch h0)
        (fun _ h0 => nomatch h0)
        (fun r hr => by simp only [Nat.zero_add, uNestKeyMap, hr, ↓reduceIte])
        (by
          have hlenPB : pArgsBack.length = pArgs.length := by simp [pArgsBack]
          simpa [uNestPhs, hlenPB] using hbody0)
      simpa [uReplaceFVars_none_self] using hphs
    have hCvEq : cvCj = ctd.x.cv := by
      rw [ctd.hCtorFind] at hfCj
      simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfCj
      exact hfCj.1.symm
    have hTargetCtor : Ix.Kernel.targetCtorAt cd.ci ctd.x.cv =
        cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls := by
      have hMemNone : cd.ci.member = none := by
        obtain ⟨ci'', _, _, _, _, _, hci'', hmn, _⟩ := h.aux_classes c hckGe hc
        rw [cd.hci] at hci''; cases hci''; exact hmn
      simp [Ix.Kernel.targetCtorAt, hMemNone, hCvEq]
    have hTyDInst : uInstPisWith cd.ci.ds (cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls) =
        some ctd.x.tyD := by
      rw [← hTargetCtor]; exact ctd.hRecChecked.2.1
    have hBackEq : ExprEqPW (uReplaceFVars fAux (uReplaceFVars (uNestKeyMap pArgs contHoles)
        (uReplaceApps (uNestCanonSub grpNames cd.ci.lvls pArgs.length) 0 pArgs.length body0))) ctd.x.tyD := by
      rw [hCancel]
      exact ExprEqPW.uInstPis (by simp [pArgsBack, hpArgsLen])
        (fun p a₁ a₂ ha₁ ha₂ => by
          have hpLt : p < pArgs.length := by have := (List.getElem?_eq_some_iff.mp ha₁).1; simp [pArgsBack] at this; exact this
          have h1 : a₁ = pArgsBack[p]'(by simp [pArgsBack]; exact hpLt) :=
            Option.some.inj (ha₁.symm.trans (List.getElem?_eq_getElem (by simp [pArgsBack]; exact hpLt)))
          have h2 : a₂ = cd.ci.ds[p]'(by omega) :=
            Option.some.inj (ha₂.symm.trans (List.getElem?_eq_getElem (by omega)))
          subst h1; subst h2
          exact (hpArgsBackOk p hpLt).2.2)
        (ExprEqPW.refl _) hInstPB hTyDInst
    exact ⟨hFmCur, hLbCur, hBackEq⟩
  exact ⟨⟨holes0, rpf, pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc, hcLocLt, hGrpCLoc,
    hGrpClsCLoc, hGrpNodup, hGrpIff, hcIdxsLen, hInstTysLen, hpArgsLen, hpArgsOk, hpArgsBack,
    hMems, mLOf, hMLOk, hMLCLoc, pArgAs, hPArgAsSp, contHoles, rfl, contHoleTyAs, hContHoleTyLen,
    Δ_aux, rfl, hΔAuxLen, hCtxAux, hLbAux, hWScopedAux, holeVsAux, hHoleVsAuxLen, hSatAux,
    hTargetsAux, hInstCurOk⟩⟩

/-- Every recursive field `(i, t, tl)` of every constructor `(c, j)` admits a `RecFieldSem`. -/
theorem recFieldSem_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (hc : c < w.g.cls.length) (cd : ClassDatum u h φ rb c)
    (ctd : CtorDatum u h φ rb cd j)
    {i t tl : Nat} (hi : i < ctd.x.nF)
    (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl))
    (cdT : ClassDatum u h φ rb t) :
    Nonempty (RecFieldSem u h φ rb cd ctd i t tl cdT) := by
  let m := u.mp.base2
  -- Extract field `i`'s checked data from `ctd.hRecChecked`
  obtain ⟨hKindsLen, _, _, dfvs', dres', ws', hopD', hws', _, _, _, _, _, hRegime, hFields⟩ := ctd.hRecChecked
  rw [ctd.hopD] at hopD'; cases hopD'
  rw [ctd.hws] at hws'; cases hws'
  have hkindGet : ctd.x.kinds.getD i .ordinary = .recursive t tl := by
    rw [List.getD_eq_getElem?_getD, hkind]; rfl
  have hFieldI := hFields i hi
  dsimp only at hFieldI
  rw [hkindGet] at hFieldI
  obtain ⟨htLt, xs0, leaf0, I', us', hOpen0, hLeafFn0, hI'Eq, hus'Len, hus'Ev, hLeafArgsLen0,
    hXsMf, hIdxMf, hParArms⟩ := hFieldI
  have hctEq : w.g.cls.getD t default = cdT.ci := by
    rw [List.getD_eq_getElem?_getD, cdT.hci]; rfl
  rw [hctEq] at hI'Eq hus'Len hus'Ev hLeafArgsLen0 hIdxMf hParArms
  subst hI'Eq
  have hxs0Len : xs0.length = tl := openPisAtFvars_length hOpen0
  -- Shared `hParMatch` builder when `ExprEqPW leafB leaf0` (used by Regimes 1 & 2)
  have mkParMatchOfLeafEq : ∀ {xsB : List (Expr md)} {leafB : Expr md},
      xsB.length = tl →
      (∀ (q : Nat) fvB fv0, xsB[q]? = some fvB → xs0[q]? = some fv0 →
        ExprEqPW fvB.fvarTypeD fv0.fvarTypeD) →
      ExprEqPW leafB leaf0 →
      ∀ (p : Nat) (d₁ d₂ : Expr md) (a₁ a₂ : AnnotTerm),
        cdT.ci.ds[p]? = some d₁ → leafB.getAppArgs[p]? = some d₂ →
        denoteMeta m.acval env φ spec.nP d₁ = some a₁ →
        denoteMeta m.acval env φ (spec.nP + i + tl) d₂ = some a₂ →
        ∀ (ρ : Nat → V) (pVals vs xs : List V) (xDomAs : List AnnotTerm),
          xDomAs.length = tl →
          (∀ (q : Nat) fv xA, xsB[q]? = some fv → xDomAs[q]? = some xA →
            denoteMeta m.acval env φ (spec.nP + i + q) fv.fvarTypeD = some xA) →
          (∀ fv ∈ xsB, fv.fvarTypeD.looseBVarsBounded 0 = true) →
          (∀ (q : Nat) fv, xsB[q]? = some fv → fv.fvarTypeD.fvarsBelow (spec.nP + i + q)) →
          (∀ (q : Nat) xA, xDomAs[q]? = some xA →
            WellDenotedV V (consList (xs.take q) (consList vs (consList pVals ρ))) xA) →
          SpineFit ρ rb.paramAs pVals →
          SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs →
          SpineFit (consList vs (consList pVals ρ)) xDomAs xs →
          WellDenotedV V (consList xs (consList vs (consList pVals ρ))) a₂ →
          interp V (consList xs (consList vs (consList pVals ρ))) a₂ =
            interp V (consList xs (consList vs (consList pVals ρ))) (a₁.liftN (i + tl) 0) := by
    intro xsB leafB hxsBLen hXsEq hLeafEq p d₁ d₂B a₁ a₂ hd₁ hd₂B hden₁ hden₂
      ρ pVals vs xs xDomAs hxDomLen hxDomDen hxsBLb hxsBFb hxDomWd hfit hvs hxs ha₂Wd
    have hpLt : p < cdT.ci.nPc := by
      have := (List.getElem?_eq_some_iff.mp hd₁).1; rw [cdT.hDsLen] at this; exact this
    obtain ⟨d₁', d₂, hd₁', hd₂, hrel⟩ := hParArms p hpLt
    rw [hd₁] at hd₁'; cases hd₁'
    have hd₂Eq : ExprEqPW d₂B d₂ := (ExprEqPW.getAppFn_getAppArgs hLeafEq).2.2 p d₂B d₂ hd₂B hd₂
    have ha₁Wd : WellDenotedV V (consList pVals ρ) a₁ := by
      obtain ⟨a₁', ha₁', hden₁'⟩ := denoteMetaSpine_getElem? cdT.hDsSp p d₁ hd₁
      have hEq : a₁' = a₁ := Option.some.inj (hden₁'.symm.trans hden₁); subst hEq
      exact (cdT.hDsFit ρ pVals hfit).1 a₁' (List.mem_of_getElem? ha₁')
    exact recCtorParam_interp_eq u h φ rb cd ctd hi cdT hxs0Len hxsBFb hXsEq
      (List.mem_of_getElem? hd₁) hd₂Eq hden₁ hden₂ hrel hxDomLen hxDomDen hxsBLb hxsBLen
      hxDomWd hfit hvs hxs ha₁Wd ha₂Wd
  -- Shared builder from `(nfB, nfBA)` with `ExprEqPW nfB (ctd.ws.getD i default)` (Regimes 1 & 2)
  have mkOfEqW : ∀ {nfB : Expr md} {nfBA : AnnotTerm},
      Expr.WScoped (spec.nP + i) nfB →
      nfB.looseBVarsBounded 0 = true →
      denoteMeta m.acval env φ (spec.nP + i) nfB = some nfBA →
      ExprEqPW nfB (ctd.ws.getD i default) →
      (∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
        ∀ (vs : List V), SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs →
          WellDenotedV V (consList vs (consList pVals ρ)) nfBA ∧
          interp V (consList vs (consList pVals ρ)) (ctd.fBs.getD i default).2.2 =
            interp V (consList vs (consList pVals ρ)) nfBA) →
      Nonempty (RecFieldSem u h φ rb cd ctd i t tl cdT) := by
    intro nfB nfBA hWsB hLbB hDenB hEqW hSemB
    obtain ⟨xsB, leafB, hOpenB, hXsEq, hLeafEq⟩ := ExprEqPW.openPis hEqW.symm hOpen0
    have hxsBLen : xsB.length = tl := openPisAtFvars_length hOpenB
    obtain ⟨hFnEq, hArgsLenEq, hArgsEq⟩ := ExprEqPW.getAppFn_getAppArgs hLeafEq
    rw [hLeafFn0] at hFnEq
    cases hFnB : leafB.getAppFn with
    | const I_B usB =>
      rw [hFnB] at hFnEq
      obtain ⟨rfl, husBLen0, husBEv0⟩ := hFnEq
      refine recFieldSem_of_nfBack u h φ rb cd ctd hi cdT hOpen0 hLeafArgsLen0 hXsMf hIdxMf
        hLbB hWsB hDenB hOpenB hFnB (husBLen0.symm.trans hus'Len)
        (fun φ' => (husBEv0 φ').symm.trans (hus'Ev φ')) (hArgsLenEq.symm.trans hLeafArgsLen0)
        (fun q fvB fv0 h1 h2 => (hXsEq q fv0 fvB h2 h1).symm)
        (fun q aB a0 h1 h2 => by
          rw [List.getElem?_drop] at h1 h2
          exact (hArgsEq (cdT.ci.nPc + q) a0 aB h2 h1).symm)
        hSemB (mkParMatchOfLeafEq hxsBLen (fun q fvB fv0 h1 h2 => (hXsEq q fv0 fvB h2 h1).symm) hLeafEq.symm)
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [hFnB] at hFnEq; exact nomatch hFnEq
  rcases hRegime with ⟨_, hFlatEq⟩ | ⟨hck, hRootWalk⟩ | hckGe
  · -- Regime 1: Flat block
    have hdfv : ctd.dfvs[i]? = some (ctd.dfvs.getD i default) := by
      have hdfvsLen : ctd.dfvs.length = ctd.x.nF := openPisAtFvars_length ctd.hopD
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hfb : ctd.fBs[i]? = some (ctd.fBs.getD i default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; exact hi)]; rfl
    obtain ⟨_, _, hlbD, hwsD, hdenD⟩ := ctd.hfDoms i _ _ hdfv hfb
    refine mkOfEqW hwsD hlbD hdenD (hFlatEq i hi) fun ρ pVals hfit vs hvs => ?_
    have hvsLen : vs.length = i := by
      have h1 := SpineFit.length_eq hvs
      have hiLe : i ≤ ctd.fBs.length := by rw [ctd.hfBsLen]; omega
      simp [List.length_take, Nat.min_eq_left hiLe] at h1; exact h1
    have hdrop := wellDenotedV_mkPisAV_drop (as := vs) (by rw [hvsLen, ctd.hfBsLen]; exact Nat.le_of_lt hi)
      (ctd.hSem ρ pVals hfit).1 (by rw [hvsLen]; exact hvs)
    rw [hvsLen, List.drop_eq_getElem_cons (by rw [ctd.hfBsLen]; exact hi)] at hdrop
    have hEqFB : ctd.fBs[i]'(by rw [ctd.hfBsLen]; exact hi) = ctd.fBs.getD i default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; exact hi)]
    rw [hEqFB] at hdrop
    exact ⟨⟨(WellDenoted_pi V _ _ _ _ _ ▸ hdrop.1).1, (AnnotValid_pi V _ _ _ _ _ ▸ hdrop.2).1⟩, rfl⟩
  · -- Regime 2: Root nested constructor (`c < k`)
    obtain ⟨holes0, openedCur, tyC, sC, ords, domNfs, resArgs, _, hHolesLen, hHolesOk,
      hCrest, hCurLb, hCurWs, _, _, hCurInf, hCurSort, hRecPT, _, _, _, hBackCur, hBackNfs⟩ := hRootWalk
    have rpf : RootPosFrame u h φ rb holes0 :=
      Classical.choice (rootPosFrame_exists u h φ rb hHolesLen hHolesOk)
    have hPosHi : spec.posCtx.hi = spec.nP + spec.members.length := by
      simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
        UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs]
    -- `FvarLeavesMatch (w.g.params ++ holes0) openedCur` from `hCrest`!
    have hParamFvFm : ∀ (p : Nat) (fv : Expr md), w.g.params[p]? = some fv → FvarLeavesMatch w.g.params fv := by
      intro p fv hfv l hl
      have hpLt : p < spec.nP := by have := (List.getElem?_eq_some_iff.mp hfv).1; rw [h.g_params_len] at this; exact this
      have hpa : rb.paramAs[p]? = some (rb.paramAs[p]'(by rw [rb.hParamAsLen]; exact hpLt)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hpLt)
      obtain ⟨⟨dom, hfvEq⟩, _, _, hfmDom, _, _⟩ := rb.hParamsFvs p fv _ hfv hpa
      rw [hfvEq] at hl
      simp only [Expr.fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨fv, hfv, by rw [hfvEq]; rfl⟩
      · exact hfmDom l (by rw [hfvEq]; exact hl)
    have hCurFm : FvarLeavesMatch (w.g.params ++ holes0) openedCur := by
      have hwfCtor := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind)
      have hInstNf : (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams (spec.lps.map .param)).fvarLeaves = [] :=
        fvarLeaves_instantiateLevelParams_eq_nil hwfCtor.1
      simp only [uNestCrest, uNestCanonCrest, Option.map_eq_some_iff] at hCrest
      obtain ⟨canon, ⟨body0, hbody0, rfl⟩, rfl⟩ := hCrest
      have hbody0Fvs : ∀ r ty, (r, ty) ∈ body0.fvarLeaves → r < spec.nP := by
        intro r ty hm
        rcases uInstPisWith_fvarLeaves (uNestPhs w.g.params.length) hbody0 (r, ty) hm with h1 | ⟨a, ha, h1⟩
        · rw [hInstNf] at h1; exact nomatch h1
        · rw [h.g_params_len] at ha; exact uNestPhs_fvarLeaves_lt a ha r ty h1
      have hcanonFvs : ∀ r ty, (r, ty) ∈ (uReplaceApps (uNestCanonSub spec.memberNames (spec.lps.map .param) w.g.params.length) 0 w.g.params.length body0).fvarLeaves →
          r < spec.nP + spec.members.length := by
        refine uReplaceApps_fvarLeaves_lt (fun c' us' r' hsub r ty hm => ?_)
          (fun r ty hm => Nat.lt_of_lt_of_le (hbody0Fvs r ty hm) (Nat.le_add_right _ _))
        simp only [uNestCanonSub] at hsub
        split at hsub
        · simp only [Option.map_eq_some_iff] at hsub
          obtain ⟨idx, hidx, rfl⟩ := hsub
          have hlt : idx < spec.members.length := by
            have := (findIdx?_eq_some_getElem hidx).1; simpa [UniformBlockSpec.memberNames] using this
          simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
          obtain ⟨rfl, _⟩ := Prod.mk.inj hm; rw [h.g_params_len]; omega
        · exact nomatch hsub
      intro l hl
      obtain ⟨idx, r, hidxLt, hkey, hmemR⟩ :=
        uReplaceFVars_fvarLeaves_of_total (M := spec.nP + spec.members.length)
          (fun q hq => by
            by_cases h1 : q < spec.nP
            · simp [uNestKeyMap, h.g_params_len, h1]
            · simp [uNestKeyMap, h.g_params_len, h1, hHolesLen]; omega)
          hcanonFvs hl
      by_cases h1 : idx < spec.nP
      · simp only [uNestKeyMap, h.g_params_len, h1, ↓reduceIte] at hkey
        exact fvarLeavesMatch_mono_append (hParamFvFm idx r hkey) l hmemR
      · simp only [uNestKeyMap, h.g_params_len, h1, ↓reduceIte] at hkey
        have hmLt : idx - spec.nP < spec.members.length := by omega
        obtain ⟨synM, instM, hsynM, hinstM, hEqH⟩ := hHolesOk (idx - spec.nP) hmLt
        rw [hEqH] at hkey; cases hkey
        simp only [Expr.fvarLeaves, List.mem_cons] at hmemR
        rcases hmemR with rfl | hmemR
        · refine ⟨.fvar (spec.nP + (idx - spec.nP)) instM, ?_, rfl⟩
          rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len]
          simpa [Nat.add_sub_cancel_left] using hEqH
        · have hSynMNf : synM.hasFvar = false := by
            obtain ⟨_, syn2, _, _, hsyn2, hnf, _⟩ := rb.synOk (idx - spec.nP) hmLt
            rw [hsynM] at hsyn2; cases hsyn2; exact hnf
          rcases uInstPisWith_fvarLeaves w.g.params hinstM l hmemR with h0 | ⟨d, hd, h0⟩
          · rw [fvarLeaves_eq_nil_of_not_hasFvar hSynMNf] at h0; exact nomatch h0
          · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hd
            exact fvarLeavesMatch_mono_append (hParamFvFm p _ (List.getElem?_eq_getElem hp)) l h0
    let rootHoleVs : (Nat → V) → List V → List V := fun ρ pVals =>
      (List.range spec.members.length).map fun mm =>
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
    obtain ⟨hWsB, hLbB, nfBA, hDenB, hSemB⟩ := posTeleD_nfBack_wd_interp u h φ rb cd ctd
      (base := spec.posCtx.hi) (Δ_base := rpf.Δ_root) (holeVs := rootHoleVs)
      (by omega) rpf.hΔLen (by simp [rootMemberTargets, hPosHi]) (fun _ _ _ => by simp [rootHoleVs, hPosHi])
      ⟨hCurWs, hCurLb, rpf.hLb hCurFm⟩ (rpf.hCtx hCurFm) hCurInf hCurSort hRecPT.toPosTeleD hBackCur
      rpf.hSat (fun r hr => by
        have hrK : r < spec.members.length := by omega
        have hget : (rootMemberTargets spec w.g)[r]? = some ((rootMemberTargets spec w.g).getD r default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrK)]; rfl
        obtain ⟨hws, hlb, hden, hsem⟩ := rpf.hBackTargets r hrK
        exact ⟨_, _, hget, hws, hlb, hden, fun ρ pVals hfit => by
          obtain ⟨hwd, heq⟩ := hsem ρ pVals hfit
          exact ⟨hwd, heq.trans (by simp [rootHoleVs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrK])⟩⟩)
      hi
    exact mkOfEqW hWsB hLbB hDenB (hBackNfs i hi) hSemB
  · -- Regime 3: Auxiliary container class (`k ≤ c < K`) via `AuxSeedFrame` + `RecFieldK53J`
    have asf : AuxSeedFrame u h φ rb cd :=
      Classical.choice (auxSeedFrame_exists u h φ rb hckGe hc cd)
    have hMemCLoc := asf.hMems asf.cLoc asf.hcLocLt
    cases hMemCLoc with
    | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cvM capsM _ ctorsM hfM _ _ _ _ _ _ hCtorsLenM hCtorsM =>
      have hFindEq : cvM = cd.cvC ∧ capsM = cd.capsC := by
        rw [asf.hGrpCLoc, cd.hFind] at hfM
        simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hfM
        exact ⟨hfM.1.symm, hfM.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hFindEq
      obtain ⟨ciC, xsC, hciC, hxsC, hxsCLen, hperC⟩ := h.ctors_ok c hc
      rw [cd.hci] at hciC; cases hciC
      have hxsGet : w.g.ctors.getD c [] = xsC := by rw [List.getD_eq_getElem?_getD, hxsC]; rfl
      have hjX : j < xsC.length := by
        have := (List.getElem?_eq_some_iff.mp ctd.hx).1; rwa [hxsGet] at this
      have hjC : j < cd.ci.ctors.length := hxsCLen ▸ hjX
      have hjM : j < ctorsM.length := by
        obtain ⟨ci'', _, caps'', _, _, _, hci'', _, _, _, hFind'', _, _, _, _, _, _, _, _, hCLen0, _, _⟩ :=
          h.aux_classes c hckGe hc
        rw [cd.hci] at hci''; cases hci''
        rw [cd.hFind] at hFind''; simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFind''
        rw [← hFind''.2] at hCLen0; omega
      have hContCtor := hCtorsM j hjM
      cases hContCtor with
      | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ instCur tyCj sCj ords nfs resArgs fieldCalls
          hfCj hCrest hInfC hSortC hRecPT _ _ hK53All =>
        obtain ⟨ci'', _, caps'', _, _, _, hci'', _, _, _, hFind'', _, _, _, _, _, _, _, _, _, hCtorAlign0, _⟩ :=
          h.aux_classes c hckGe hc
        rw [cd.hci] at hci''; cases hci''
        rw [cd.hFind] at hFind''; simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFind''
        obtain ⟨rfl, rfl⟩ := hFind''
        obtain ⟨cA0, cn0, hcn0, hcA0, hname0, _⟩ := hCtorAlign0 j hjC
        have hxC : xsC[j]? = some ctd.x := by rw [← hxsGet]; exact ctd.hx
        have hcA0Eq : cA0 = (ctd.x.cv, ctd.x.nF) := by
          obtain ⟨cA1, x1, hcA1, hx1, hcv1, hnF1, _⟩ := hperC j hjX
          rw [hxC] at hx1; cases hx1
          rw [hcA0] at hcA1; cases hcA1
          exact Prod.ext hcv1.symm hnF1.symm
        have hKeyEq : cd.capsC.ctors.getD j default = ctd.x.cv.name := by
          rw [List.getD_eq_getElem?_getD, hcn0, Option.getD_some, ← hname0, hcA0Eq]
        rw [hKeyEq] at hfCj
        have hfCjEq : ctorsM[j].1 = ctd.x.cv ∧ ctorsM[j].2 = ctd.x.nF := by
          rw [ctd.hCtorFind] at hfCj
          simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfCj
          exact ⟨hfCj.1.symm, hfCj.2.2.symm⟩
        have hCrest' : uNestCrest asf.grpNames cd.ci.lvls asf.pArgs asf.contHoles
            (ctorsM[j].1.type.instantiateLevelParams ctorsM[j].1.levelParams cd.ci.lvls) = some instCur := by
          rwa [asf.hContHolesEq]
        have hfCj' : env.find? ctd.x.cv.name = some (.ctorInfo ctorsM[j].1 cd.capsC.nparams ctd.x.nF) := by
          rw [← hfCjEq.2]; exact hfCj
        obtain ⟨hCurFm, hCurLb, hBackCur⟩ := asf.hInstCurOk j ctd hfCj' hCrest'
        have hPosHi : spec.posCtx.hi = spec.nP + spec.members.length := by
          simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
            UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs]
        let contTargets := recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
          cd.ci.lvls asf.pArgs asf.grpNames
        have hContTargetsLen : contTargets.length = spec.posCtx.hi + asf.grpNames.length - spec.nP := by
          simp [contTargets, recContTargets, rootMemberTargets, UniformBlockSpec.memberNames, hPosHi]; omega
        have hRecPT' : PosTeleD (rulesJW (md := md)) env (spec.posCtx.pushCont asf.cIdxs)
            (spec.posCtx.hi + asf.grpNames.length) ctd.x.nF 0 instCur ords nfs
            (spec.posCtx.totalHoles + asf.cLoc) resArgs := by
          rw [← hfCjEq.2]; exact hRecPT.toPosTeleD
        obtain ⟨hWsB, hLbB, nfBA, hDenB, hSemB⟩ := posTeleD_nfBack_wd_interp u h φ rb cd ctd
          (base := spec.posCtx.hi + asf.grpNames.length) (Δ_base := asf.Δ_aux)
          (holeVs := asf.holeVsAux) (by omega) asf.hΔAuxLen hContTargetsLen
          (fun ρ pVals hfit => by rw [asf.hHoleVsAuxLen ρ pVals hfit]; omega)
          ⟨asf.hWScopedAux hCurFm, hCurLb, asf.hLbAux hCurFm⟩ (asf.hCtxAux hCurFm)
          hInfC hSortC hRecPT' hBackCur asf.hSatAux
          (fun r hr => asf.hTargetsAux r (by omega)) hi
        -- Extract `RecFieldK53J` for field `i`!
        obtain ⟨_, hK53⟩ := hK53All c cd.ci xsC ctd.x ctd.dfvs ctd.dres ctd.ws
          asf.hGrpClsCLoc cd.hci hxsC hxC ctd.hopD ctd.hws i t tl hkind
        rw [hctEq] at hK53
        obtain ⟨_, teleRef, leafRef, teleW, leafW, I_W, usW, hStripRef, hStripW, hTeleLenEq, hTelePW,
          hLeafWFn, hIWEq, hLeafWArgsLen, hLeafRefArgsLen, hIdxPW, hClassMatch⟩ := hK53
        subst hIWEq
        obtain ⟨xsB, leafB, hOpenB⟩ := openPisAtFvars_exists_of_stripPis (d := spec.nP + i) hStripW
        have hxsBLen : xsB.length = tl := openPisAtFvars_length hOpenB
        have hTeleRefLen : teleRef.length = tl := by
          have go : ∀ (n : Nat) (e : Expr md) (bs : List (Expr md × BinderMeta)) (lf : Expr md),
              e.stripPis n = some (bs, lf) → bs.length = n := by
            intro n; induction n with
            | zero => intro _ _ _ h0; simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h0; rw [← h0.1]; rfl
            | succ n ih =>
              intro e bs lf h0
              cases e with
              | forallE _ bd _ =>
                simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h0
                obtain ⟨⟨bs0, lf0⟩, h1, h2⟩ := h0
                obtain ⟨rfl, _⟩ := Prod.mk.inj h2
                simp [ih _ _ _ h1]
              | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
                simp [Ix.Kernel.Expr.stripPis] at h0
          exact go tl _ teleRef leafRef hStripRef
        have hTeleWLen : teleW.length = tl := hTeleLenEq.trans hTeleRefLen
        obtain ⟨hxsBDoms, hleafBEq⟩ := openPisAtFvars_stripPis_instList hStripW hOpenB
        obtain ⟨hxs0Doms, hleaf0Eq⟩ := openPisAtFvars_stripPis_instList hStripRef hOpen0
        have hXsPairPW : ∀ (q : Nat) fvB fv0, xsB[q]? = some fvB → xs0[q]? = some fv0 → ExprEqPW fvB fv0 := by
          intro q fvB fv0 h1 h2
          obtain ⟨_, hEqB⟩ := openPisAtFvars_getElem? hOpenB h1
          obtain ⟨_, hEq0⟩ := openPisAtFvars_getElem? hOpen0 h2
          rw [hEqB, hEq0]; exact rfl
        have hXsDomPW : ∀ (q : Nat) fvB fv0, xsB[q]? = some fvB → xs0[q]? = some fv0 →
            ExprEqPW fvB.fvarTypeD fv0.fvarTypeD := by
          intro q fvB fv0 h1 h2
          have hqLt : q < tl := by have := (List.getElem?_eq_some_iff.mp h1).1; omega
          have hbW : teleW[q]? = some (teleW.getD q default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have hbR : teleRef[q]? = some (teleRef.getD q default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hxsBDoms q fvB _ h1 hbW, hxs0Doms q fv0 _ h2 hbR]
          refine instList_exprEqPW (by simp [hxsBLen, hxs0Len]) (fun k a₁ a₂ ha₁ ha₂ => ?_)
            (hTelePW q (by omega)).1
          have hkLt : k < q := by
            have := (List.getElem?_eq_some_iff.mp ha₁).1; simp only [List.length_take] at this; omega
          rw [List.getElem?_take_of_lt hkLt] at ha₁ ha₂
          exact hXsPairPW k a₁ a₂ ha₁ ha₂
        -- Decompose `leafB = instList xsB leafW` and `leaf0 = instList xs0 leafRef`
        have hLeafBDecomp : leafB = Expr.mkAppN (.const cdT.ci.ind usW) (leafW.getAppArgs.map (instList xsB)) :=
          calc leafB = instList xsB leafW := hleafBEq
            _ = instList xsB (Expr.mkAppN leafW.getAppFn leafW.getAppArgs) := by rw [Ix.Kernel.Expr.mkAppN_getApp]
            _ = Expr.mkAppN (.const cdT.ci.ind usW) (leafW.getAppArgs.map (instList xsB)) := by
              rw [hLeafWFn, instList_mkAppN, instList_const]
        have hLeafBFn : leafB.getAppFn = .const cdT.ci.ind usW := by
          rw [hLeafBDecomp, getAppFn_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]
        have hLeafBArgs : leafB.getAppArgs = leafW.getAppArgs.map (instList xsB) := by
          rw [hLeafBDecomp, getAppArgs_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]
        have hLeaf0Args : leaf0.getAppArgs = leafRef.getAppArgs.map (instList xs0) := by
          have h1 : leaf0 = Expr.mkAppN (instList xs0 leafRef.getAppFn) (leafRef.getAppArgs.map (instList xs0)) :=
            calc leaf0 = instList xs0 leafRef := hleaf0Eq
              _ = instList xs0 (Expr.mkAppN leafRef.getAppFn leafRef.getAppArgs) := by rw [Ix.Kernel.Expr.mkAppN_getApp]
              _ = Expr.mkAppN (instList xs0 leafRef.getAppFn) (leafRef.getAppArgs.map (instList xs0)) := instList_mkAppN ..
          rw [h1, getAppArgs_mkAppN_of_ne_app (instList_ne_app_of_fvars (fun v hv => by
            obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hv
            obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hOpen0 (List.getElem?_eq_getElem hq)
            exact ⟨spec.nP + i + q, dom, hEq⟩) (getAppFn_ne_app leafRef))]
        obtain ⟨husWLen, husWEv, _, hCMPer⟩ := hClassMatch
        refine recFieldSem_of_nfBack u h φ rb cd ctd hi cdT hOpen0 hLeafArgsLen0 hXsMf hIdxMf
          hLbB hWsB hDenB hOpenB hLeafBFn husWLen.symm (fun φ' => (husWEv φ').symm)
          (by rw [hLeafBArgs, List.length_map, hLeafWArgsLen]) hXsDomPW
          (fun q aB a0 h1 h2 => by
            have hqLt : q < cdT.ci.nIdx := by
              have := (List.getElem?_eq_some_iff.mp h1).1
              simp only [List.length_drop, hLeafBArgs, List.length_map, hLeafWArgsLen] at this; omega
            rw [hLeafBArgs, List.getElem?_drop, List.getElem?_map] at h1
            rw [hLeaf0Args, List.getElem?_drop, List.getElem?_map] at h2
            have hwGet : leafW.getAppArgs[cdT.ci.nPc + q]? = some (leafW.getAppArgs.getD (cdT.ci.nPc + q) default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            have hrGet : leafRef.getAppArgs[cdT.ci.nPc + q]? = some (leafRef.getAppArgs.getD (cdT.ci.nPc + q) default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            rw [hwGet, Option.map_some, Option.some.injEq] at h1
            rw [hrGet, Option.map_some, Option.some.injEq] at h2
            subst h1; subst h2
            exact instList_exprEqPW (by omega) hXsPairPW (hIdxPW q hqLt))
          hSemB (fun p d₁ d₂B a₁ a₂ hd₁ hd₂B hden₁ hden₂ ρ pVals vs xs xDomAs
            hxDomLen hxDomDen hxsBLb hxsBFb hxDomWd hfit hvs hxs ha₂Wd => by
            have hpLt : p < cdT.ci.nPc := by
              have := (List.getElem?_eq_some_iff.mp hd₁).1; rw [cdT.hDsLen] at this; exact this
            obtain ⟨d₁', d₂, hd₁', hd₂W, hrelCM⟩ := hCMPer p (by rw [cdT.hDsLen]; exact hpLt)
            rw [hd₁] at hd₁'; cases hd₁'
            rw [List.getElem?_take_of_lt hpLt] at hd₂W
            rw [hLeafBArgs, List.getElem?_map, hd₂W, Option.map_some, Option.some.injEq] at hd₂B
            subst hd₂B
            have hd₂Lb : d₂.looseBVarsBounded 0 = true := by
              rcases hrelCM with heqPW | ⟨d₂', heq2, _, _, hlb2', _, _⟩
              · exact (heqPW.looseBVarsBounded 0).symm.trans (cdT.hDsW d₁ (List.mem_of_getElem? hd₁)).2.1
              · exact (heq2.looseBVarsBounded 0).trans hlb2'
            have hInstEq : instList xsB d₂ = d₂ := instList_of_lb0 xsB hd₂Lb
            rw [hInstEq] at hden₂
            have ha₁Wd : WellDenotedV V (consList pVals ρ) a₁ := by
              obtain ⟨a₁', ha₁', hden₁'⟩ := denoteMetaSpine_getElem? cdT.hDsSp p d₁ hd₁
              have hEq : a₁' = a₁ := Option.some.inj (hden₁'.symm.trans hden₁); subst hEq
              exact (cdT.hDsFit ρ pVals hfit).1 a₁' (List.mem_of_getElem? ha₁')
            have hrel3 : ExprEqPW d₁ d₂ ∨
                (d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch w.g.params d₁ ∧
                 d₂.looseBVarsBounded 0 = true ∧ FvarLeavesMatch (w.g.params ++ ctd.dfvs.take i ++ xs0) d₂ ∧
                 (rulesJW (md := md)).defeq env (spec.nP + i + tl) d₁ d₂) ∨
                (d₂.fvarsBelow spec.nP ∧
                 ∃ d₂', ExprEqPW d₂ d₂' ∧
                   d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch w.g.params d₁ ∧
                   d₂'.looseBVarsBounded 0 = true ∧ FvarLeavesMatch w.g.params d₂' ∧
                   (rulesJW (md := md)).defeq env (spec.nP + spec.members.length)
                     (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
                       (Ix.Kernel.targetHoles w.memberSynTys spec.nP) d₁)
                     (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param)
                       (Ix.Kernel.targetHoles w.memberSynTys spec.nP) d₂')) := by
              rcases hrelCM with h1 | ⟨d₂', heq2, hlb1, hfm1, hlb2', hfm2', hde⟩
              · exact Or.inl h1
              · have hfb2 : d₂.fvarsBelow spec.nP := by
                  have h1 := fvarLeavesMatch_fvarsBelow hfm2'
                  rw [h.g_params_len] at h1
                  exact (heq2.fvarsBelow spec.nP).mpr h1
                exact Or.inr (Or.inr ⟨hfb2, d₂', heq2, hlb1, hfm1, hlb2', hfm2', hde⟩)
            exact recCtorParam_interp_eq u h φ rb cd ctd hi cdT hxs0Len hxsBFb hXsDomPW
              (List.mem_of_getElem? hd₁) (ExprEqPW.refl d₂) hden₁ hden₂ hrel3
              hxDomLen hxDomDen hxsBLb hxsBLen hxDomWd hfit hvs hxs ha₁Wd ha₂Wd)


end RecFieldSemSection

end Ix.Kernel.Model.Uniform
