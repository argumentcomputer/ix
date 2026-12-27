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

section FlatInductionSection
variable {V : Type w} [SetTheory V] {md : Mode}

/-- Shared flat-block recursive-field extractor into a separated tuple `S ≤ rb.D₀.carrier φ σB`:
used by BOTH Flat Arm 1 (`A_cj` canonical crest) and Flat Arm 2 (`RecRootCtorWalkJ` `domNfs`). -/
private theorem flat_hole_field_mem_sep {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (_hck : c < spec.members.length)
    (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    {i t tl : Nat} (hi : i < ctd.x.nF) (htk : t < spec.members.length)
    (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl))
    (cdT : ClassDatum u h φ rb t) (rfs : RecFieldSem u h φ rb cd ctd i t tl cdT)
    {domE : Expr md} {domEA : AnnotTerm}
    (hDomWs : Expr.WScoped (spec.nP + rb.D₀.k + i) domE)
    (hDomMf : exprMemberFree spec.memberNames domE = true)
    (hDomDen : denoteMeta u.mp.base2.acval env φ (spec.nP + rb.D₀.k + i) domE = some domEA)
    (hDomBack : ExprEqPW
      (uReplaceFVars (recNfBackMap spec.nP (spec.nP + rb.D₀.k) (rootMemberTargets spec w.g) (ctd.dfvs.take i)) domE)
      (ctd.ws.getD i default))
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    {S : Nat → V}
    (hSle : TupleLe rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) S (rb.D₀.carrier φ (consList pVals ρ)))
    {fs : List V}
    (hFsFit : SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs)
    (hFiMemS : fs.getD i pt ∈ˢ interp V (consList (fs.take i) (rb.D₀.frame φ (consList pVals ρ) S)) domEA)
    (hDomAvC : AnnotValid V (consList (fs.take i) (rb.D₀.frame φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)))) domEA)
    {xs : List V}
    (hXsFit : SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) :
    let σB := consList pVals ρ
    let isT := rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))
    appList (fs.getD i pt) xs ∈ˢ app (S t) (tupW (rb.D₀.u t φ) isT) := by
  let m := u.mp.base2
  let k := spec.members.length
  let σB := consList pVals ρ
  have htD₀ : t < rb.D₀.k := rb.hK.symm ▸ htk
  have htN : t < rb.D₀.N := rb.hN.symm ▸ htD₀
  have hD₀nd : rb.D₀.names.Nodup := u.lfpCover.nodup rb.D₀ rb.hD₀in
  have hD₀len : rb.D₀.names.length = rb.D₀.k := u.lfpCover.len rb.D₀ rb.hD₀in
  obtain ⟨hDTeq, hmcTEq, hψTEq, hdsTEq⟩ := cdT.hRoot htk
  have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hpFit).trans rb.hParamAsLen
  have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
  have hfsTakeLen : (fs.take i).length = i := by rw [List.length_take, hfsLen]; omega
  have hxsLen : xs.length = tl := by rw [hXsFit.length_eq, List.length_map, rfs.hxBsLen]
  -- Extract `rfs.leaf0.getAppFn = .const cdT.ci.ind us'` from `ctd.hRecChecked`
  have hLeaf0Fn : ∃ us', rfs.leaf0.getAppFn = .const cdT.ci.ind us' ∧
      cdT.ci.nPc = spec.nP := by
    have hkiD : ctd.x.kinds.getD i .ordinary = .recursive t tl := by
      rw [List.getD_eq_getElem?_getD, hkind]; rfl
    obtain ⟨_, _, _, dfvs', dres', ws', hop', hws', _, _, _, _, _, _, hfs'⟩ := ctd.hRecChecked
    have h1 := Option.some.inj (ctd.hopD.symm.trans hop')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h2 : ctd.ws = ws' := Option.some.inj (ctd.hws.symm.trans hws')
    subst h2
    have hfi := hfs' i hi
    dsimp only at hfi
    rw [hkiD] at hfi
    obtain ⟨_, xs', leaf', I', us', hop', hfn', hI', _⟩ := hfi
    have h3 := Option.some.inj (rfs.hOpen.symm.trans hop')
    obtain ⟨_, rfl⟩ := Prod.mk.inj h3
    have hciT : w.g.cls.getD t default = cdT.ci := by
      rw [List.getD_eq_getElem?_getD, cdT.hci]; rfl
    obtain ⟨_, _, ciT', _, _, hciT', _, _, _, _, hnPcT, _, _, _⟩ := h.member_classes t htk
    rw [cdT.hci] at hciT'; cases hciT'
    exact ⟨us', by rw [hfn', hI', hciT], hnPcT⟩
  obtain ⟨us0', hLeaf0Fn, hcdTnPc⟩ := hLeaf0Fn
  -- Build a `RootPosFrame` to get `hBackTargets` cleanly
  have hHoles0Ex : ∃ holes0 : List (Expr md), holes0.length = spec.members.length ∧
      ∀ m', m' < spec.members.length → ∃ synM instM,
        w.memberSynTys[m']? = some synM ∧ uInstPisWith w.g.params synM = some instM ∧
        holes0[m']? = some (.fvar (spec.nP + m') instM) := by
    have hEach : ∀ m', m' < spec.members.length → ∃ synM instM,
        w.memberSynTys[m']? = some synM ∧ uInstPisWith w.g.params synM = some instM := by
      intro m' hm'
      obtain ⟨mem', synTy', _, _, _, hsyn', hstrip', _, _⟩ := h.member_syn_ok m' hm'
      obtain ⟨instM, hinstM⟩ := uInstPisWith_exists_of_stripPis w.g.params (h.g_params_len.symm ▸ hstrip')
      exact ⟨synTy', instM, hsyn', hinstM⟩
    refine ⟨(List.range spec.members.length).map fun m' =>
        if hm' : m' < spec.members.length then .fvar (spec.nP + m') (hEach m' hm').choose_spec.choose
        else default, by simp, fun m' hm' => ?_⟩
    obtain ⟨h1, h2⟩ := (hEach m' hm').choose_spec.choose_spec
    exact ⟨(hEach m' hm').choose, (hEach m' hm').choose_spec.choose, h1, h2, by simp [hm']⟩
  obtain ⟨holes0, hH0Len, hH0⟩ := hHoles0Ex
  let rpf := Classical.choice (rootPosFrame_exists u h φ rb hH0Len hH0)
  -- Properties of `fBase := recNfBackMap spec.nP (spec.nP + rb.D₀.k) (rootMemberTargets spec w.g) (ctd.dfvs.take i)`
  let fBase : Nat → Option (Expr md) :=
    recNfBackMap spec.nP (spec.nP + rb.D₀.k) (rootMemberTargets spec w.g) (ctd.dfvs.take i)
  have hfBaseProp : ∀ idx r, fBase idx = some r →
      r.looseBVarsBounded 0 = true ∧ ∀ dom body bm, r ≠ .forallE dom body bm := by
    intro idx r hfi
    simp only [fBase, recNfBackMap] at hfi
    split at hfi
    · exact nomatch hfi
    · split at hfi
      · have hmLt : idx - spec.nP < spec.members.length := by
          have := (List.getElem?_eq_some_iff.mp hfi).1
          simp [rootMemberTargets, UniformBlockSpec.memberNames] at this; omega
        have hEqT : r = (rootMemberTargets spec w.g).getD (idx - spec.nP) default := by
          rw [List.getD_eq_getElem?_getD, hfi]; rfl
        have hLb := (rpf.hBackTargets (idx - spec.nP) hmLt).2.1
        rw [← hEqT] at hLb
        have hNotPi : ∀ (g : Expr md) (as : List (Expr md)),
            (∀ d b bm, g ≠ .forallE d b bm) → ∀ d b bm, Expr.mkAppN g as ≠ .forallE d b bm := by
          intro g as hg; induction as generalizing g with
          | nil => exact hg
          | cons a as ih => exact ih (.app g a) (fun _ _ _ h => nomatch h)
        have hEqApp : r = Expr.mkAppN (.const (spec.memberNames.getD (idx - spec.nP) default)
            (spec.lps.map .param)) w.g.params := by
          rw [hEqT]; simp [rootMemberTargets, List.getD_eq_getElem?_getD, UniformBlockSpec.memberNames, hmLt]
        exact ⟨hLb, by rw [hEqApp]; exact hNotPi _ _ (fun _ _ _ h => nomatch h)⟩
      · have hrLt : idx - (spec.nP + rb.D₀.k) < i := by
          have := (List.getElem?_eq_some_iff.mp hfi).1; rw [List.length_take] at this; omega
        rw [List.getElem?_take_of_lt hrLt] at hfi
        have hfb : ctd.fBs[idx - (spec.nP + rb.D₀.k)]? =
            some (ctd.fBs[idx - (spec.nP + rb.D₀.k)]'(by rw [ctd.hfBsLen]; omega)) :=
          List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)
        obtain ⟨⟨dom, hEq⟩, _⟩ := ctd.hfDoms (idx - (spec.nP + rb.D₀.k)) r _ hfi hfb
        rw [hEq]; exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  -- Peel `tl` Pis from `domE` alongside `rfs.hOpen`!
  obtain ⟨xsA, leafA, hopXsA, hxsALen, hLeafEq, hXsEqA⟩ :=
    openPisAtFvars_uReplaceFVars_exprEqPW tl hfBaseProp hDomWs hDomBack rfs.hOpen
  -- Read `domE` as `mkPisAV xBsA leafAA`
  have hStripA : ∃ xBsA leafAA,
      domEA = mkPisAV xBsA leafAA ∧
      xBsA.length = tl ∧
      denoteMeta m.acval env φ (spec.nP + rb.D₀.k + i + tl) leafA = some leafAA ∧
      ∀ q fv p, xsA[q]? = some fv → xBsA[q]? = some p →
        denoteMeta m.acval env φ (spec.nP + rb.D₀.k + i + q) fv.fvarTypeD = some p.2.2 := by
    have hgo : ∀ (n d : Nat) {e : Expr md} {ea : AnnotTerm} {fvs : List (Expr md)} {res : Expr md},
        openPisAtFvars n e d = some (fvs, res) →
        denoteMeta m.acval env φ d e = some ea →
        ∃ (bs : List (Nat × Nat × AnnotTerm)) (resA : AnnotTerm),
          ea = mkPisAV bs resA ∧ bs.length = n ∧
          denoteMeta m.acval env φ (d + n) res = some resA ∧
          ∀ q fv p, fvs[q]? = some fv → bs[q]? = some p →
            denoteMeta m.acval env φ (d + q) fv.fvarTypeD = some p.2.2 := by
      intro n; induction n with
      | zero =>
        intro d e ea fvs res hop hden
        simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        exact ⟨[], ea, rfl, rfl, by simpa using hden, fun _ _ _ h => by simp at h⟩
      | succ n ih =>
        intro d e ea fvs res hop hden
        cases e with
        | forallE dom body bm =>
          simp only [openPisAtFvars] at hop
          cases hrest : openPisAtFvars n (body.instantiate1 (.fvar d dom) 0) (d + 1) with
          | none => simp [hrest] at hop
          | some p =>
            rcases p with ⟨rest, res'⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hop
            obtain ⟨rfl, rfl⟩ := hop
            obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hden
            obtain ⟨bs, resA, rfl, hlen, hresDen, hdoms⟩ := ih (d + 1) hrest hba
            refine ⟨(0, pwBit φ bm.pw, da) :: bs, resA, rfl, by simp [hlen],
              by rwa [show d + (n + 1) = d + 1 + n by omega], fun q fv p hfv hp => ?_⟩
            cases q with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hfv hp
              subst hfv; subst hp; simpa [Expr.fvarTypeD] using hda
            | succ q' =>
              simp only [List.getElem?_cons_succ] at hfv hp
              have h1 := hdoms q' fv p hfv hp
              rwa [show d + (q' + 1) = d + 1 + q' by omega]
        | _ => simp [openPisAtFvars] at hop
    exact hgo tl (spec.nP + rb.D₀.k + i) hopXsA hDomDen
  obtain ⟨xBsA, leafAA, hDomEAEq, hxBsALen, hLeafADen, hxBsADen⟩ := hStripA
  -- Helper: every hole `spec.nP + mm` maps to a non-member-free term under any extension of `fBase`
  have hfHoleNonMf : ∀ (f' : Nat → Option (Expr md)),
      (∀ mm, mm < rb.D₀.k → f' (spec.nP + mm) = some ((rootMemberTargets spec w.g).getD mm default)) →
      ∀ mm, spec.nP ≤ mm → mm < spec.nP + rb.D₀.k →
        ∃ r, f' mm = some r ∧ exprMemberFree spec.memberNames r = false := by
    intro f' hf' mm hlo hhi
    have hmLt : mm - spec.nP < rb.D₀.k := by omega
    have hmK : mm - spec.nP < spec.members.length := rb.hK ▸ hmLt
    have hEq : spec.nP + (mm - spec.nP) = mm := by omega
    refine ⟨(rootMemberTargets spec w.g).getD (mm - spec.nP) default,
      by simpa [hEq] using hf' (mm - spec.nP) hmLt, ?_⟩
    have hget : (rootMemberTargets spec w.g).getD (mm - spec.nP) default =
        Expr.mkAppN (.const (spec.memberNames.getD (mm - spec.nP) default)
          (spec.lps.map .param)) w.g.params := by
      simp [rootMemberTargets, List.getD_eq_getElem?_getD, UniformBlockSpec.memberNames, hmK]
    rw [hget]
    cases hmf : exprMemberFree spec.memberNames
        (Expr.mkAppN (.const (spec.memberNames.getD (mm - spec.nP) default)
          (spec.lps.map .param)) w.g.params) with
    | false => rfl
    | true =>
      have h1 := ((exprMemberFree_mkAppN spec.memberNames _ _).mp hmf).1
      simp only [exprMemberFree, Bool.not_eq_true'] at h1
      have hmem : spec.memberNames.getD (mm - spec.nP) default ∈ spec.memberNames := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [UniformBlockSpec.memberNames]; exact hmK)]
        exact List.getElem_mem _
      rw [List.contains_iff_mem.mpr hmem] at h1; exact nomatch h1
  -- Reusable transport for ANY hole-free `eA` at `spec.nP + rb.D₀.k + i + q` matching `e0` at `spec.nP + i + q`!
  have hHoleFreeInterp : ∀ (q : Nat) (eA e0 : Expr md) (aA a0 : AnnotTerm), q ≤ tl →
      Expr.WScoped (spec.nP + rb.D₀.k + i + q) eA →
      exprNoFvarIn spec.nP (spec.nP + rb.D₀.k) eA = true →
      denoteMeta m.acval env φ (spec.nP + rb.D₀.k + i + q) eA = some aA →
      denoteMeta m.acval env φ (spec.nP + i + q) e0 = some a0 →
      ExprEqPW (uReplaceFVars (fun idx =>
          if idx < spec.nP + rb.D₀.k + i then fBase idx
          else (rfs.xs0.take q)[idx - (spec.nP + rb.D₀.k + i)]?) eA) e0 →
      ∀ (pre : List V), pre.length = q →
        interp V (consList pre (consList (fs.take i) (rb.D₀.frame φ σB S))) aA =
        interp V (consList pre (consList (fs.take i) σB)) a0 := by
    intro q eA e0 aA a0 hqLe hWsA hNoHole hDenA hDen0 hEq0 pre hpreLen
    -- Step 1: swap `S` to `rb.D₀.carrier φ σB` using `denoteMeta_noBVar_of_noFvarIn`!
    have hNb : NoBVar (fun b => (spec.nP + rb.D₀.k + i + q) - (spec.nP + rb.D₀.k) ≤ b ∧
        b < (spec.nP + rb.D₀.k + i + q) - spec.nP) aA :=
      denoteMeta_noBVar_of_noFvarIn (fun n ψ => m.acval_erase n ψ ▸ m.cval_closed n ψ)
        (by omega) hDenA hWsA hNoHole
    have hSwap : interp V (consList pre (consList (fs.take i) (rb.D₀.frame φ σB S))) aA =
        interp V (consList pre (consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB)))) aA := by
      refine interp_congr_noBVar aA hNb fun b hb => ?_
      by_cases hb1 : b < q
      · exact consList_get_lt pre _ _ b (by omega)
      · rw [consList_get_ge pre _ b (by omega), consList_get_ge pre _ b (by omega), hpreLen]
        by_cases hb2 : b - q < i
        · exact consList_get_lt (fs.take i) _ _ (b - q) (by omega)
        · rw [consList_get_ge (fs.take i) _ (b - q) (by omega),
              consList_get_ge (fs.take i) _ (b - q) (by omega), hfsTakeLen]
          have hgeK : rb.D₀.k ≤ b - q - i := by omega
          unfold LfpDatum.frame
          rw [consList_get_ge _ σB (b - q - i) (by simp; omega),
              consList_get_ge _ σB (b - q - i) (by simp; omega)]
          simp only [List.length_map, List.length_range]
    rw [hSwap]
    -- Step 2: replace `xs0[qIdx]` by `.fvar (spec.nP + i + qIdx) (.sort .zero)` so `WScoped` is trivial!
    let fQ' : Nat → Option (Expr md) := fun idx =>
      if idx < spec.nP then none
      else if idx < spec.nP + rb.D₀.k then (rootMemberTargets spec w.g)[idx - spec.nP]?
      else if idx < spec.nP + rb.D₀.k + i + q then some (.fvar (idx - rb.D₀.k) (.sort .zero))
      else none
    let raQ : Nat → AnnotTerm := fun idx =>
      if idx < spec.nP then .bvar (spec.nP + i + q - 1 - idx)
      else if idx < spec.nP + rb.D₀.k then
        (AnnotTerm.mkAppN (m.acval (rb.D₀.member (idx - spec.nP)) φ)
          ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))).liftN (i + q) 0
      else .bvar (spec.nP + i + q - 1 - (idx - rb.D₀.k))
    have hEqQ' : ExprEqPW (uReplaceFVars fQ' eA) e0 := by
      refine (uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hWsA) fun idx hidx => ?_).trans hEq0
      by_cases h1 : idx < spec.nP
      · simp [fQ', fBase, recNfBackMap, show idx < spec.nP + rb.D₀.k + i by omega, h1]; exact ExprEqPW.refl _
      · by_cases h2 : idx < spec.nP + rb.D₀.k
        · simp only [fQ', fBase, recNfBackMap, show idx < spec.nP + rb.D₀.k + i by omega, h1, h2, ↓reduceIte]
          have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
          have hget : (rootMemberTargets spec w.g)[idx - spec.nP]? =
              some ((rootMemberTargets spec w.g).getD (idx - spec.nP) default) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [rootMemberTargets, UniformBlockSpec.memberNames]; exact hmK)]; rfl
          rw [hget]; exact ExprEqPW.refl _
        · by_cases h3 : idx < spec.nP + rb.D₀.k + i
          · let rIdx := idx - (spec.nP + rb.D₀.k)
            have hrLt : rIdx < i := by omega
            have hfvD : ctd.dfvs[rIdx]? = some (ctd.dfvs.getD rIdx default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [openPisAtFvars_length ctd.hopD]; omega)]; rfl
            have hfbD : ctd.fBs[rIdx]? = some (ctd.fBs.getD rIdx default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)]; rfl
            obtain ⟨⟨dom, hEq⟩, _⟩ := ctd.hfDoms rIdx _ _ hfvD hfbD
            dsimp only [rIdx] at hrLt hfvD hEq
            simp only [fQ', fBase, recNfBackMap, h1, h2, h3, hidx, ↓reduceIte,
              List.getElem?_take_of_lt hrLt, hfvD, hEq, Option.getD_some]
            show idx - rb.D₀.k = spec.nP + (idx - (spec.nP + rb.D₀.k)); omega
          · let qIdx := idx - (spec.nP + rb.D₀.k + i)
            have hqIdx : qIdx < q := by omega
            have hfvX : rfs.xs0[qIdx]? = some (rfs.xs0.getD qIdx default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hXsLen]; omega)]; rfl
            obtain ⟨domX, hEqX⟩ := openPisAtFvars_getElem? rfs.hOpen hfvX
            dsimp only [qIdx] at hqIdx hfvX hEqX
            simp only [fQ', h1, h2, h3, hidx, ↓reduceIte, List.getElem?_take_of_lt hqIdx, hfvX, hEqX, Option.getD_some]
            show idx - rb.D₀.k = spec.nP + i + (idx - (spec.nP + rb.D₀.k + i)); omega
    have hfQ'Ok : ∀ idx, idx < spec.nP + rb.D₀.k + i + q →
        (fQ' idx = none ∧ idx < spec.nP + i + q ∧ raQ idx = .bvar (spec.nP + i + q - 1 - idx)) ∨
        (∃ r, fQ' idx = some r ∧ Expr.WScoped (spec.nP + i + q) r ∧ r.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ (spec.nP + i + q) r = some (raQ idx)) := by
      intro idx hidx
      by_cases h1 : idx < spec.nP
      · left; exact ⟨by simp [fQ', h1], by omega, by simp [raQ, h1]⟩
      · right
        by_cases h2 : idx < spec.nP + rb.D₀.k
        · have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
          obtain ⟨hWsT, hLbT, hDenT, _⟩ := rpf.hBackTargets (idx - spec.nP) hmK
          have hget : (rootMemberTargets spec w.g)[idx - spec.nP]? =
              some ((rootMemberTargets spec w.g).getD (idx - spec.nP) default) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [rootMemberTargets, UniformBlockSpec.memberNames]; exact hmK)]; rfl
          refine ⟨(rootMemberTargets spec w.g).getD (idx - spec.nP) default,
            by simp only [fQ', h1, h2, ↓reduceIte]; exact hget, hWsT.mono (by omega), hLbT, ?_⟩
          have hwe := denoteMeta_weaken_add m (φ := φ) (i + q) hWsT
          rw [← Nat.add_assoc, hDenT] at hwe; simpa [raQ, h1, h2] using hwe
        · refine ⟨.fvar (idx - rb.D₀.k) (.sort .zero), by simp [fQ', h1, h2, hidx],
            by simp [Expr.WScoped]; omega, rfl, ?_⟩
          rw [denoteMeta_fvar]; simp [raQ, h1, h2]
    have hfQ'Lb : ∀ idx r, fQ' idx = some r → r.looseBVarsBounded 0 = true := by
      intro idx r hfi
      simp only [fQ'] at hfi
      split at hfi
      · exact nomatch hfi
      · split at hfi
        · have hmK : idx - spec.nP < spec.members.length := by
            have := (List.getElem?_eq_some_iff.mp hfi).1
            simp [rootMemberTargets, UniformBlockSpec.memberNames] at this; omega
          have hEqT : r = (rootMemberTargets spec w.g).getD (idx - spec.nP) default := by
            rw [List.getD_eq_getElem?_getD, hfi]; rfl
          rw [hEqT]; exact (rpf.hBackTargets (idx - spec.nP) hmK).2.1
        · split at hfi
          · cases hfi; rfl
          · exact nomatch hfi
    obtain ⟨eb, hebDen, hebSem⟩ := denoteMeta_uReplaceFVars_wd_interp u.mp (φ := φ) (lps := []) (us := [])
      eA (spec.nP + rb.D₀.k + i + q) (spec.nP + i + q) fQ' raQ aA
      (fvarLeaves_lt_of_wscoped hWsA) hfQ'Ok hfQ'Lb hDenA
    rw [Ix.Kernel.exprInstLevelParams_nil] at hebDen
    have hebEq : eb = a0 := Option.some.inj
      (hebDen.symm.trans ((denoteMeta_of_exprEqPW hEqQ').trans hDen0))
    subst hebEq
    have hFrames : ∀ idx, idx < spec.nP + rb.D₀.k + i + q →
        WellDenotedV V (consList pre (consList (fs.take i) σB)) (raQ idx) ∧
        consList pre (consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB)))
          (spec.nP + rb.D₀.k + i + q - 1 - idx) =
          interp V (consList pre (consList (fs.take i) σB)) (raQ idx) := by
      intro idx hidx
      by_cases h1 : idx < spec.nP
      · simp only [raQ, h1, ↓reduceIte, interp_bvar]
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        rw [consList_get_ge pre _ _ (by omega), hpreLen,
            consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen,
            consList_get_ge pre _ _ (by omega), hpreLen,
            consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen]
        unfold LfpDatum.frame
        rw [consList_get_ge _ σB _ (by simp; omega)]
        simp only [List.length_map, List.length_range]
        congr 1; omega
      · by_cases h2 : idx < spec.nP + rb.D₀.k
        · have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
          have hmD : idx - spec.nP < rb.D₀.k := rb.hK.symm ▸ hmK
          simp only [raQ, h1, h2, ↓reduceIte]
          have hcons : consList pre (consList (fs.take i) σB) = consList (fs.take i ++ pre) σB := by
            rw [consList_append]
          have hlenPF : (fs.take i ++ pre).length = i + q := by simp [hpreLen, hfsTakeLen]
          have hBT := (rpf.hBackTargets (idx - spec.nP) hmK).2.2.2 ρ pVals hpFit
          refine ⟨?_, ?_⟩
          · rw [hcons, ← hlenPF]; exact (wellDenotedV_liftN_consList _ _ _).mpr hBT.1
          · rw [hcons, ← hlenPF, interp_liftN_consList, hBT.2]
            rw [consList_get_ge pre _ _ (by omega), hpreLen,
                consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen]
            have hpos : spec.nP + rb.D₀.k + i + q - 1 - idx - q - i = rb.D₀.k - 1 - (idx - spec.nP) := by omega
            rw [hpos]
            unfold LfpDatum.frame
            exact consList_range_map_get _ σB rb.D₀.k (idx - spec.nP) hmD
        · simp only [raQ, h1, h2, ↓reduceIte, interp_bvar]
          refine ⟨⟨trivial, trivial⟩, ?_⟩
          by_cases h3 : idx < spec.nP + rb.D₀.k + i
          · rw [consList_get_ge pre _ _ (by omega), hpreLen,
                consList_get_ge pre _ _ (by omega), hpreLen]
            have hposEq : spec.nP + rb.D₀.k + i + q - 1 - idx - q =
                spec.nP + i + q - 1 - (idx - rb.D₀.k) - q := by omega
            rw [hposEq]
            exact consList_get_lt (fs.take i) _ _ _ (by omega)
          · have hposEq : spec.nP + rb.D₀.k + i + q - 1 - idx =
                spec.nP + i + q - 1 - (idx - rb.D₀.k) := by omega
            rw [hposEq]
            exact consList_get_lt pre _ _ _ (by omega)
    exact (hebSem _ _ hFrames).2.symm
  -- Step A: every domain `xBsA[q]` is hole-free and equals `rfs.xBs0[q]` at BOTH `S` and `carrier`!
  have hDomEqAt : ∀ (X : Nat → V),
      (∀ (q : Nat) (pre : List V), q < tl → pre.length = q →
        ∀ pA p0, xBsA[q]? = some pA → rfs.xBs0[q]? = some p0 →
          interp V (consList pre (consList (fs.take i) (rb.D₀.frame φ σB X))) pA.2.2 =
          interp V (consList pre (consList (fs.take i) σB)) p0.2.2) := by
    intro X q pre hq hpreLen pA p0 hpA hp0
    let fvA := xsA.getD q default
    let fv0 := rfs.xs0.getD q default
    have hfvAGet : xsA[q]? = some fvA := by
      dsimp only [fvA]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hfv0Get : rfs.xs0[q]? = some fv0 := by
      dsimp only [fv0]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hXsLen]; omega)]; rfl
    have hdenA : denoteMeta m.acval env φ (spec.nP + rb.D₀.k + i + q) fvA.fvarTypeD = some pA.2.2 :=
      hxBsADen q fvA pA hfvAGet hpA
    have hden0 : denoteMeta m.acval env φ (spec.nP + i + q) fv0.fvarTypeD = some p0.2.2 :=
      (rfs.hxBsDen q fv0 p0 hfv0Get hp0).2
    let fQ : Nat → Option (Expr md) := fun idx =>
      if idx < spec.nP + rb.D₀.k + i then fBase idx
      else (rfs.xs0.take q)[idx - (spec.nP + rb.D₀.k + i)]?
    have hEqQ : ExprEqPW (uReplaceFVars fQ fvA.fvarTypeD) fv0.fvarTypeD := hXsEqA q hq
    have hMf0 : exprMemberFree spec.memberNames fv0.fvarTypeD = true :=
      rfs.hXsMf fv0 (List.mem_of_getElem? hfv0Get)
    have hNoHole : exprNoFvarIn spec.nP (spec.nP + rb.D₀.k) fvA.fvarTypeD = true :=
      exprNoFvarIn_of_uReplaceFVars_memberFree spec.memberNames
        (hfHoleNonMf fQ fun mm hmm => by
          have hmK : mm < spec.members.length := rb.hK ▸ hmm
          simp only [fQ, fBase, recNfBackMap, show spec.nP + mm < spec.nP + rb.D₀.k + i by omega,
            show ¬ spec.nP + mm < spec.nP by omega, show spec.nP + mm < spec.nP + rb.D₀.k by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [rootMemberTargets, UniformBlockSpec.memberNames]; exact hmK)]; rfl)
        fvA.fvarTypeD ((hEqQ.exprMemberFree spec.memberNames).trans hMf0)
    have hWsA : Expr.WScoped (spec.nP + rb.D₀.k + i + q) fvA.fvarTypeD :=
      (openPisAtFvars_WScoped hopXsA hDomWs).1 q _ hfvAGet
    have hNb : NoBVar (fun b => (spec.nP + rb.D₀.k + i + q) - (spec.nP + rb.D₀.k) ≤ b ∧
        b < (spec.nP + rb.D₀.k + i + q) - spec.nP) pA.2.2 :=
      denoteMeta_noBVar_of_noFvarIn (fun n ψ => m.acval_erase n ψ ▸ m.cval_closed n ψ)
        (by omega) hdenA hWsA hNoHole
    have hSwapX : interp V (consList pre (consList (fs.take i) (rb.D₀.frame φ σB X))) pA.2.2 =
        interp V (consList pre (consList (fs.take i) (rb.D₀.frame φ σB S))) pA.2.2 := by
      refine interp_congr_noBVar pA.2.2 hNb fun b hb => ?_
      by_cases hb1 : b < q
      · exact consList_get_lt pre _ _ b (by omega)
      · rw [consList_get_ge pre _ b (by omega), consList_get_ge pre _ b (by omega), hpreLen]
        by_cases hb2 : b - q < i
        · exact consList_get_lt (fs.take i) _ _ (b - q) (by omega)
        · rw [consList_get_ge (fs.take i) _ (b - q) (by omega),
              consList_get_ge (fs.take i) _ (b - q) (by omega), hfsTakeLen]
          unfold LfpDatum.frame
          rw [consList_get_ge _ σB (b - q - i) (by simp; omega),
              consList_get_ge _ σB (b - q - i) (by simp; omega)]
          simp only [List.length_map, List.length_range]
    rw [hSwapX]
    exact hHoleFreeInterp q fvA.fvarTypeD fv0.fvarTypeD pA.2.2 p0.2.2 (Nat.le_of_lt hq)
      hWsA hNoHole hdenA hden0 hEqQ pre hpreLen
  -- Step B: analyze `leafA` — its head MUST be `.fvar (spec.nP + t) _`, args are hole-free and match `rfs.idxAs0`!
  have hLeafWs : Expr.WScoped (spec.nP + rb.D₀.k + i + tl) leafA :=
    (openPisAtFvars_WScoped hopXsA hDomWs).2
  have hLeafMf : exprMemberFree spec.memberNames leafA = true := by
    have hgoM : ∀ (n d : Nat) {e : Expr md} {fvs : List (Expr md)} {res : Expr md},
        exprMemberFree spec.memberNames e = true →
        openPisAtFvars n e d = some (fvs, res) →
        exprMemberFree spec.memberNames res = true := by
      intro n; induction n with
      | zero =>
        intro d e fvs res hmf hop; simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨_, rfl⟩ := hop; exact hmf
      | succ n ih =>
        intro d e fvs res hmf hop
        cases e with
        | forallE dom body _ =>
          simp only [openPisAtFvars] at hop
          cases hrest : openPisAtFvars n (body.instantiate1 (.fvar d dom) 0) (d + 1) with
          | none => simp [hrest] at hop
          | some p =>
            rcases p with ⟨_, _⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hop
            obtain ⟨_, rfl⟩ := hop
            simp only [exprMemberFree, Bool.and_eq_true] at hmf
            exact ih (d + 1) (exprMemberFree_instantiate1 body (.fvar d dom) 0 hmf.2 rfl) hrest
        | _ => simp [openPisAtFvars] at hop
    exact hgoM tl (spec.nP + rb.D₀.k + i) hDomMf hopXsA
  let fFull : Nat → Option (Expr md) := fun idx =>
    if idx < spec.nP + rb.D₀.k + i then fBase idx else rfs.xs0[idx - (spec.nP + rb.D₀.k + i)]?
  have hLeafSplit : leafA = Expr.mkAppN leafA.getAppFn leafA.getAppArgs :=
    expr_eq_mkAppN_getAppFn_getAppArgs leafA
  have hLeafAppRep : uReplaceFVars fFull leafA =
      Expr.mkAppN (uReplaceFVars fFull leafA.getAppFn) (leafA.getAppArgs.map (uReplaceFVars fFull)) :=
    (congrArg (uReplaceFVars fFull) hLeafSplit).trans (uReplaceFVars_mkAppN fFull leafA.getAppFn leafA.getAppArgs)
  have hLeafFnMf : exprMemberFree spec.memberNames leafA.getAppFn = true :=
    ((exprMemberFree_mkAppN spec.memberNames _ _).mp (hLeafSplit ▸ hLeafMf)).1
  have hLeafFnWs : Expr.WScoped (spec.nP + rb.D₀.k + i + tl) leafA.getAppFn := by
    have hgo : ∀ {g : Expr md} {as : List (Expr md)},
        Expr.WScoped (spec.nP + rb.D₀.k + i + tl) (Expr.mkAppN g as) →
        Expr.WScoped (spec.nP + rb.D₀.k + i + tl) g := by
      intro g as; induction as generalizing g with
      | nil => exact id
      | cons a as ih => intro hw; have h1 := ih hw; simp only [Expr.WScoped] at h1; exact h1.1
    exact hgo (hLeafSplit ▸ hLeafWs)
  have hLeafArgsWs : ∀ a ∈ leafA.getAppArgs, Expr.WScoped (spec.nP + rb.D₀.k + i + tl) a := by
    have hgo : ∀ {g : Expr md} {as : List (Expr md)},
        Expr.WScoped (spec.nP + rb.D₀.k + i + tl) (Expr.mkAppN g as) →
        ∀ a ∈ as, Expr.WScoped (spec.nP + rb.D₀.k + i + tl) a := by
      intro g as; induction as generalizing g with
      | nil => intro _ _ ha; exact nomatch ha
      | cons a as ih =>
        intro hw x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hgo2 : ∀ {g' : Expr md} {bs : List (Expr md)},
              Expr.WScoped (spec.nP + rb.D₀.k + i + tl) (Expr.mkAppN g' bs) →
              Expr.WScoped (spec.nP + rb.D₀.k + i + tl) g' := by
            intro g' bs; induction bs generalizing g' with
            | nil => exact id
            | cons b bs ih2 => intro hw2; have h1 := ih2 hw2; simp only [Expr.WScoped] at h1; exact h1.1
          have h1 := hgo2 (g' := .app g x) (bs := as) hw; simp only [Expr.WScoped] at h1; exact h1.2
        · exact ih hw x hx'
    exact hgo (hLeafSplit ▸ hLeafWs)
  have hGetAppMk : ∀ (g : Expr md) (as : List (Expr md)),
      (Expr.mkAppN g as).getAppFn = g.getAppFn ∧
      (Expr.mkAppN g as).getAppArgs = g.getAppArgs ++ as := by
    intro g as; induction as generalizing g with
    | nil => simp [Expr.mkAppN]
    | cons a as ih =>
      obtain ⟨h1, h2⟩ := ih (.app g a)
      exact ⟨h1, by simpa [Expr.mkAppN, Expr.getAppArgs, List.append_assoc] using h2⟩
  -- Deduce `leafA.getAppFn = .fvar (spec.nP + t) hty`
  have hLeafFnEq : ∃ hty, leafA.getAppFn = .fvar (spec.nP + t) hty := by
    have hEqFn := (hLeafEq.getAppFn_getAppArgs).1
    rw [hLeafAppRep, (hGetAppMk _ _).1, hLeaf0Fn] at hEqFn
    have hcdTInd : cdT.ci.ind = rb.D₀.member t := by
      have := cdT.hInd; rw [hDTeq, hmcTEq] at this; exact this.symm
    cases hfn : leafA.getAppFn with
    | app f1 a1 => exact absurd hfn (getAppFn_not_app leafA f1 a1)
    | bvar _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [hfn] at hEqFn; exact hEqFn.elim
    | const I' us' =>
      rw [hfn] at hEqFn hLeafFnMf
      simp only [uReplaceFVars, Expr.getAppFn] at hEqFn
      have hIEq : I' = cdT.ci.ind := hEqFn.1
      rw [hIEq, hcdTInd] at hLeafFnMf
      simp only [exprMemberFree, Bool.not_eq_true'] at hLeafFnMf
      have hmem : rb.D₀.member t ∈ spec.memberNames := by
        rw [← rb.hNames]; unfold LfpDatum.member
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
      rw [List.contains_iff_mem.mpr hmem] at hLeafFnMf; exact nomatch hLeafFnMf
    | fvar idx hty =>
      rw [hfn] at hEqFn hLeafFnWs
      simp only [Expr.WScoped] at hLeafFnWs
      have hidxLt : idx < spec.nP + rb.D₀.k + i + tl := hLeafFnWs.1
      by_cases h1 : idx < spec.nP
      · simp only [uReplaceFVars, fFull, fBase, recNfBackMap, show idx < spec.nP + rb.D₀.k + i by omega,
          h1, ↓reduceIte] at hEqFn
        exact hEqFn.elim
      · by_cases h2 : idx < spec.nP + rb.D₀.k
        · let mm := idx - spec.nP
          have hmm : mm < rb.D₀.k := by omega
          have hmmK : mm < spec.members.length := rb.hK ▸ hmm
          have hgetT : (rootMemberTargets spec w.g)[mm]? =
              some (Expr.mkAppN (.const (spec.memberNames.getD mm default) (spec.lps.map .param)) w.g.params) := by
            simp [rootMemberTargets, UniformBlockSpec.memberNames, hmmK, List.getD_eq_getElem?_getD]
          dsimp only [mm] at hgetT
          simp only [uReplaceFVars, fFull, fBase, recNfBackMap, show idx < spec.nP + rb.D₀.k + i by omega,
            h1, h2, ↓reduceIte, hgetT, Option.getD_some] at hEqFn
          rw [(hGetAppMk _ _).1] at hEqFn
          have hNameEq : spec.memberNames.getD mm default = rb.D₀.member t := hEqFn.1.trans hcdTInd
          have hElemEq : rb.D₀.names[mm]'(by omega) = rb.D₀.names[t]'(by omega) := by
            have hL : rb.D₀.names.getD mm default = rb.D₀.names[mm]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            have hR : rb.D₀.names.getD t default = rb.D₀.names[t]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            unfold LfpDatum.member at hNameEq
            rw [← hL, ← hR, rb.hNames]; rwa [rb.hNames] at hNameEq
          have hmmEq : mm = t := nodup_getElem_inj hD₀nd (by omega) (by omega) hElemEq
          exact ⟨hty, by congr 1; omega⟩
        · by_cases h3 : idx < spec.nP + rb.D₀.k + i
          · have hrLt : idx - (spec.nP + rb.D₀.k) < i := by omega
            have hfvD : ctd.dfvs[idx - (spec.nP + rb.D₀.k)]? =
                some (ctd.dfvs.getD (idx - (spec.nP + rb.D₀.k)) default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [openPisAtFvars_length ctd.hopD]; omega)]; rfl
            have hfbD : ctd.fBs[idx - (spec.nP + rb.D₀.k)]? =
                some (ctd.fBs.getD (idx - (spec.nP + rb.D₀.k)) default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)]; rfl
            obtain ⟨⟨dom, hEq⟩, _⟩ := ctd.hfDoms (idx - (spec.nP + rb.D₀.k)) _ _ hfvD hfbD
            simp only [uReplaceFVars, fFull, fBase, recNfBackMap, h1, h2, h3, ↓reduceIte,
              List.getElem?_take_of_lt hrLt, hfvD, hEq, Option.getD_some] at hEqFn
            exact hEqFn.elim
          · have hqLt : idx - (spec.nP + rb.D₀.k + i) < tl := by omega
            have hfvX : rfs.xs0[idx - (spec.nP + rb.D₀.k + i)]? =
                some (rfs.xs0.getD (idx - (spec.nP + rb.D₀.k + i)) default) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hXsLen]; omega)]; rfl
            obtain ⟨domX, hEqX⟩ := openPisAtFvars_getElem? rfs.hOpen hfvX
            simp only [uReplaceFVars, fFull, h3, ↓reduceIte, hfvX, hEqX, Option.getD_some, Expr.getAppFn] at hEqFn
            exact hEqFn.elim
  obtain ⟨htyA, hLeafFnEq⟩ := hLeafFnEq
  -- Compare `leafA.getAppArgs` with `rfs.leaf0.getAppArgs.drop spec.nP`!
  have hLeafAppArgsEq : (uReplaceFVars fFull leafA).getAppArgs =
      w.g.params ++ leafA.getAppArgs.map (uReplaceFVars fFull) := by
    rw [hLeafAppRep, (hGetAppMk _ _).2, hLeafFnEq]
    have hgetT : (rootMemberTargets spec w.g)[t]? =
        some (Expr.mkAppN (.const (spec.memberNames.getD t default) (spec.lps.map .param)) w.g.params) := by
      simp [rootMemberTargets, UniformBlockSpec.memberNames, htk, List.getD_eq_getElem?_getD]
    simp only [uReplaceFVars, fFull, fBase, recNfBackMap, show spec.nP + t < spec.nP + rb.D₀.k + i by omega,
      show ¬ spec.nP + t < spec.nP by omega, show spec.nP + t < spec.nP + rb.D₀.k by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, hgetT, Option.getD_some, (hGetAppMk _ _).2]
    rfl
  have hLeafArgsLen : leafA.getAppArgs.length = cdT.ci.nIdx := by
    have h1 := (hLeafEq.getAppFn_getAppArgs).2.1
    rw [hLeafAppArgsEq, List.length_append, h.g_params_len, List.length_map, rfs.hLeafArgsLen, hcdTnPc] at h1
    omega
  -- Read `leafA` as `AnnotTerm.mkAppN (.bvar (rb.D₀.k - 1 - t + i + tl)) leafArgAs`
  rw [hLeafSplit, hLeafFnEq] at hLeafADen
  obtain ⟨hdA, leafArgAs, hhdA, hLeafArgSp, rfl⟩ := denoteMeta_mkAppN_inv hLeafADen
  simp only [denoteMeta_fvar, Option.some.injEq] at hhdA
  subst hhdA
  have hLeafArgAsLen : leafArgAs.length = cdT.ci.nIdx := by
    rw [← denoteMetaSpine_length_eq hLeafArgSp, hLeafArgsLen]
  -- Every `leafArgAs[q]` is hole-free and evaluates at `S` AND `carrier` to `rfs.idxAs0[q]` at `σB`!
  have hLeafArgsEval : ∀ (X : Nat → V) (ys : List V), ys.length = tl →
      leafArgAs.map (interp V (consList ys (consList (fs.take i) (rb.D₀.frame φ σB X)))) =
      rfs.idxAs0.map (interp V (consList ys (consList (fs.take i) σB))) := by
    intro X ys hysLen
    refine List.ext_getElem (by simp [hLeafArgAsLen, rfs.hidxAsLen]) fun q hq1 hq2 => ?_
    simp only [List.length_map, hLeafArgAsLen] at hq1
    simp only [List.getElem_map]
    let aE := leafA.getAppArgs.getD q default
    let aA := leafArgAs[q]'(by omega)
    let a0 := (rfs.leaf0.getAppArgs.drop cdT.ci.nPc).getD q default
    let a0A := rfs.idxAs0[q]'(by rw [rfs.hidxAsLen]; exact hq1)
    have haEGet : leafA.getAppArgs[q]? = some aE := by
      dsimp only [aE]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have haAGet : leafArgAs[q]? = some aA := List.getElem?_eq_getElem (by omega)
    have ha0Get : (rfs.leaf0.getAppArgs.drop cdT.ci.nPc)[q]? = some a0 := by
      dsimp only [a0]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_drop, rfs.hLeafArgsLen]; omega)]; rfl
    have ha0AGet : rfs.idxAs0[q]? = some a0A := List.getElem?_eq_getElem (by rw [rfs.hidxAsLen]; exact hq1)
    obtain ⟨aA', haA'Get, hdenAE⟩ := denoteMetaSpine_getElem? hLeafArgSp q aE haEGet
    have haAEq : aA' = aA := Option.some.inj (haA'Get.symm.trans haAGet)
    subst haAEq
    have hdenA0 : denoteMeta m.acval env φ (spec.nP + i + tl) a0 = some a0A :=
      (rfs.hidxAsDen q a0 a0A ha0Get ha0AGet).2
    have hEqArg : ExprEqPW (uReplaceFVars fFull aE) a0 := by
      have hL : (uReplaceFVars fFull leafA).getAppArgs[spec.nP + q]? = some (uReplaceFVars fFull aE) := by
        rw [hLeafAppArgsEq, List.getElem?_append_right (by rw [h.g_params_len]; exact Nat.le_add_right _ _),
          h.g_params_len, Nat.add_sub_cancel_left, List.getElem?_map, haEGet]; rfl
      have hR : rfs.leaf0.getAppArgs[spec.nP + q]? = some a0 := by
        rw [← hcdTnPc, ← List.getElem?_drop]; exact ha0Get
      exact (hLeafEq.getAppFn_getAppArgs).2.2 (spec.nP + q) _ _ hL hR
    have hMfA0 : exprMemberFree spec.memberNames a0 = true :=
      rfs.hIdxMf a0 (List.mem_of_getElem? ha0Get)
    have hNoHoleA : exprNoFvarIn spec.nP (spec.nP + rb.D₀.k) aE = true :=
      exprNoFvarIn_of_uReplaceFVars_memberFree spec.memberNames
        (hfHoleNonMf fFull fun mm hmm => by
          have hmK : mm < spec.members.length := rb.hK ▸ hmm
          simp only [fFull, fBase, recNfBackMap, show spec.nP + mm < spec.nP + rb.D₀.k + i by omega,
            show ¬ spec.nP + mm < spec.nP by omega, show spec.nP + mm < spec.nP + rb.D₀.k by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [rootMemberTargets, UniformBlockSpec.memberNames]; exact hmK)]; rfl)
        aE ((hEqArg.exprMemberFree spec.memberNames).trans hMfA0)
    have hWsAE : Expr.WScoped (spec.nP + rb.D₀.k + i + tl) aE :=
      hLeafArgsWs aE (List.mem_of_getElem? haEGet)
    have hNbA : NoBVar (fun b => (spec.nP + rb.D₀.k + i + tl) - (spec.nP + rb.D₀.k) ≤ b ∧
        b < (spec.nP + rb.D₀.k + i + tl) - spec.nP) aA :=
      denoteMeta_noBVar_of_noFvarIn (fun n ψ => m.acval_erase n ψ ▸ m.cval_closed n ψ)
        (by omega) hdenAE hWsAE hNoHoleA
    have hSwapAX : interp V (consList ys (consList (fs.take i) (rb.D₀.frame φ σB X))) aA =
        interp V (consList ys (consList (fs.take i) (rb.D₀.frame φ σB S))) aA := by
      refine interp_congr_noBVar aA hNbA fun b hb => ?_
      by_cases hb1 : b < tl
      · exact consList_get_lt ys _ _ b (by omega)
      · rw [consList_get_ge ys _ b (by omega), consList_get_ge ys _ b (by omega), hysLen]
        by_cases hb2 : b - tl < i
        · exact consList_get_lt (fs.take i) _ _ (b - tl) (by omega)
        · rw [consList_get_ge (fs.take i) _ (b - tl) (by omega),
              consList_get_ge (fs.take i) _ (b - tl) (by omega), hfsTakeLen]
          unfold LfpDatum.frame
          rw [consList_get_ge _ σB (b - tl - i) (by simp; omega),
              consList_get_ge _ σB (b - tl - i) (by simp; omega)]
          simp only [List.length_map, List.length_range]
    rw [hSwapAX]
    have hEqTake : uReplaceFVars (fun idx =>
        if idx < spec.nP + rb.D₀.k + i then fBase idx
        else (rfs.xs0.take tl)[idx - (spec.nP + rb.D₀.k + i)]?) aE = uReplaceFVars fFull aE := by
      rw [List.take_of_length_le (by rw [rfs.hXsLen]; exact Nat.le_refl _)]
    exact hHoleFreeInterp tl aE a0 aA a0A (Nat.le_refl _) hWsAE hNoHoleA hdenAE hdenA0
      (hEqTake.symm ▸ hEqArg) ys hysLen
  -- Step C: evaluate `leafAA` at any `X` and `ys` fitting `rfs.xBs0`!
  have hFsTakeFit : SpineFit σB ((ctd.fBs.take i).map (·.2.2)) (fs.take i) := by
    have := spineFit_take (i := i) hFsFit (by rw [List.length_map, ctd.hfBsLen]; exact Nat.le_of_lt hi)
    rwa [← List.map_take] at this
  have hLeafValAt : ∀ (X : Nat → V) (ys : List V),
      SpineFit (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2)) ys →
      let isY := rfs.idxAs0.map (interp V (consList ys (consList (fs.take i) σB)))
      SpineFit σB (rb.D₀.ids t φ) isY ∧
      interp V (consList ys (consList (fs.take i) (rb.D₀.frame φ σB X)))
          (AnnotTerm.mkAppN (.bvar (spec.nP + rb.D₀.k + i + tl - 1 - (spec.nP + t))) leafArgAs) =
        app (X t) (tupW (rb.D₀.u t φ) isY) := by
    intro X ys hysFit
    have hysLen : ys.length = tl := by rw [hysFit.length_eq, List.length_map, rfs.hxBsLen]
    -- `isY` fits `rb.D₀.ids t φ` (from `rfs.hFieldSem` + `rb.synOk`!)
    have hIsYFit : SpineFit σB (rb.D₀.ids t φ)
        (rfs.idxAs0.map (interp V (consList ys (consList (fs.take i) σB)))) := by
      let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
      obtain ⟨hTargWd, _⟩ := rfs.hFieldSem ρ pVals hpFit (fs.take i) hFsTakeFit
      have hLeafWd : WellDenotedV V (consList ys (consList (fs.take i) σB))
          (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
            (cdT.dsAs.map (·.liftN (i + tl) 0) ++ rfs.idxAs0)) :=
        (wellDenotedV_mkPisAV_elim hTargWd).2.1 ys hysFit
      have hdsTLen : cdT.dsAs.length = cdT.ci.nPc := by
        rw [← denoteMetaSpine_length_eq cdT.hDsSp, cdT.hDsLen]
      have hpsC : cdT.dsAs.map (interp V σB) = pVals := hdsTEq ρ pVals hpLen
      have hLeafArgsVal : (cdT.dsAs.map (·.liftN (i + tl) 0) ++ rfs.idxAs0).map
          (interp V (consList ys (consList (fs.take i) σB))) =
          pVals ++ rfs.idxAs0.map (interp V (consList ys (consList (fs.take i) σB))) := by
        rw [List.map_append, List.map_map, ← hpsC]
        congr 1; apply List.map_congr_left; intro d _
        have hcons : consList ys (consList (fs.take i) σB) = consList (fs.take i ++ ys) σB := by
          rw [consList_append]
        have hlenF : (fs.take i ++ ys).length = i + tl := by simp [hfsTakeLen, hysLen]
        simp only [Function.comp_apply, hcons, ← hlenF, interp_liftN, shiftE_consList]
      obtain ⟨mem, _, ci0, hmem0, _, hci0, _, hind0, _, _, hnPc0, hnIdx0, _, _⟩ := h.member_classes t htk
      rw [cdT.hci] at hci0; cases hci0
      obtain ⟨mem', _, abSyn, hmem', _, _, _, habSynLen, habSynPos, _, _, hmemAc, _, hsynDrop⟩ := rb.synOk t htk
      rw [hmem0] at hmem'; cases hmem'
      have hIndEq : interp V (consList ys (consList (fs.take i) σB)) (m.acval cdT.ci.ind ψT) =
          interp V ρ (m.acval cdT.ci.ind ψT) :=
        interp_congr_bvarsBelow (pre := []) (m.acval_erase _ _ ▸ m.cval_closed _ _)
      have hmemT : interp V (consList ys (consList (fs.take i) σB)) (m.acval cdT.ci.ind ψT) ∈ˢ
          interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) := by
        have hψ0' : ψT = φ := hψTEq
        rw [hIndEq, hind0, hψ0']; exact hmemAc ρ
      have hspAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := ρ) (ab := abSyn)
        (ret := .sort (spec.resSort.eval φ))
        (by rw [List.length_append, List.length_map, hdsTLen, rfs.hidxAsLen, habSynLen, hnPc0, hnIdx0])
        habSynPos hLeafWd.1 hmemT
      rw [hLeafArgsVal, ← List.take_append_drop spec.nP abSyn, List.map_append] at hspAll
      have hspSplit := (spineFit_append_iff
        (by rw [List.length_map, List.length_take, habSynLen, hpLen]; omega)).mp hspAll
      exact ((hsynDrop ρ pVals ((rb.hParamFit ρ pVals).mp hpFit)).1 _).mp hspSplit.2
    refine ⟨hIsYFit, ?_⟩
    rw [interp_mkAppN, ← List.foldl_map, hLeafArgsEval X ys hysLen, interp_bvar]
    rw [consList_get_ge ys _ _ (by omega), hysLen,
        consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen]
    have hpos : spec.nP + rb.D₀.k + i + tl - 1 - (spec.nP + t) - tl - i = rb.D₀.k - 1 - t := by omega
    rw [hpos]
    unfold LfpDatum.frame
    rw [consList_range_map_get _ σB rb.D₀.k t htD₀]
    exact rb.D₀.holeVal_app hIsYFit
  -- Step D: apply `mem_mkPisAV_appList_of_sub` comparing `S` with `rb.D₀.carrier φ σB`!
  rw [hDomEAEq] at hFiMemS hDomAvC
  have hXsFitA : SpineFit (consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB)))
      (xBsA.map (·.2.2)) xs := by
    refine (spineFit_congr_all (by simp [hxBsALen, rfs.hxBsLen]) (fun q pre hq hpre => ?_) xs).mpr hXsFit
    have hqLt : q < tl := by simp [hxBsALen] at hq; exact hq
    have hpA : xBsA[q]? = some (xBsA.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hp0 : rfs.xBs0[q]? = some (rfs.xBs0.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hxBsLen]; exact hqLt)]; rfl
    have hL : (xBsA.map (·.2.2)).getD q default = (xBsA.getD q default).2.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpA]; rfl
    have hR : (rfs.xBs0.map (·.2.2)).getD q default = (rfs.xBs0.getD q default).2.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hp0]; rfl
    rw [hL, hR]
    exact hDomEqAt (rb.D₀.carrier φ σB) q pre hqLt hpre _ _ hpA hp0
  have hMemLeaf := mem_mkPisAV_appList_of_sub (xBsA := xBsA) (xBs0 := xBsA)
    (leafA := AnnotTerm.mkAppN (.bvar (spec.nP + rb.D₀.k + i + tl - 1 - (spec.nP + t))) leafArgAs)
    (leaf0 := AnnotTerm.mkAppN (.bvar (spec.nP + rb.D₀.k + i + tl - 1 - (spec.nP + t))) leafArgAs)
    rfl
    (fun q pA p0 hpA hp0 => by
      have hEq := Option.some.inj (hpA.symm.trans hp0); subst hEq
      have hqLt : q < tl := by rw [← hxBsALen]; exact (List.getElem?_eq_some_iff.mp hpA).1
      have hp0' : rfs.xBs0[q]? = some (rfs.xBs0.getD q default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hxBsLen]; exact hqLt)]; rfl
      refine ⟨rfl, fun pre hpre => ?_⟩
      rw [hDomEqAt S q pre hqLt hpre pA _ hpA hp0',
          hDomEqAt (rb.D₀.carrier φ σB) q pre hqLt hpre pA _ hpA hp0'])
    (fun ys hysA => by
      have hys0 : SpineFit (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2)) ys := by
        refine (spineFit_congr_all (by simp [hxBsALen, rfs.hxBsLen]) (fun q pre hq hpre => ?_) ys).mp hysA
        have hqLt : q < tl := by simp [hxBsALen] at hq; exact hq
        have hpA : xBsA[q]? = some (xBsA.getD q default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hp0 : rfs.xBs0[q]? = some (rfs.xBs0.getD q default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hxBsLen]; exact hqLt)]; rfl
        have hL : (xBsA.map (·.2.2)).getD q default = (xBsA.getD q default).2.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpA]; rfl
        have hR : (rfs.xBs0.map (·.2.2)).getD q default = (rfs.xBs0.getD q default).2.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hp0]; rfl
        rw [hL, hR]
        exact hDomEqAt (rb.D₀.carrier φ σB) q pre hqLt hpre _ _ hpA hp0
      have h1 := hLeafValAt S ys hys0
      have h2 := hLeafValAt (rb.D₀.carrier φ σB) ys hys0
      rw [h1.2, h2.2]
      exact hSle t htN _ (tupW_mem h1.1))
    hDomAvC hFiMemS hXsFitA
  have hFinal := (hLeafValAt S xs hXsFit).2
  rwa [hFinal] at hMemLeaf

/-- Flat-block Arm 1 (`ExprEqPW dfvs[i].fvarTypeD ws[i]`) recursive-field extraction into `S`. -/
private theorem flat_arm1_field_mem_sep {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (hck : c < spec.members.length)
    (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    (hjD : j < rb.D₀.nctors c)
    {i t tl : Nat} (hi : i < ctd.x.nF) (htk : t < spec.members.length)
    (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl))
    (cdT : ClassDatum u h φ rb t) (rfs : RecFieldSem u h φ rb cd ctd i t tl cdT)
    (hFlatEq : ExprEqPW (ctd.dfvs.getD i default).fvarTypeD (ctd.ws.getD i default))
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    {S : Nat → V} (hSmem : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) S)
    (hSle : TupleLe rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) S (rb.D₀.carrier φ (consList pVals ρ)))
    {fs : List V}
    (hFsFit : SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs)
    (hFsS : SpineFit (rb.D₀.frame φ (consList pVals ρ) S) (rb.D₀.fields φ c j) fs)
    {xs : List V}
    (hXsFit : SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) :
    let σB := consList pVals ρ
    let isT := rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))
    appList (fs.getD i pt) xs ∈ˢ app (S t) (tupW (rb.D₀.u t φ) isT) := by
  let m := u.mp.base2
  let σB := consList pVals ρ
  have hcD₀ : c < rb.D₀.k := rb.hK.symm ▸ hck
  have hD₀len : rb.D₀.names.length = rb.D₀.k := u.lfpCover.len rb.D₀ rb.hD₀in
  obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot hck
  have hSatP₀ : Sat V (rb.D₀.params φ).reverse σB :=
    sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
  obtain ⟨cvR, nPcR, nFR, hFindR, hnfR, hLpsAll, _, A_cj, hA_cj, hOcc, hAψ⟩ :=
    rb.hCtorReads₀.2 c hcD₀ j hjD
  have hCtorName0 : ctd.x.cv.name = rb.D₀.ctorName c j := by
    have := ctd.hCtorName; rw [hDeq, hmcEq] at this; exact this
  rw [← hCtorName0, ctd.hCtorFind] at hFindR
  obtain ⟨rfl, hnPcEq, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hFindR)
  have hnPcSpec : nPcR = spec.nP := by
    obtain ⟨_, _, ci0, _, _, hci0, _, _, _, _, hnPc0, _, _, _⟩ := h.member_classes c hck
    rw [cd.hci] at hci0; cases hci0; exact hnPcEq.symm.trans hnPc0
  subst hnPcSpec
  obtain ⟨cvmC, capsmC, hFindM, hlpsEq⟩ := hLpsAll c hcD₀
  have hFindM0 : env.find? (rb.D₀.member c) = some (.indInfo cd.cvC cd.capsC) := by
    have := cd.hInd; rw [hDeq, hmcEq] at this; rw [this]; exact cd.hFind
  rw [hFindM0] at hFindM
  obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hFindM)
  have hlpsSpec : ctd.x.cv.levelParams = spec.lps := by
    obtain ⟨mem, hmem, _, _, _, _, hFindMem, _⟩ := h.members_stored c hck
    obtain ⟨mem', _, ci0, hmem', _, hci0, _, hind0, _, _, _, _, _, _⟩ := h.member_classes c hck
    rw [hmem] at hmem'; cases hmem'; rw [cd.hci] at hci0; cases hci0
    have hF1 := cd.hFind; rw [hind0, hFindMem] at hF1
    obtain ⟨hcvEq, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hF1)
    exact hlpsEq.symm.trans (hcvEq.symm ▸ h.member_lps mem (List.mem_of_getElem? hmem))
  have hlpsNd : ctd.x.cv.levelParams.Nodup := by
    obtain ⟨cvm, _, hf, hnd⟩ := rb.hOwn₀.lvlNodup c hcD₀
    rw [hFindM0] at hf
    obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    rwa [← hlpsEq]
  obtain ⟨_, _, ab_A, Tys, hADen, habALen, hTysLen, hTysMem, hFeqOn⟩ := hAψ φ
  have hSatDFrame : ∀ X, InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ σB) X →
      Sat V (rb.D₀.params φ ++ Tys).reverse (rb.D₀.frame φ σB X) := by
    intro X hX
    have go : ∀ m', m' ≤ rb.D₀.k →
        Sat V ((Tys.take m').reverse ++ (rb.D₀.params φ).reverse)
          (consList ((List.range m').map (rb.D₀.holeVal φ σB X)) σB) := by
      intro m'; induction m' with
      | zero => intro _; simpa [consList] using hSatP₀
      | succ m' ih =>
        intro hle
        have hprev := ih (by omega)
        have htake : Tys.take (m' + 1) = Tys.take m' ++ [Tys.getD m' default] := by
          rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
          simp [List.getD_eq_getElem?_getD, show m' < Tys.length by omega]
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
        simp only [consList]
        obtain ⟨_, _, _, _, hmem⟩ := hTysMem m' (by omega)
        exact Sat_cons V hprev (hmem σB X hSatP₀ hX)
    have hfull := go rb.D₀.k (Nat.le_refl _)
    rw [List.take_of_length_le (by omega : Tys.length ≤ rb.D₀.k)] at hfull
    simpa [List.reverse_append, LfpDatum.frame] using hfull
  have hTyD : uInstPisWith w.g.params
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams (ctd.x.cv.levelParams.map .param)) =
      some ctd.x.tyD := by
    rw [Ix.Kernel.Expr.instantiateLevelParams_self]
    obtain ⟨_, _, ci0, _, _, hci0, hmem0, _, _, hds0, _, _, _, _⟩ := h.member_classes c hck
    rw [cd.hci] at hci0; cases hci0
    simpa [Ix.Kernel.targetCtorAt, hmem0, hds0] using ctd.hRecChecked.2.1
  have hParLb : ∀ d ∈ w.g.params, d.looseBVarsBounded 0 = true := by
    intro d hd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    have hfv : w.g.params[idx]? = some w.g.params[idx] := List.getElem?_eq_getElem hidx
    have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen, ← h.g_params_len]; exact hidx)) :=
      List.getElem?_eq_getElem (by rw [rb.hParamAsLen, ← h.g_params_len]; exact hidx)
    obtain ⟨⟨dom, hEq⟩, _⟩ := rb.hParamsFvs idx _ _ hfv hpa
    rw [hEq]; rfl
  have hTyDEq0 := tyD_eq_uReplaceFVars_canon hlpsNd (by simp) hnfR hParLb
    (by rwa [h.g_params_len]) hTyD
  rw [Ix.Kernel.Expr.instantiateLevelParams_self] at hTyDEq0
  let holesT : List (Expr md) := (List.range rb.D₀.names.length).map fun m' =>
    Expr.mkAppN (.const (rb.D₀.names.getD m' default) (ctd.x.cv.levelParams.map .param)) w.g.params
  let f0 : Nat → Option (Expr md) := uNestKeyMap w.g.params holesT
  have hAWs : Expr.WScoped (spec.nP + rb.D₀.k) A_cj := by
    simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
    obtain ⟨e0, he0, rfl⟩ := hA_cj
    have he0Ws : Expr.WScoped (spec.nP + rb.D₀.k) e0 := by
      have hwf0 : Expr.WScoped (spec.nP + rb.D₀.k) ctd.x.cv.type := Expr.WScoped.of_not_hasFvar hnfR
      have hphWs : ∀ a ∈ uNestPhs (md := md) spec.nP, Expr.WScoped (spec.nP + rb.D₀.k) a := by
        intro a ha; simp only [uNestPhs, List.mem_map] at ha
        obtain ⟨idx, hidx, rfl⟩ := ha; have := List.mem_range.mp hidx; simp [Expr.WScoped]; omega
      exact uInstPisWith_wscoped hphWs hwf0 he0
    refine uReplaceApps_wscoped (fun c' vs' r hsub => ?_) he0Ws
    simp only [uNestCanonSub] at hsub
    split at hsub
    · simp only [Option.map_eq_some_iff] at hsub
      obtain ⟨m', hm', rfl⟩ := hsub
      have hlt := (findIdx?_eq_some_getElem hm').1; simp [Expr.WScoped]; omega
    · exact nomatch hsub
  have hf0Prop : ∀ idx r, f0 idx = some r →
      r.looseBVarsBounded 0 = true ∧ ∀ dom body bm, r ≠ .forallE dom body bm := by
    intro idx r hfi
    simp only [f0, uNestKeyMap] at hfi
    by_cases hlt : idx < w.g.params.length
    · simp only [hlt, ↓reduceIte] at hfi
      have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen, ← h.g_params_len]; exact hlt)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen, ← h.g_params_len]; exact hlt)
      obtain ⟨⟨dom, hEq⟩, _⟩ := rb.hParamsFvs idx r _ hfi hpa
      rw [hEq]; exact ⟨rfl, fun _ _ _ h => nomatch h⟩
    · simp only [hlt, ↓reduceIte, holesT, List.getElem?_map] at hfi
      cases hr : (List.range rb.D₀.names.length)[idx - w.g.params.length]? with
      | none => simp [hr] at hfi
      | some mm =>
        simp only [hr, Option.map_some, Option.some.injEq] at hfi; subst hfi
        have hmkLb : ∀ (g : Expr md) (as : List (Expr md)),
            g.looseBVarsBounded 0 = true → (∀ a ∈ as, a.looseBVarsBounded 0 = true) →
            (Expr.mkAppN g as).looseBVarsBounded 0 = true := by
          intro g as hg has; induction as generalizing g with
          | nil => exact hg
          | cons a as ih =>
            exact ih (.app g a) (by simp [Expr.looseBVarsBounded, hg, has a (.head _)])
              (fun x hx => has x (.tail _ hx))
        have hNotPi : ∀ (g : Expr md) (as : List (Expr md)),
            (∀ d b bm, g ≠ .forallE d b bm) → ∀ d b bm, Expr.mkAppN g as ≠ .forallE d b bm := by
          intro g as hg; induction as generalizing g with
          | nil => exact hg
          | cons a as ih => exact ih (.app g a) (fun _ _ _ h => nomatch h)
        exact ⟨hmkLb _ _ rfl hParLb, hNotPi _ _ (fun _ _ _ h => nomatch h)⟩
  obtain ⟨dfvsA, dresA, hopA, hdfvsALen, _, hDomsEqA⟩ :=
    openPisAtFvars_uReplaceFVars_exprEqPW ctd.x.nF hf0Prop hAWs
      (hTyDEq0.symm ▸ ExprEqPW.refl _) ctd.hopD
  let domA : Expr md := (dfvsA.getD i default).fvarTypeD
  have hfvAGet : dfvsA[i]? = some (dfvsA.getD i default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have habIGet : ab_A[i]? = some (ab_A.getD i default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hDomAWs : Expr.WScoped (spec.nP + rb.D₀.k + i) domA :=
    (openPisAtFvars_WScoped hopA hAWs).1 i _ hfvAGet
  have hDomADen : denoteMeta m.acval env φ (spec.nP + rb.D₀.k + i) domA = some (ab_A.getD i default).2.2 := by
    obtain ⟨ab', _, hab'Len, hMkEq, _, hDomDen'⟩ := openPisAtFvars_denoteMeta hopA hADen
    obtain ⟨rfl, _⟩ := mkPisAV_inj_of_length_eq (habALen.trans hab'Len.symm) hMkEq
    exact (hDomDen' i _ _ hfvAGet habIGet).2
  have hDomAMf : exprMemberFree spec.memberNames domA = true := by
    have hA_mf : exprMemberFree spec.memberNames A_cj = true := by
      rw [← rb.hNames]
      have h0 := uNestOcc_zero_eq_not_memberFree rb.D₀.names A_cj
      rw [hOcc] at h0
      cases hm : exprMemberFree rb.D₀.names A_cj with
      | true => rfl
      | false => rw [hm] at h0; exact nomatch h0
    have hgo : ∀ (n d : Nat) {e : Expr md} {fvs : List (Expr md)} {res : Expr md},
        exprMemberFree spec.memberNames e = true →
        openPisAtFvars n e d = some (fvs, res) →
        ∀ fv ∈ fvs, exprMemberFree spec.memberNames fv.fvarTypeD = true := by
      intro n; induction n with
      | zero =>
        intro d e fvs res _ hop; simp [openPisAtFvars] at hop
        obtain ⟨rfl, _⟩ := hop; intro _ h; exact nomatch h
      | succ n ih =>
        intro d e fvs res hmf hop
        cases e with
        | forallE dom body _ =>
          simp only [openPisAtFvars] at hop
          cases hrest : openPisAtFvars n (body.instantiate1 (.fvar d dom) 0) (d + 1) with
          | none => simp [hrest] at hop
          | some p =>
            rcases p with ⟨rest, res'⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hop
            obtain ⟨rfl, _⟩ := hop
            simp only [exprMemberFree, Bool.and_eq_true] at hmf
            intro fv hfv
            rcases List.mem_cons.mp hfv with rfl | hfv'
            · exact hmf.1
            · exact ih (d + 1) (exprMemberFree_instantiate1 body (.fvar d dom) 0 hmf.2 rfl) hrest fv hfv'
        | _ => simp [openPisAtFvars] at hop
    exact hgo ctd.x.nF (spec.nP + rb.D₀.k) hA_mf hopA _ (List.mem_of_getElem? hfvAGet)
  have hDomBack : ExprEqPW
      (uReplaceFVars (recNfBackMap spec.nP (spec.nP + rb.D₀.k) (rootMemberTargets spec w.g) (ctd.dfvs.take i)) domA)
      (ctd.ws.getD i default) := by
    have hAgree : ExprEqPW
        (uReplaceFVars (recNfBackMap spec.nP (spec.nP + rb.D₀.k) (rootMemberTargets spec w.g) (ctd.dfvs.take i)) domA)
        (uReplaceFVars (fun idx => if idx < spec.nP + rb.D₀.k then f0 idx else (ctd.dfvs.take i)[idx - (spec.nP + rb.D₀.k)]?) domA) := by
      refine uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hDomAWs) fun idx hidx => ?_
      by_cases h1 : idx < spec.nP
      · have hfvP : w.g.params[idx]? = some (w.g.params[idx]'(by rw [h.g_params_len]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [h.g_params_len]; exact h1)
        have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
        obtain ⟨⟨dom, hEq⟩, _⟩ := rb.hParamsFvs idx _ _ hfvP hpa
        simp only [recNfBackMap, f0, uNestKeyMap, h1, show idx < spec.nP + rb.D₀.k by omega,
          show idx < w.g.params.length by rw [h.g_params_len]; exact h1, ↓reduceIte, hfvP, hEq]
        rfl
      · by_cases h2 : idx < spec.nP + rb.D₀.k
        · have hmm : idx - spec.nP < rb.D₀.k := by omega
          have hmK : idx - spec.nP < spec.members.length := rb.hK ▸ hmm
          simp only [recNfBackMap, f0, uNestKeyMap, h1, h2, ↓reduceIte, h.g_params_len]
          have hL : (rootMemberTargets spec w.g)[idx - spec.nP]? =
              some (Expr.mkAppN (.const (spec.memberNames.getD (idx - spec.nP) default)
                (spec.lps.map .param)) w.g.params) := by
            simp [rootMemberTargets, UniformBlockSpec.memberNames, hmK, List.getD_eq_getElem?_getD]
          have hR : holesT[idx - spec.nP]? =
              some (Expr.mkAppN (.const (rb.D₀.names.getD (idx - spec.nP) default)
                (ctd.x.cv.levelParams.map .param)) w.g.params) := by
            simp [holesT, hD₀len, hmm, List.getD_eq_getElem?_getD]
          rw [hL, hR, rb.hNames, hlpsSpec]; exact ExprEqPW.refl _
        · simp only [recNfBackMap, h1, h2, ↓reduceIte]; exact ExprEqPW.refl _
    exact hAgree.trans ((hDomsEqA i hi).trans hFlatEq)
  -- `fs[i] ∈ˢ interp ... (ab_A[i]).2.2` at `S` via `hFeqOn`!
  have hFsAbS : SpineFit (rb.D₀.frame φ σB S) (ab_A.map (·.2.2)) fs :=
    (FieldsEqOn.spineFit_iff hFeqOn (hSatDFrame S hSmem) fs).mpr hFsS
  have hFiMemS : fs.getD i pt ∈ˢ interp V (consList (fs.take i) (rb.D₀.frame φ σB S)) (ab_A.getD i default).2.2 := by
    have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    have h1 := spineFit_getElem_mem hFsAbS i (by rw [List.length_map, habALen]; exact hi) (by omega)
    have hElemA : (ab_A.map (·.2.2))[i]'(by rw [List.length_map, habALen]; exact hi) = (ab_A.getD i default).2.2 := by
      rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hFsEq : fs.getD i pt = fs[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hFsEq, ← hElemA]; exact h1
  -- `AnnotValid` of `(ab_A.getD i default).2.2` at `rb.D₀.carrier φ σB` via `denoteMeta_uReplaceFVars_wd_interp` + `ctd.hSem`!
  have hDomAvC : AnnotValid V (consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB))) (ab_A.getD i default).2.2 := by
    have hHoles0Ex : ∃ holes0 : List (Expr md), holes0.length = spec.members.length ∧
        ∀ m', m' < spec.members.length → ∃ synM instM,
          w.memberSynTys[m']? = some synM ∧ uInstPisWith w.g.params synM = some instM ∧
          holes0[m']? = some (.fvar (spec.nP + m') instM) := by
      have hEach : ∀ m', m' < spec.members.length → ∃ synM instM,
          w.memberSynTys[m']? = some synM ∧ uInstPisWith w.g.params synM = some instM := by
        intro m' hm'
        obtain ⟨mem', synTy', _, _, _, hsyn', hstrip', _, _⟩ := h.member_syn_ok m' hm'
        obtain ⟨instM, hinstM⟩ := uInstPisWith_exists_of_stripPis w.g.params (h.g_params_len.symm ▸ hstrip')
        exact ⟨synTy', instM, hsyn', hinstM⟩
      refine ⟨(List.range spec.members.length).map fun m' =>
          if hm' : m' < spec.members.length then .fvar (spec.nP + m') (hEach m' hm').choose_spec.choose
          else default, by simp, fun m' hm' => ?_⟩
      obtain ⟨h1, h2⟩ := (hEach m' hm').choose_spec.choose_spec
      exact ⟨(hEach m' hm').choose, (hEach m' hm').choose_spec.choose, h1, h2, by simp [hm']⟩
    obtain ⟨holes0, hH0Len, hH0⟩ := hHoles0Ex
    let rpf := Classical.choice (rootPosFrame_exists u h φ rb hH0Len hH0)
    let fAv : Nat → Option (Expr md) := fun idx =>
      if idx < spec.nP then none
      else if idx < spec.nP + rb.D₀.k then (rootMemberTargets spec w.g)[idx - spec.nP]?
      else if idx < spec.nP + rb.D₀.k + i then some (.fvar (idx - rb.D₀.k) (.sort .zero))
      else none
    let raAv : Nat → AnnotTerm := fun idx =>
      if idx < spec.nP then .bvar (spec.nP + i - 1 - idx)
      else if idx < spec.nP + rb.D₀.k then
        (AnnotTerm.mkAppN (m.acval (rb.D₀.member (idx - spec.nP)) φ)
          ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))).liftN i 0
      else .bvar (spec.nP + i - 1 - (idx - rb.D₀.k))
    have hEqAv : ExprEqPW (uReplaceFVars fAv domA) (ctd.dfvs.getD i default).fvarTypeD := by
      refine (uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hDomAWs) fun idx hidx => ?_).trans (hDomsEqA i hi)
      by_cases h1 : idx < spec.nP
      · have hfvP : w.g.params[idx]? = some (w.g.params[idx]'(by rw [h.g_params_len]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [h.g_params_len]; exact h1)
        have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
        obtain ⟨⟨dom, hEq⟩, _⟩ := rb.hParamsFvs idx _ _ hfvP hpa
        simp only [fAv, f0, uNestKeyMap, h1, show idx < spec.nP + rb.D₀.k by omega,
          show idx < w.g.params.length by rw [h.g_params_len]; exact h1, ↓reduceIte, hfvP, hEq]; rfl
      · by_cases h2 : idx < spec.nP + rb.D₀.k
        · have hmm : idx - spec.nP < rb.D₀.k := by omega
          have hmK : idx - spec.nP < spec.members.length := rb.hK ▸ hmm
          simp only [fAv, f0, uNestKeyMap, h1, h2, ↓reduceIte, h.g_params_len]
          have hL : (rootMemberTargets spec w.g)[idx - spec.nP]? =
              some (Expr.mkAppN (.const (spec.memberNames.getD (idx - spec.nP) default)
                (spec.lps.map .param)) w.g.params) := by
            simp [rootMemberTargets, UniformBlockSpec.memberNames, hmK, List.getD_eq_getElem?_getD]
          have hR : holesT[idx - spec.nP]? =
              some (Expr.mkAppN (.const (rb.D₀.names.getD (idx - spec.nP) default)
                (ctd.x.cv.levelParams.map .param)) w.g.params) := by
            simp [holesT, hD₀len, hmm, List.getD_eq_getElem?_getD]
          rw [hL, hR, rb.hNames, hlpsSpec]; exact ExprEqPW.refl _
        · let rIdx := idx - (spec.nP + rb.D₀.k)
          have hrLt : rIdx < i := by omega
          have hfvD : ctd.dfvs[rIdx]? = some (ctd.dfvs.getD rIdx default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [openPisAtFvars_length ctd.hopD]; omega)]; rfl
          have hfbD : ctd.fBs[rIdx]? = some (ctd.fBs.getD rIdx default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; omega)]; rfl
          obtain ⟨⟨dom, hEq⟩, _⟩ := ctd.hfDoms rIdx _ _ hfvD hfbD
          dsimp only [rIdx] at hrLt hfvD hEq
          simp only [fAv, h1, h2, hidx, ↓reduceIte, List.getElem?_take_of_lt hrLt, hfvD, hEq, Option.getD_some]
          show idx - rb.D₀.k = spec.nP + (idx - (spec.nP + rb.D₀.k)); omega
    have hfAvOk : ∀ idx, idx < spec.nP + rb.D₀.k + i →
        (fAv idx = none ∧ idx < spec.nP + i ∧ raAv idx = .bvar (spec.nP + i - 1 - idx)) ∨
        (∃ r, fAv idx = some r ∧ Expr.WScoped (spec.nP + i) r ∧ r.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ (spec.nP + i) r = some (raAv idx)) := by
      intro idx hidx
      by_cases h1 : idx < spec.nP
      · left; exact ⟨by simp [fAv, h1], by omega, by simp [raAv, h1]⟩
      · right
        by_cases h2 : idx < spec.nP + rb.D₀.k
        · have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
          obtain ⟨hWsT, hLbT, hDenT, _⟩ := rpf.hBackTargets (idx - spec.nP) hmK
          have hget : (rootMemberTargets spec w.g)[idx - spec.nP]? =
              some ((rootMemberTargets spec w.g).getD (idx - spec.nP) default) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [rootMemberTargets, UniformBlockSpec.memberNames]; exact hmK)]; rfl
          refine ⟨(rootMemberTargets spec w.g).getD (idx - spec.nP) default,
            by simp only [fAv, h1, h2, ↓reduceIte]; exact hget, hWsT.mono (by omega), hLbT, ?_⟩
          have hwe := denoteMeta_weaken_add m (φ := φ) i hWsT
          rw [hDenT] at hwe; simpa [raAv, h1, h2] using hwe
        · refine ⟨.fvar (idx - rb.D₀.k) (.sort .zero), by simp [fAv, h1, h2, hidx],
            by simp [Expr.WScoped]; omega, rfl, ?_⟩
          rw [denoteMeta_fvar]; simp [raAv, h1, h2]
    have hfAvLb : ∀ idx r, fAv idx = some r → r.looseBVarsBounded 0 = true := by
      intro idx r hfi; simp only [fAv] at hfi
      split at hfi
      · exact nomatch hfi
      · split at hfi
        · have hmK : idx - spec.nP < spec.members.length := by
            have := (List.getElem?_eq_some_iff.mp hfi).1
            simp [rootMemberTargets, UniformBlockSpec.memberNames] at this; omega
          have hEqT : r = (rootMemberTargets spec w.g).getD (idx - spec.nP) default := by
            rw [List.getD_eq_getElem?_getD, hfi]; rfl
          rw [hEqT]; exact (rpf.hBackTargets (idx - spec.nP) hmK).2.1
        · split at hfi
          · cases hfi; rfl
          · exact nomatch hfi
    obtain ⟨eb, hebDen, hebSem⟩ := denoteMeta_uReplaceFVars_wd_interp u.mp (φ := φ) (lps := []) (us := [])
      domA (spec.nP + rb.D₀.k + i) (spec.nP + i) fAv raAv (ab_A.getD i default).2.2
      (fvarLeaves_lt_of_wscoped hDomAWs) hfAvOk hfAvLb hDomADen
    rw [Ix.Kernel.exprInstLevelParams_nil] at hebDen
    have hfvDI : ctd.dfvs[i]? = some (ctd.dfvs.getD i default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [openPisAtFvars_length ctd.hopD]; exact hi)]; rfl
    have hfbDI : ctd.fBs[i]? = some (ctd.fBs.getD i default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; exact hi)]; rfl
    have hDenFI := (ctd.hfDoms i _ _ hfvDI hfbDI).2.2.2.2
    have hebEq : eb = (ctd.fBs.getD i default).2.2 := Option.some.inj
      (hebDen.symm.trans ((denoteMeta_of_exprEqPW hEqAv).trans hDenFI))
    subst hebEq
    have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    have hfsTakeLen : (fs.take i).length = i := by rw [List.length_take, hfsLen]; omega
    have hFsTakeFit : SpineFit σB ((ctd.fBs.take i).map (·.2.2)) (fs.take i) := by
      have := spineFit_take (i := i) hFsFit (by rw [List.length_map, ctd.hfBsLen]; exact Nat.le_of_lt hi)
      rwa [← List.map_take] at this
    have hWdFI : WellDenotedV V (consList (fs.take i) σB) (ctd.fBs.getD i default).2.2 :=
      (wellDenotedV_mkPisAV_elim (ctd.hSem ρ pVals hpFit).1).1 i _ hfbDI (fs.take i) hFsTakeFit
    have hFrames : ∀ idx, idx < spec.nP + rb.D₀.k + i →
        WellDenotedV V (consList (fs.take i) σB) (raAv idx) ∧
        consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB))
          (spec.nP + rb.D₀.k + i - 1 - idx) =
          interp V (consList (fs.take i) σB) (raAv idx) := by
      intro idx hidx
      by_cases h1 : idx < spec.nP
      · simp only [raAv, h1, ↓reduceIte, interp_bvar]
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        rw [consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen,
            consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen]
        unfold LfpDatum.frame
        rw [consList_get_ge _ σB _ (by simp; omega)]
        simp only [List.length_map, List.length_range]; congr 1; omega
      · by_cases h2 : idx < spec.nP + rb.D₀.k
        · have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
          have hmD : idx - spec.nP < rb.D₀.k := rb.hK.symm ▸ hmK
          simp only [raAv, h1, h2, ↓reduceIte]
          have hBT := (rpf.hBackTargets (idx - spec.nP) hmK).2.2.2 ρ pVals hpFit
          have hBTWd : WellDenotedV V (consList (fs.take i) σB)
              (((m.acval (rb.D₀.member (idx - spec.nP)) φ).mkAppN
                ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))).liftN i 0) := by
            have h0 := (wellDenotedV_liftN_consList (fs.take i) σB
              ((m.acval (rb.D₀.member (idx - spec.nP)) φ).mkAppN
                ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p)))).mpr hBT.1
            rwa [hfsTakeLen] at h0
          have hBTInt : interp V (consList (fs.take i) σB)
              (((m.acval (rb.D₀.member (idx - spec.nP)) φ).mkAppN
                ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))).liftN i 0) =
              rb.D₀.holeVal φ σB (rb.D₀.carrier φ σB) (idx - spec.nP) := by
            have h0 := interp_liftN_consList (V := V)
              ((m.acval (rb.D₀.member (idx - spec.nP)) φ).mkAppN
                ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p)))
              (fs.take i) σB
            rw [hfsTakeLen, hBT.2] at h0; exact h0
          refine ⟨hBTWd, ?_⟩
          rw [hBTInt, consList_get_ge (fs.take i) _ _ (by omega), hfsTakeLen]
          have hpos : spec.nP + rb.D₀.k + i - 1 - idx - i = rb.D₀.k - 1 - (idx - spec.nP) := by omega
          rw [hpos]; unfold LfpDatum.frame
          exact consList_range_map_get _ σB rb.D₀.k (idx - spec.nP) hmD
        · simp only [raAv, h1, h2, ↓reduceIte, interp_bvar]
          refine ⟨⟨trivial, trivial⟩, ?_⟩
          have hposEq : spec.nP + rb.D₀.k + i - 1 - idx = spec.nP + i - 1 - (idx - rb.D₀.k) := by omega
          rw [hposEq]; exact consList_get_lt (fs.take i) _ _ _ (by omega)
    exact ((hebSem _ _ hFrames).1.mp hWdFI).2
  exact flat_hole_field_mem_sep u h φ rb hck cd ctd hi htk hkind cdT rfs
    hDomAWs hDomAMf hDomADen hDomBack hpFit hSle hFsFit hFiMemS hDomAvC hXsFit

/-- Flat-block Arm 2 (`RecRootCtorWalkJ`) recursive-field extraction into `S`. -/
private theorem flat_arm2_field_mem_sep {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (hck : c < spec.members.length)
    (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    (hjD : j < rb.D₀.nctors c)
    {i t tl : Nat} (hi : i < ctd.x.nF) (htk : t < spec.members.length)
    (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl))
    (cdT : ClassDatum u h φ rb t) (rfs : RecFieldSem u h φ rb cd ctd i t tl cdT)
    (hWalk : RecRootCtorWalkJ (rulesJW (md := md)) env spec w.g w.memberSynTys c ctd.x ctd.dfvs ctd.ws)
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    {S : Nat → V} (hSmem : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) S)
    (hSle : TupleLe rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) S (rb.D₀.carrier φ (consList pVals ρ)))
    {fs : List V}
    (hFsFit : SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs)
    (hFsS : SpineFit (rb.D₀.frame φ (consList pVals ρ) S) (rb.D₀.fields φ c j) fs)
    {xs : List V}
    (hXsFit : SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) :
    let σB := consList pVals ρ
    let isT := rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))
    appList (fs.getD i pt) xs ∈ˢ app (S t) (tupW (rb.D₀.u t φ) isT) := by
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  let σB := consList pVals ρ
  have hcD₀ : c < rb.D₀.k := rb.hK.symm ▸ hck
  have hPosHi : spec.posCtx.hi = spec.nP + rb.D₀.k := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, rb.hK]
  have hSatP₀ : Sat V (rb.D₀.params φ).reverse σB :=
    sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
  obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot hck
  obtain ⟨holes0, openedCur, tyC, sC, ords, domNfs, resArgs, fieldCalls,
    hH0Len, hH0, hCrest, hOcLb, hOcWs, _, _, hInf, hSort, hPT, hDomMfAll, _, _, _, hWsBack⟩ := hWalk
  let rpf := Classical.choice (rootPosFrame_exists u h φ rb hH0Len hH0)
  -- Frame & context for `openedCur` from `hCrest` + `rpf`
  obtain ⟨cvR, nPcR, nFR, hFindR, hnfR, hLpsAll, _, A_cj, hA_cj, hOcc, hAψ⟩ :=
    rb.hCtorReads₀.2 c hcD₀ j hjD
  have hCtorName0 : ctd.x.cv.name = rb.D₀.ctorName c j := by
    have := ctd.hCtorName; rw [hDeq, hmcEq] at this; exact this
  rw [← hCtorName0, ctd.hCtorFind] at hFindR
  obtain ⟨rfl, hnPcEq, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hFindR)
  have hnPcSpec : nPcR = spec.nP := by
    obtain ⟨_, _, ci0, _, _, hci0, _, _, _, _, hnPc0, _, _, _⟩ := h.member_classes c hck
    rw [cd.hci] at hci0; cases hci0; exact hnPcEq.symm.trans hnPc0
  subst hnPcSpec
  obtain ⟨cvmC, capsmC, hFindM, hlpsEq⟩ := hLpsAll c hcD₀
  have hFindM0 : env.find? (rb.D₀.member c) = some (.indInfo cd.cvC cd.capsC) := by
    have := cd.hInd; rw [hDeq, hmcEq] at this; rw [this]; exact cd.hFind
  rw [hFindM0] at hFindM
  obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hFindM)
  have hlpsSpec : ctd.x.cv.levelParams = spec.lps := by
    obtain ⟨mem, hmem, _, _, _, _, hFindMem, _⟩ := h.members_stored c hck
    obtain ⟨mem', _, ci0, hmem', _, hci0, _, hind0, _, _, _, _, _, _⟩ := h.member_classes c hck
    rw [hmem] at hmem'; cases hmem'; rw [cd.hci] at hci0; cases hci0
    have hF1 := cd.hFind; rw [hind0, hFindMem] at hF1
    obtain ⟨hcvEq, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hF1)
    exact hlpsEq.symm.trans (hcvEq.symm ▸ h.member_lps mem (List.mem_of_getElem? hmem))
  have hlpsNd : spec.lps.Nodup := by
    obtain ⟨cvm, _, hf, hnd⟩ := rb.hOwn₀.lvlNodup c hcD₀
    rw [hFindM0] at hf
    obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    rwa [hlpsEq, hlpsSpec] at hnd
  obtain ⟨_, _, ab_A, Tys, hADen, habALen, hTysLen, hTysMem, hFeqOn⟩ := hAψ φ
  have hD₀len : rb.D₀.names.length = rb.D₀.k := u.lfpCover.len rb.D₀ rb.hD₀in
  -- `openedCur = uReplaceFVars (uNestKeyMap w.g.params holes0) A_cj`!
  have hOcEq : openedCur = uReplaceFVars (uNestKeyMap w.g.params holes0) A_cj := by
    have hA_cj' : uNestCanonCrest rb.D₀.names (spec.lps.map .param) w.g.params.length ctd.x.cv.type = some A_cj := by
      rw [h.g_params_len, ← hlpsSpec]; exact hA_cj
    have hCrest' : uNestCrest spec.memberNames (spec.lps.map .param) w.g.params holes0
        (ctd.x.cv.type.instantiateLevelParams spec.lps (spec.lps.map .param)) = some openedCur := by
      rw [hlpsSpec] at hCrest; exact hCrest
    have h1 := uNestCrest_eq_replaceFVars_canon (lps := spec.lps) (us := spec.lps.map .param)
      hlpsNd (by simp) (by simp [UniformBlockSpec.memberNames, hH0Len]) hnfR
      (fun x => by rw [rb.hNames])
      (fun mm x hm hx g hg => by
        rw [rb.hNames] at hm hx
        have hndSpec : spec.memberNames.Nodup := rb.hNames ▸ u.lfpCover.nodup rb.D₀ rb.hD₀in
        have hfind := findIdx?_nodup_getElem hndSpec hx
        have hgEq : mm = g := Option.some.inj (hfind.symm.trans hg)
        rw [hgEq])
      hA_cj' hOcc hCrest'
    rwa [Ix.Kernel.Expr.instantiateLevelParams_self] at h1
  -- `FvarLeavesMatch (w.g.params ++ holes0) openedCur`
  have hOcFvm : FvarLeavesMatch (w.g.params ++ holes0) openedCur := by
    have hA_fv : ∀ idx ty, (idx, ty) ∈ A_cj.fvarLeaves → idx < spec.nP + rb.D₀.k := by
      simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
      obtain ⟨e0, he0, rfl⟩ := hA_cj
      have he0Fv : ∀ idx ty, (idx, ty) ∈ e0.fvarLeaves → idx < spec.nP + rb.D₀.k := by
        intro idx ty hm
        rcases uInstPisWith_fvarLeaves (uNestPhs spec.nP) he0 (idx, ty) hm with h1 | ⟨a, ha, h1⟩
        · rw [fvarLeaves_eq_nil_of_not_hasFvar hnfR] at h1; exact nomatch h1
        · exact Nat.lt_of_lt_of_le (uNestPhs_fvarLeaves_lt a ha idx ty h1) (Nat.le_add_right _ _)
      refine uReplaceApps_fvarLeaves_lt (fun c' vs' r hsub idx ty hm => ?_) he0Fv
      simp only [uNestCanonSub] at hsub
      split at hsub
      · simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m', hm', rfl⟩ := hsub
        simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, _⟩ := Prod.mk.inj hm
        have hlt := (findIdx?_eq_some_getElem hm').1; rw [hD₀len] at hlt; omega
      · exact nomatch hsub
    have hKeyTot : ∀ idx, idx < spec.nP + rb.D₀.k → (uNestKeyMap w.g.params holes0 idx).isSome = true := by
      intro idx hidx; simp only [uNestKeyMap]
      by_cases h1 : idx < w.g.params.length
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        have : idx - w.g.params.length < holes0.length := by rw [h.g_params_len] at h1 ⊢; rw [hH0Len, ← rb.hK]; omega
        simp [this]
    intro l hl
    rw [hOcEq] at hl
    obtain ⟨idx, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hA_fv hl
    simp only [uNestKeyMap] at hfi
    by_cases h1 : idx < w.g.params.length
    · simp only [h1, ↓reduceIte] at hfi
      have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen, ← h.g_params_len]; exact h1)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen, ← h.g_params_len]; exact h1)
      obtain ⟨⟨dom, hEq⟩, _, _, hfmP, _, _⟩ := rb.hParamsFvs idx r _ hfi hpa
      rw [hEq] at hlr hfmP
      simp only [Expr.fvarLeaves, List.mem_cons] at hlr
      rcases hlr with rfl | hlr'
      · refine ⟨r, ?_, by rw [hEq]; rfl⟩
        rw [List.getElem?_append_left h1]; exact hfi
      · obtain ⟨fv', hfv', hty'⟩ := hfmP l hlr'
        have hlt' : l.1 < w.g.params.length := (List.getElem?_eq_some_iff.mp hfv').1
        exact ⟨fv', by rw [List.getElem?_append_left hlt']; exact hfv', hty'⟩
    · simp only [h1, ↓reduceIte] at hfi
      have hmK : idx - w.g.params.length < spec.members.length := by
        have := (List.getElem?_eq_some_iff.mp hfi).1; omega
      obtain ⟨synM, instM, hsynM, hinstM, hholM⟩ := hH0 (idx - w.g.params.length) hmK
      rw [hholM, Option.some.injEq] at hfi; subst hfi
      simp only [Expr.fvarLeaves, List.mem_cons] at hlr
      rcases hlr with rfl | hlr'
      · refine ⟨.fvar (spec.nP + (idx - w.g.params.length)) instM, ?_, rfl⟩
        rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len, Nat.add_sub_cancel_left]
        simpa only [h.g_params_len] using hholM
      · obtain ⟨_, _, _, _, hsyn', hnfSyn, _, _, _, _, _, _, _, _⟩ := rb.synOk (idx - w.g.params.length) hmK
        rw [hsynM] at hsyn'; cases hsyn'
        rcases uInstPisWith_fvarLeaves w.g.params hinstM l hlr' with h0 | ⟨a, ha, hla⟩
        · rw [fvarLeaves_eq_nil_of_not_hasFvar hnfSyn] at h0; exact nomatch h0
        · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
          have hfvP : w.g.params[p]? = some w.g.params[p] := List.getElem?_eq_getElem hp
          have hpa : rb.paramAs[p]? = some (rb.paramAs[p]'(by rw [rb.hParamAsLen, ← h.g_params_len]; exact hp)) :=
            List.getElem?_eq_getElem (by rw [rb.hParamAsLen, ← h.g_params_len]; exact hp)
          obtain ⟨⟨dom, hEq⟩, _, _, hfmP, _, _⟩ := rb.hParamsFvs p _ _ hfvP hpa
          rw [hEq] at hla hfmP
          simp only [Expr.fvarLeaves, List.mem_cons] at hla
          rcases hla with rfl | hla'
          · refine ⟨w.g.params[p], by rw [List.getElem?_append_left hp]; exact hfvP, by rw [hEq]; rfl⟩
          · obtain ⟨fv', hfv', hty'⟩ := hfmP l hla'
            have hlt' : l.1 < w.g.params.length := (List.getElem?_eq_some_iff.mp hfv').1
            exact ⟨fv', by rw [List.getElem?_append_left hlt']; exact hfv', hty'⟩
  have hOcFr : Rules.Frame spec.posCtx.hi openedCur := ⟨hOcWs, hOcLb, rpf.hLb hOcFvm⟩
  have hOcCtx : CtxOk m φ spec.posCtx.hi rpf.Δ_root openedCur := rpf.hCtx hOcFvm
  obtain ⟨curA, hcurDen⟩ := hJ.accepted φ hInf hOcFr.1 hOcFr.2.1 hOcFr.2.2
  obtain ⟨tyCA, htyCDen⟩ := hJ.reads φ hInf hOcFr.1 hOcFr.2.1 hOcFr.2.2 hOcCtx hcurDen
  have hCurGr : Rules.Graded V rpf.Δ_root curA :=
    fun τ hτ => (hJ.infer φ hInf hOcFr.1 hOcFr.2.1 hOcFr.2.2 hOcCtx hcurDen htyCDen).1 τ hτ
  -- Run `posTeleD_redJ_graded` on `hPT.toPosTeleD`!
  obtain ⟨abD, hdB, domAs, nfAs, resAs, hcurEq, habMap, hdomLen, hnfLen, _, hFieldsEq, hStep, _⟩ :=
    posTeleD_redJ_graded hJ hPT.toPosTeleD (by simpa using hOcFr) (by simpa using hOcCtx)
      (by simpa using hcurDen) hCurGr
  -- Link `ab_A.map (·.2.2)` to `domAs` via `denoteMeta_uReplaceFVars_pis_agree` (using `hOcEq`)!
  have hDomAsEq : ∀ (X : Nat → V),
      SpineFit (rb.D₀.frame φ σB X) (ab_A.map (·.2.2)) fs ↔ SpineFit (rb.D₀.frame φ σB X) domAs fs := by
    intro X
    let raKey : Nat → AnnotTerm := fun idx => .bvar (spec.nP + rb.D₀.k - 1 - idx)
    have hA_fv : ∀ idx ty, (idx, ty) ∈ A_cj.fvarLeaves → idx < spec.nP + rb.D₀.k := by
      simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
      obtain ⟨e0, he0, rfl⟩ := hA_cj
      have he0Fv : ∀ idx ty, (idx, ty) ∈ e0.fvarLeaves → idx < spec.nP + rb.D₀.k := by
        intro idx ty hm
        rcases uInstPisWith_fvarLeaves (uNestPhs spec.nP) he0 (idx, ty) hm with h1 | ⟨a, ha, h1⟩
        · rw [fvarLeaves_eq_nil_of_not_hasFvar hnfR] at h1; exact nomatch h1
        · exact Nat.lt_of_lt_of_le (uNestPhs_fvarLeaves_lt a ha idx ty h1) (Nat.le_add_right _ _)
      refine uReplaceApps_fvarLeaves_lt (fun c' vs' r hsub idx ty hm => ?_) he0Fv
      simp only [uNestCanonSub] at hsub
      split at hsub
      · simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m', hm', rfl⟩ := hsub
        simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, _⟩ := Prod.mk.inj hm
        have hlt := (findIdx?_eq_some_getElem hm').1; rw [hD₀len] at hlt; omega
      · exact nomatch hsub
    have hKeySpec : ∀ idx, idx < spec.nP + rb.D₀.k → ∃ r,
        uNestKeyMap w.g.params holes0 idx = some r ∧
        Expr.WScoped (spec.nP + rb.D₀.k) r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ (spec.nP + rb.D₀.k) r = some (raKey idx) := by
      intro idx hidx
      by_cases h1 : idx < spec.nP
      · have hfvP : w.g.params[idx]? = some (w.g.params[idx]'(by rw [h.g_params_len]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [h.g_params_len]; exact h1)
        have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
        obtain ⟨⟨dom, hEq⟩, hWsP, _⟩ := rb.hParamsFvs idx _ _ hfvP hpa
        rw [hEq] at hWsP
        refine ⟨w.g.params[idx]'(by rw [h.g_params_len]; exact h1),
          by simp [uNestKeyMap, h.g_params_len, h1],
          by rw [hEq]; simp only [Expr.WScoped]; exact ⟨by omega, hWsP⟩,
          by rw [hEq]; rfl,
          by rw [hEq, denoteMeta_fvar]⟩
      · have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
        obtain ⟨_, instM, _, _, hholM⟩ := hH0 (idx - spec.nP) hmK
        have htaM : rpf.holeTyAs[idx - spec.nP]? = some (rpf.holeTyAs[idx - spec.nP]'(by rw [rpf.hHoleTyLen]; exact hmK)) :=
          List.getElem?_eq_getElem (by rw [rpf.hHoleTyLen]; exact hmK)
        obtain ⟨hWsH, _, _⟩ := rpf.hHoleDen (idx - spec.nP) _ _ hholM htaM
        refine ⟨.fvar (spec.nP + (idx - spec.nP)) instM,
          by simp [uNestKeyMap, h.g_params_len, h1, hholM],
          by simp only [Expr.WScoped]; exact ⟨by omega, hWsH⟩, rfl,
          by rw [denoteMeta_fvar]; simp [raKey, show spec.nP + (idx - spec.nP) = idx by omega]⟩
    have hKeyAll : ∀ idx r, uNestKeyMap w.g.params holes0 idx = some r →
        Expr.WScoped (spec.nP + rb.D₀.k) r ∧ r.looseBVarsBounded 0 = true := by
      intro idx r hfi
      have hidx : idx < spec.nP + rb.D₀.k := by
        simp only [uNestKeyMap] at hfi
        split at hfi
        · rename_i h1; rw [h.g_params_len] at h1; omega
        · have := (List.getElem?_eq_some_iff.mp hfi).1; rw [hH0Len, h.g_params_len, ← rb.hK] at this; omega
      obtain ⟨r', hr', h1, h2, _⟩ := hKeySpec idx hidx
      rw [hr', Option.some.injEq] at hfi; subst hfi; exact ⟨h1, h2⟩
    have hOpenOc : ∃ fvsB bres, openPisAtFvars ctd.x.nF openedCur (spec.nP + rb.D₀.k) = some (fvsB, bres) := by
      have hgo : ∀ (nF : Nat) {base j0 m0 : Nat} {cur : Expr md} {ords' : List Bool} {nfs' rArgs' : List (Expr md)},
          PosTeleD (rulesJW (md := md)) env spec.posCtx base nF j0 cur ords' nfs' m0 rArgs' →
          ∃ fvs res, openPisAtFvars nF cur (base + j0) = some (fvs, res) := by
        intro nF; induction nF with
        | zero => intro _ _ _ _ _ _ _ _; exact ⟨_, _, rfl⟩
        | succ nF ih =>
          intro base0 j1 m0 cur0 ords' nfs' rArgs' hpt
          match hpt with
          | .cons (dom := dom0) _ _ _ hrest =>
            obtain ⟨fvs, res, hop⟩ := ih hrest
            rw [show base0 + (j1 + 1) = (base0 + j1) + 1 by omega] at hop
            exact ⟨.fvar (base0 + j1) dom0 :: fvs, res, by simp [openPisAtFvars, hop]⟩
      simpa [hPosHi] using hgo ctd.x.nF hPT.toPosTeleD
    obtain ⟨fvsB, bres, hopOc⟩ := hOpenOc
    have habDLen : abD.length = ctd.x.nF := by have := congrArg List.length habMap; simpa [hdomLen] using this
    have hPisAgree := (denoteMeta_uReplaceFVars_pis_agree m (lps := []) (us := [])
      habALen habDLen hopOc hA_fv hKeySpec hKeyAll
      (by rw [Ix.Kernel.exprInstLevelParams_nil]; exact hOcEq.symm)
      hADen (by rw [← hPosHi, ← hcurEq]; exact hcurDen)).1
      (σ_A := rb.D₀.frame φ σB X) (σ_B := rb.D₀.frame φ σB X)
      (fun idx _ => by simp [raKey, interp_bvar])
    rw [habMap] at hPisAgree
    exact hPisAgree.1 fs
  -- `Sat V (rb.D₀.params φ ++ Tys).reverse (rb.D₀.frame φ σB S)`
  have hSatDFrame : Sat V (rb.D₀.params φ ++ Tys).reverse (rb.D₀.frame φ σB S) := by
    have go : ∀ m', m' ≤ rb.D₀.k →
        Sat V ((Tys.take m').reverse ++ (rb.D₀.params φ).reverse)
          (consList ((List.range m').map (rb.D₀.holeVal φ σB S)) σB) := by
      intro m'; induction m' with
      | zero => intro _; simpa [consList] using hSatP₀
      | succ m' ih =>
        intro hle
        have hprev := ih (by omega)
        have htake : Tys.take (m' + 1) = Tys.take m' ++ [Tys.getD m' default] := by
          rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
          simp [List.getD_eq_getElem?_getD, show m' < Tys.length by omega]
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
        simp only [consList]
        obtain ⟨_, _, _, _, hmem⟩ := hTysMem m' (by omega)
        exact Sat_cons V hprev (hmem σB S hSatP₀ hSmem)
    have hfull := go rb.D₀.k (Nat.le_refl _)
    rw [List.take_of_length_le (by omega : Tys.length ≤ rb.D₀.k)] at hfull
    simpa [List.reverse_append, LfpDatum.frame] using hfull
  have hFsNfS : SpineFit (rb.D₀.frame φ σB S) nfAs fs :=
    (FieldsEqOn.spineFit_iff hFieldsEq (rpf.hSatOf ρ pVals hpFit S hSmem) fs).mp
      ((hDomAsEq S).mp ((FieldsEqOn.spineFit_iff hFeqOn hSatDFrame fs).mpr hFsS))
  -- Extract `nf_i`, `nfa_i`, `Rules.Frame`, `Rules.Graded` from `hStep i hi`!
  obtain ⟨nfI, nfaI, hnfIGet, hnfaIGet, hnfIDen, hnfIFr, hnfIGr⟩ := hStep i hi
  simp only [Nat.add_zero] at hnfIDen hnfIFr
  have hnfIEq : domNfs.getD i default = nfI := by rw [List.getD_eq_getElem?_getD, hnfIGet]; rfl
  have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
  have hFiMemS : fs.getD i pt ∈ˢ interp V (consList (fs.take i) (rb.D₀.frame φ σB S)) nfaI := by
    have h1 := spineFit_getElem_mem hFsNfS i (by rw [hnfLen]; exact hi) (by omega)
    have hNfaEq : nfAs[i]'(by rw [hnfLen]; exact hi) = nfaI :=
      Option.some.inj ((List.getElem?_eq_getElem (by rw [hnfLen]; exact hi)).symm.trans hnfaIGet)
    have hFsEq : fs.getD i pt = fs[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hFsEq, ← hNfaEq]; exact h1
  have hFsC : SpineFit (rb.D₀.frame φ σB (rb.D₀.carrier φ σB)) (rb.D₀.fields φ c j) fs := by
    have h1 := (ctd.hSem ρ pVals hpFit).2.1 fs
    have hDeq' := hDeq; have hmcEq' := hmcEq
    obtain ⟨_, _, hψEq, hdsEq⟩ := cd.hRoot hck
    have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hpFit).trans rb.hParamAsLen
    rw [hDeq', hmcEq', hψEq, hdsEq ρ pVals hpLen] at h1
    exact h1.mp hFsFit
  have hFsDomC : SpineFit (rb.D₀.frame φ σB (rb.D₀.carrier φ σB)) domAs fs := by
    have hSatC : Sat V (rb.D₀.params φ ++ Tys).reverse (rb.D₀.frame φ σB (rb.D₀.carrier φ σB)) := by
      have go : ∀ m', m' ≤ rb.D₀.k →
          Sat V ((Tys.take m').reverse ++ (rb.D₀.params φ).reverse)
            (consList ((List.range m').map (rb.D₀.holeVal φ σB (rb.D₀.carrier φ σB))) σB) := by
        intro m'; induction m' with
        | zero => intro _; simpa [consList] using hSatP₀
        | succ m' ih =>
          intro hle
          have hprev := ih (by omega)
          have htake : Tys.take (m' + 1) = Tys.take m' ++ [Tys.getD m' default] := by
            rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
            simp [List.getD_eq_getElem?_getD, show m' < Tys.length by omega]
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
          simp only [consList]
          obtain ⟨_, _, _, _, hmem⟩ := hTysMem m' (by omega)
          exact Sat_cons V hprev (hmem σB _ hSatP₀ (lfpTuple_mem _ _ _ _))
      have hfull := go rb.D₀.k (Nat.le_refl _)
      rw [List.take_of_length_le (by omega : Tys.length ≤ rb.D₀.k)] at hfull
      simpa [List.reverse_append, LfpDatum.frame] using hfull
    exact (hDomAsEq (rb.D₀.carrier φ σB)).mp ((FieldsEqOn.spineFit_iff hFeqOn hSatC fs).mpr hFsC)
  have hSatTakeC : Sat V ((domAs.take i).reverse ++ rpf.Δ_root)
      (consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB))) :=
    sat_of_spineFit (rpf.hSatOf ρ pVals hpFit _ (lfpTuple_mem _ _ _ _))
      (spineFit_take (i := i) hFsDomC (by rw [hdomLen]; exact Nat.le_of_lt hi))
  have hDomAvC : AnnotValid V (consList (fs.take i) (rb.D₀.frame φ σB (rb.D₀.carrier φ σB))) nfaI :=
    (hnfIGr _ hSatTakeC).2
  have hBackEq : ExprEqPW
      (uReplaceFVars (recNfBackMap spec.nP (spec.nP + rb.D₀.k) (rootMemberTargets spec w.g) (ctd.dfvs.take i)) nfI)
      (ctd.ws.getD i default) := by
    have hws0 := hWsBack i hi
    rw [hPosHi, hnfIEq] at hws0
    refine (uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped (hPosHi ▸ hnfIFr.1)) fun idx hidx => ?_).trans hws0
    by_cases h1 : idx < spec.nP
    · simp [recNfBackMap, h1]; exact ExprEqPW.refl _
    · by_cases h2 : idx < spec.nP + rb.D₀.k
      · simp [recNfBackMap, h1, h2]; exact ExprEqPW.refl _
      · simp only [recNfBackMap, h1, h2, ↓reduceIte, List.getElem?_take_of_lt (by omega : idx - (spec.nP + rb.D₀.k) < i)]
        exact ExprEqPW.refl _
  exact flat_hole_field_mem_sep u h φ rb hck cd ctd hi htk hkind cdT rfs
    (hPosHi ▸ hnfIFr.1) (hDomMfAll nfI (List.mem_of_getElem? hnfIGet))
    (hPosHi ▸ hnfIDen) hBackEq hpFit hSle hFsFit hFiMemS hDomAvC hXsFit

/-- **Flat-block induction (`K = k`)**: induction over all classes `c < K` on a flat block
(`w.g.cls.length = spec.members.length`), handling BOTH Arm 1 (`ExprEqPW`) and Arm 2
(`RecRootCtorWalkJ`) per constructor. -/
theorem block_rec_induction_flat {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (hFlat : w.g.cls.length = spec.members.length)
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    (P : Nat → List V → V → Prop)
    (hStep : ∀ (c : Nat) (hc : c < w.g.cls.length)
        (j : Nat) (hj : j < (w.g.ctors.getD c []).length) (fs : List V),
      let cd := pr.cdOf c hc
      let ctd := pr.ctdOf c hc j hj
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs →
      (∀ (i t tl : Nat) (hi : i < ctd.x.nF) (ht : t < w.g.cls.length)
          (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl)),
        let rfs := pr.rfsOf c hc j hj i t tl hi ht hkind
        ∀ xs : List V, SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs →
          P t (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ)))))
            (appList (fs.getD i pt) xs)) →
      P c (ctd.resIdxAs.map (interp V (consList fs (consList pVals ρ))))
        (cd.D.inj ψ cd.mc j fs)) :
    ∀ (c : Nat) (hc : c < w.g.cls.length) (is : List V) (y : V),
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is →
      y ∈ˢ app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) →
      P c is y := by
  let K := w.g.cls.length
  let σB := consList pVals ρ
  have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hpFit).trans rb.hParamAsLen
  have hSatP₀ : Sat V (rb.D₀.params φ).reverse σB :=
    sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
  let Q : Nat → V → V → Prop := fun c t y =>
    ∀ (hc : c < K) (is : List V),
      SpineFit σB ((pr.cdOf c hc).idxBs.map (·.2.2)) is →
      t = tupW (rb.D₀.u c φ) is →
      P c is y
  have hInd := lfpTuple_induction (rb.hClause₀.closed hSatP₀) (rb.hClause₀.mono hSatP₀) Q
    fun c hcN t ht y hy => by
      let S := sepTuple (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ σB) (rb.D₀.Φ φ σB) Q
      have hSmem : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ σB) S := sepTuple_mem _ _ _ _ _
      have hSle : TupleLe rb.D₀.N (rb.D₀.idx φ σB) S (rb.D₀.carrier φ σB) :=
        fun c' _ t' ht' z hz => ((mem_app_sepTuple ht').mp hz).1
      have hSQ : ∀ c', c' < rb.D₀.N → ∀ t', t' ∈ˢ rb.D₀.idx φ σB c' → ∀ z, z ∈ˢ app (S c') t' → Q c' t' z :=
        fun c' _ t' ht' z hz => ((mem_app_sepTuple ht').mp hz).2
      obtain ⟨j, fs, hHFitsS, rfl⟩ := (rb.hClause₀.fibre φ σB hSatP₀ S hSmem c hcN t ht y).mp hy
      have hHFitsC : rb.D₀.HFits φ σB (rb.D₀.carrier φ σB) t c j fs :=
        rb.hClause₀.fitsMono φ σB hSatP₀ S (rb.D₀.carrier φ σB) hSmem (lfpTuple_mem _ _ _ _) hSle c hcN t j fs hHFitsS
      intro hc is his htEq
      have hck : c < spec.members.length := hFlat ▸ hc
      let cd := pr.cdOf c hc
      obtain ⟨hDeq, hmcEq, hψEq, hdsEq⟩ := cd.hRoot hck
      have hj : j < (w.g.ctors.getD c []).length := by
        rw [pr.hCtorsLen c hc, hDeq, hmcEq]; exact hHFitsS.1
      let ctd := pr.ctdOf c hc j hj
      have hSem := ctd.hSem ρ pVals hpFit
      have hHFitsCD : cd.D.HFits (Level.substFn φ cd.cvC.levelParams cd.ci.lvls)
          (consList (cd.dsAs.map (interp V σB)) ρ)
          (cd.D.carrier (Level.substFn φ cd.cvC.levelParams cd.ci.lvls)
            (consList (cd.dsAs.map (interp V σB)) ρ)) t cd.mc j fs := by
        simpa only [σB, hDeq, hmcEq, hψEq, hdsEq ρ pVals hpLen] using hHFitsC
      have htCD : t ∈ˢ cd.D.idx (Level.substFn φ cd.cvC.levelParams cd.ci.lvls)
          (consList (cd.dsAs.map (interp V σB)) ρ) cd.mc := by
        simpa only [σB, hDeq, hmcEq, hψEq, hdsEq ρ pVals hpLen] using ht
      obtain ⟨hFsFit, htRes⟩ := (hSem.2.2.2.2 t htCD fs).mp hHFitsCD
      have hisFitD : SpineFit σB (rb.D₀.ids c φ) is := by
        have h1 := ((cd.hIdxOk ρ pVals hpFit).2.1 is).mp his
        simpa only [σB, hDeq, hmcEq, hψEq, hdsEq ρ pVals hpLen] using h1
      have hresFitD : SpineFit σB (rb.D₀.ids c φ) (ctd.resIdxAs.map (interp V (consList fs σB))) := by
        have h1 := (hSem.2.2.2.1 fs hFsFit).2.1
        simpa only [σB, cd, hDeq, hmcEq, hψEq, hdsEq ρ pVals hpLen] using h1
      have htRes0 : t = tupW (rb.D₀.u c φ) (ctd.resIdxAs.map (interp V (consList fs σB))) := by
        simpa only [σB, cd, hDeq, hmcEq, hψEq] using htRes
      have hisEq : is = ctd.resIdxAs.map (interp V (consList fs σB)) :=
        (tupW_eq_iff_of_spineFit (rb.hClause₀.idxOk φ σB hSatP₀ c hcN) hisFitD hresFitD).mp (htEq.symm.trans htRes0)
      rw [hisEq]
      have hInjEq : rb.D₀.inj φ c j fs = cd.D.inj (Level.substFn φ cd.cvC.levelParams cd.ci.lvls) cd.mc j fs := by
        simp only [hDeq, hmcEq, hψEq]
      rw [hInjEq]
      refine hStep c hc j hj fs hFsFit fun i t_cls tl hi ht_cls hkind xs hXsFit => ?_
      have htk : t_cls < spec.members.length := hFlat ▸ ht_cls
      have htN : t_cls < rb.D₀.N := by rw [rb.hN, rb.hK]; exact htk
      let cdT := pr.cdOf t_cls ht_cls
      let rfs := pr.rfsOf c hc j hj i t_cls tl hi ht_cls hkind
      obtain ⟨hDTeq, hmcTEq, hψTEq, hdsTEq⟩ := cdT.hRoot htk
      -- Extract `appList (fs.getD i pt) xs ∈ˢ app (S t_cls) (tupW (rb.D₀.u t_cls φ) isT)`
      -- from EITHER Arm 1 (`ExprEqPW`) OR Arm 2 (`RecRootCtorWalkJ`)!
      have hAppMemS : appList (fs.getD i pt) xs ∈ˢ
          app (S t_cls) (tupW (rb.D₀.u t_cls φ)
            (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))))) := by
        obtain ⟨_, _, _, dfvs', dres', ws', hop', hws', _, _, _, _, _, hlink, _⟩ := ctd.hRecChecked
        have h1 := Option.some.inj (ctd.hopD.symm.trans hop')
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have h2 : ctd.ws = ws' := Option.some.inj (ctd.hws.symm.trans hws')
        subst h2
        rcases hlink with ⟨_, hEqFlat⟩ | ⟨_, hWalk⟩ | hGe
        · exact flat_arm1_field_mem_sep u h φ rb hck cd ctd hHFitsS.1 hi htk hkind cdT rfs
            (hEqFlat i hi) hpFit hSmem hSle hFsFit hHFitsS.2.1 hXsFit
        · exact flat_arm2_field_mem_sep u h φ rb hck cd ctd hHFitsS.1 hi htk hkind cdT rfs
            hWalk hpFit hSmem hSle hFsFit hHFitsS.2.1 hXsFit
        · omega
      -- And `isT` fits `cdT.idxBs` (hence `rb.D₀.ids t_cls φ`)!
      have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
      have hfsTakeLen : (fs.take i).length = i := by rw [List.length_take, hfsLen]; dsimp only [ctd] at hi ⊢; omega
      have hxsLen : xs.length = tl := by rw [hXsFit.length_eq, List.length_map, rfs.hxBsLen]
      have hFsTakeFit : SpineFit σB ((ctd.fBs.take i).map (·.2.2)) (fs.take i) := by
        have := spineFit_take (i := i) hFsFit (by rw [List.length_map, ctd.hfBsLen]; exact Nat.le_of_lt hi)
        rwa [← List.map_take] at this
      have hisTFitD : SpineFit σB (rb.D₀.ids t_cls φ)
          (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))) := by
        let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
        obtain ⟨hTargWd, _⟩ := rfs.hFieldSem ρ pVals hpFit (fs.take i) hFsTakeFit
        have hLeafWd := (wellDenotedV_mkPisAV_elim hTargWd).2.1 xs hXsFit
        have hdsTLen : cdT.dsAs.length = cdT.ci.nPc := by rw [← denoteMetaSpine_length_eq cdT.hDsSp, cdT.hDsLen]
        have hLeafArgsVal : (cdT.dsAs.map (·.liftN (i + tl) 0) ++ rfs.idxAs0).map
            (interp V (consList xs (consList (fs.take i) σB))) =
            pVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) := by
          rw [List.map_append, List.map_map, ← hdsTEq ρ pVals hpLen]
          congr 1; apply List.map_congr_left; intro d _
          have hcons : consList xs (consList (fs.take i) σB) = consList (fs.take i ++ xs) σB := by rw [consList_append]
          have hlenF : (fs.take i ++ xs).length = i + tl := by simp [hfsTakeLen, hxsLen]
          simp only [Function.comp_apply, hcons, ← hlenF, interp_liftN, shiftE_consList, σB]
        obtain ⟨mem, _, ci0, hmem0, _, hci0, _, hind0, _, _, hnPc0, hnIdx0, _, _⟩ := h.member_classes t_cls htk
        rw [cdT.hci] at hci0; cases hci0
        obtain ⟨mem', _, abSyn, hmem', _, _, _, habSynLen, habSynPos, _, _, hmemAc, _, hsynDrop⟩ := rb.synOk t_cls htk
        rw [hmem0] at hmem'; cases hmem'
        have hIndEq : interp V (consList xs (consList (fs.take i) σB)) (u.mp.base2.acval cdT.ci.ind ψT) =
            interp V ρ (u.mp.base2.acval cdT.ci.ind ψT) :=
          interp_congr_bvarsBelow (pre := []) (u.mp.base2.acval_erase _ _ ▸ u.mp.base2.cval_closed _ _)
        have hmemT : interp V (consList xs (consList (fs.take i) σB)) (u.mp.base2.acval cdT.ci.ind ψT) ∈ˢ
            interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) := by
          have hψ0' : ψT = φ := hψTEq
          rw [hIndEq, hind0, hψ0']; exact hmemAc ρ
        have hspAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := ρ) (ab := abSyn)
          (ret := .sort (spec.resSort.eval φ))
          (by rw [List.length_append, List.length_map, hdsTLen, rfs.hidxAsLen, habSynLen, hnPc0, hnIdx0])
          habSynPos hLeafWd.1 hmemT
        rw [hLeafArgsVal, ← List.take_append_drop spec.nP abSyn, List.map_append] at hspAll
        have hspSplit := (spineFit_append_iff
          (by rw [List.length_map, List.length_take, habSynLen, hpLen]; omega)).mp hspAll
        exact ((hsynDrop ρ pVals ((rb.hParamFit ρ pVals).mp hpFit)).1 _).mp hspSplit.2
      have hisTFitCd : SpineFit σB (cdT.idxBs.map (·.2.2))
          (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))) := by
        have h1 := (cdT.hIdxOk ρ pVals hpFit).2.1
          (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))))
        rw [hDTeq, hmcTEq, hψTEq, hdsTEq ρ pVals hpLen] at h1
        exact h1.mpr hisTFitD
      exact hSQ t_cls htN _ (tupW_mem hisTFitD) _ hAppMemS ht_cls _ hisTFitCd rfl
  intro c hc is y
  dsimp only
  intro his hy
  have hck : c < spec.members.length := hFlat ▸ hc
  have hcN : c < rb.D₀.N := by rw [rb.hN, rb.hK]; exact hck
  let cd := pr.cdOf c hc
  obtain ⟨hDeq, hmcEq, hψEq, hdsEq⟩ := cd.hRoot hck
  have hisD : SpineFit σB (rb.D₀.ids c φ) is := by
    have h1 := ((cd.hIdxOk ρ pVals hpFit).2.1 is).mp his
    simpa only [σB, hDeq, hmcEq, hψEq, hdsEq ρ pVals hpLen] using h1
  have hy0 : y ∈ˢ app (rb.D₀.carrier φ σB c) (tupW (rb.D₀.u c φ) is) := by
    simpa only [σB, cd, hDeq, hmcEq, hψEq, hdsEq ρ pVals hpLen] using hy
  exact hInd c hcN (tupW (rb.D₀.u c φ) is) (tupW_mem hisD) y hy0 hc is his rfl


end FlatInductionSection

end Ix.Kernel.Model.Uniform
