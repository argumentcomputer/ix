import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntCheck

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.IntCheck

open Aiur.Generic.SourceSemantics (World)
open IxCC.Fir (Program FunId CtorInfo Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn Expr funName qualified ctorNameOf qualifyExprF qualifyExpr qualifyName)
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (bigFast paramBigReps retBigRep bigDataFieldRep bigDataFieldNeedsPtr)
open CodecBytesBoundSound
open CertifiedBindings23Concrete
open StreamIntCalls
open InlineFuseDriverBridge (unfusedWorldExcept)
open ScalarEncoder (checkPins checkFn)
open ScalarEncoder (pins_of_check fn_of_check ctor_inj)

variable {F : Type} [Field F] [DecidableEq F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
variable {skip : List String} {base : World F} {fns : List Fn}

private theorem layout_of_check (h : checkLayout P cert plan = true) :
    FirBoolPins P cf ct ∧ ∃ m f t, Nonempty
      (SignedNatDataLayout P cert plan 193 cm 533 m 9349 cf ct 6 7 f t) := by
  unfold checkLayout at h
  dsimp only at h
  split at h
  · rename_i D m f t hd hm hf ht
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    obtain ⟨hp, hk, hptr, hc, hmk, har, hn, hnp, hmag, he, hfk, htk, haf, hat⟩ := h
    refine ⟨pins_of_check hp, m, f, t, ⟨⟨D, [cf.key, ct.key], .enum 9349, .nat, hd,
      hptr, by rw [hc]; rfl, ?_, hm, hmk, har, hn, hnp, hmag, he, by simp, by simp,
      ?_, by simp [ctorNameOf, cf, ct, ScalarEncoder.pinned, Lower.natDigits]; decide, hf, ht, hfk, htk, haf, hat, ctor_inj hk⟩⟩⟩
    · rintro (_ | i) k l hkl <;> simp [hc] at hkl
      exact ⟨rfl, hkl.1.symm, hkl.2.symm⟩
    · simp
  · contradiction

omit [DecidableEq F] in
private theorem call_of_check {g : FunId} {params : List (Nat × IxCC.Fir.Rep)}
    {code : Code} {args : List BigRep} {ret : BigRep} {names : List String} {body : Expr}
    (h : checkCall P cert plan fns g params code args ret names body = true) :
    ∃ fd, P.fun? g = some fd ∧ fd.params = params ∧ fd.body = code ∧
      (∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = args) ∧
      retBigRep cert plan (bigFast P cert) g = ret ∧
      Gadgets.WorldHasFn (unfusedWorldExcept skip base fns) (qualified (funName g))
        names (qualifyExprF F body) := by
  unfold checkCall at h
  split at h
  · rename_i fd hfd
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨hp, hb, ha, hr, hw⟩ := h
    refine ⟨fd, hfd, hp, Driver.firCodeEq_eq hb, ?_, hr, fn_of_check hw⟩
    intro fd' hfd'
    cases Option.some.inj (hfd.symm.trans hfd')
    exact ha
  · contradiction

private theorem dataName : TypedRep.dataQName 193 = qualified "D193" := by
  simp [TypedRep.dataQName, TypedRep.dataName, Lower.natDigits]
  rfl

private theorem signName : TypedRep.enumQName 9349 = qualified "E9349" := by
  simp [TypedRep.enumQName, TypedRep.enumName, Lower.natDigits]
  rfl

private theorem mkName : ctorNameOf 533 cm.key = "C533" := by
  simp [ctorNameOf, cm, Lower.natDigits]
  rfl

private theorem falseName : ctorNameOf 6 cf.key = "C6" := by
  simp [ctorNameOf, cf, ScalarEncoder.pinned, Lower.natDigits]
  rfl

private theorem trueName : ctorNameOf 7 ct.key = "C7" := by
  simp [ctorNameOf, ct, ScalarEncoder.pinned, Lower.natDigits]
  rfl

-- Unfold both sides until only qualification of closed names remains.
local macro "closeWrapper " h:ident : tactic =>
  `(tactic| (
    simp only [qualifyExprF, unwrap, wrap, arg, qualifyExpr, Lower.qualifyPat,
      Lower.qualifyTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map_cons, List.map_nil, Option.map_some, Nat.cast_zero, Nat.cast_one,
      SignedNatBigAdapter.ofDataDecl, dataName, signName, mkName, falseName,
      trueName] at $h ⊢
    exact $h))

local macro "freshLocal" : tactic =>
  `(tactic| simp [SignedNatBigAdapter.ofDataDecl] <;> decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem of_check (hash : StreamHashCalls.Hash P)
    (h : check P cert plan fns = true) :
    ∀ g ∈ [849, 850, 853, 854, 855, 856, 857, 858, 859, 860],
      Core P cert plan hash (unfusedWorldExcept skip base fns) g := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hl, h849, h850, h853, h854, h855, h856, h857, h858, h859, h860⟩ := h
  obtain ⟨hp, m, f, t, ⟨layout⟩⟩ := layout_of_check hl
  have hmatch := matchesData (world := unfusedWorldExcept skip base fns) layout
  obtain ⟨fd849, hf849, hp849, hb849, ha849, hr849, hw849⟩ :=
    call_of_check (skip := skip) (base := base) h849
  obtain ⟨fd850, hf850, hp850, hb850, ha850, hr850, hw850⟩ :=
    call_of_check (skip := skip) (base := base) h850
  obtain ⟨fd853, hf853, hp853, hb853, ha853, hr853, hw853⟩ :=
    call_of_check (skip := skip) (base := base) h853
  obtain ⟨fd854, hf854, hp854, hb854, ha854, hr854, hw854⟩ :=
    call_of_check (skip := skip) (base := base) h854
  obtain ⟨fd855, hf855, hp855, hb855, ha855, hr855, hw855⟩ :=
    call_of_check (skip := skip) (base := base) h855
  obtain ⟨fd856, hf856, hp856, hb856, ha856, hr856, hw856⟩ :=
    call_of_check (skip := skip) (base := base) h856
  obtain ⟨fd857, hf857, hp857, hb857, ha857, hr857, hw857⟩ :=
    call_of_check (skip := skip) (base := base) h857
  obtain ⟨fd858, hf858, hp858, hb858, ha858, hr858, hw858⟩ :=
    call_of_check (skip := skip) (base := base) h858
  obtain ⟨fd859, hf859, hp859, hb859, ha859, hr859, hw859⟩ :=
    call_of_check (skip := skip) (base := base) h859
  obtain ⟨fd860, hf860, hp860, hb860, ha860, hr860, hw860⟩ :=
    call_of_check (skip := skip) (base := base) h860
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine .intNeg (aNm := "l100909") hp rfl hf849 hp849
      hb849
      (.ofDataDecl layout) hmatch
      ?_ ha849 hr849
    closeWrapper hw849
  · refine .intNatAbs (aNm := "l100926") hf850 hp850
      hb850
      (.ofDataDecl layout) hmatch .ofBigNat
      ?_ ha850 hr850
    closeWrapper hw850
  · refine .intAdd (aNm := "l100936") (bNm := "l100937") hp rfl hf853 hp853
      hb853
      (.ofDataDecl layout) hmatch (by decide)
      (by freshLocal) (by freshLocal) (by freshLocal)
      ?_ ha853 hr853
    closeWrapper hw853
  · refine .intSub (aNm := "l101024") (bNm := "l101025") hp rfl hf854 hp854
      ⟨849, 853, _, _, _, _, _, hb854, hf849, hp849, hb849, hf853, hp853, hb853⟩
      (.ofDataDecl layout) hmatch (by decide)
      (by freshLocal) (by freshLocal) (by freshLocal)
      ?_ ha854 hr854
    closeWrapper hw854
  · refine .intMul (aNm := "l101027") (bNm := "l101028") hp rfl hf855 hp855
      hb855
      (.ofDataDecl layout) hmatch (by decide)
      (by freshLocal) (by freshLocal) (by freshLocal)
      ?_ ha855 hr855
    closeWrapper hw855
  · refine .intEdiv (aNm := "l101064") (bNm := "l101065") hp rfl hf856 hp856
      hb856
      (.ofDataDecl layout) hmatch (by decide)
      (by freshLocal) (by freshLocal) (by freshLocal)
      ?_ ha856 hr856
    closeWrapper hw856
  · refine .intEmod (aNm := "l101135") (bNm := "l101136") hp rfl hf857 hp857
      hb857
      (.ofDataDecl layout) hmatch (by decide)
      (by freshLocal) (by freshLocal) (by freshLocal)
      ?_ ha857 hr857
    closeWrapper hw857
  · refine .intPow (aNm := "l101175") (eNm := "l101176") hp rfl hf858 hp858
      hb858
      (.ofDataDecl layout) hmatch .ofBigNat (by decide) (by freshLocal)
      ?_ ha858 hr858
    closeWrapper hw858
  · refine .intBmod (aNm := "l101198") (mNm := "l101199") hp rfl hf859 hp859
      hb859
      (.ofDataDecl layout) hmatch .ofBigNat (by decide) (by freshLocal)
      ?_ ha859 hr859
    closeWrapper hw859
  · refine .intBdiv (aNm := "l101243") (mNm := "l101244") hp rfl hf860 hp860
      ⟨853, _, _, _, hb860, hf853, hp853, hb853⟩
      (.ofDataDecl layout) hmatch .ofBigNat (by decide) (by freshLocal)
      ?_ ha860 hr860
    closeWrapper hw860

end IxCC.AiurBackend.StreamBindings.IntCheck

/-- info: 'IxCC.AiurBackend.StreamBindings.IntCheck.of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.StreamBindings.IntCheck.of_check
