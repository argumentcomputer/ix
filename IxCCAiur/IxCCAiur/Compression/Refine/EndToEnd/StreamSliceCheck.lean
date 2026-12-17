import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecCheck

/-! Validate the linked slice and skip readers, including the recursive
helpers and the reversal used by the successful slice path. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.CodecCheck

open IxCC.Fir (Program FunId CtorInfo Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (funName natLimit)
open TypedRep (scanFeatures repOf dataIsPtr dataFieldNeedsPtr dataName)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open CodecBytesBoundSound StreamElimStageB
open ScalarEncoder (index)

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
variable {F : Type} [Field F] [DecidableEq F]

def skipOut := ctor 3974 0 2
def sliceOut := ctor 2417 0 3

def checkHelper (P : Program) (g : FunId) (ps : List Nat) (body : Code) : Bool :=
  match P.fun? g with
  | none => false
  | some fd => fd.params.map Prod.fst == ps && Driver.firCodeEq fd.body body

theorem helper_of_check {g : FunId} {ps : List Nat} {body : Code}
    (h : checkHelper P g ps body = true) :
    ∃ fd, P.fun? g = some fd ∧ fd.params.map Prod.fst = ps ∧ fd.body = body := by
  unfold checkHelper at h
  split at h
  · contradiction
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, by assumption, h.1, Driver.firCodeEq_eq h.2⟩

theorem paramsCons {ps : List (Nat × IxCC.Fir.Rep)} {x : Nat} {xs : List Nat}
    (h : ps.map Prod.fst = x :: xs) :
    ∃ r rest, ps = (x, r) :: rest ∧ rest.map Prod.fst = xs := by
  rcases ps with _ | ⟨⟨v,r⟩,rest⟩
  · contradiction
  · simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨r, rest, by rw [h.1], h.2⟩

theorem paramsTwo {ps : List (Nat × IxCC.Fir.Rep)} (h : ps.map Prod.fst = [0,1]) :
    ∃ r s, ps = [(0,r),(1,s)] := by
  obtain ⟨r, _, h0, h1⟩ := paramsCons h
  obtain ⟨s, _, h2, h3⟩ := paramsCons h1
  exact ⟨r, s, by rw [h0, h2, List.map_eq_nil_iff.mp h3]⟩

def checkSkipBody (P : Program) (body : Code) : Bool :=
  P.known.natZero == some (.src 3061) && P.known.natSucc == some (.src 3062) &&
  Driver.firCodeEq body (StreamSliceCalls.skipCode 488 cf ct skipOut) &&
  checkHelper P 488 [0,1] (StreamSliceCalls.skipAuxCode 488 (.src 3061) (.src 3062) cn cc cf ct skipOut)

theorem skipBody_of_check {body : Code} (h : checkSkipBody P body = true) :
    StreamSliceCalls.SkipBody P cn cc cf ct skipOut body := by
  simp only [checkSkipBody, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨hz, hs, hb, ha⟩ := h
  obtain ⟨fd, hf, ps, he⟩ := helper_of_check ha
  obtain ⟨r, s, hr⟩ := paramsTwo ps
  exact ⟨rfl, 488, fd, r, s, _, _, Driver.firCodeEq_eq hb, hz, hs, by decide, hf, hr, he⟩

def checkSliceBody (P : Program) (body : Code) : Bool :=
  P.known.natZero == some (.src 3061) && P.known.natSucc == some (.src 3062) &&
  Driver.firCodeEq body (StreamSliceCalls.sliceCode 279 cn cf ct sliceOut) &&
  checkHelper P 279 [0,1,2] (StreamSliceCalls.takeAuxCode 279 686 (.src 3061) (.src 3062)
    cn cc cf ct sliceOut) &&
  checkHelper P 686 [0,1] (StreamSliceCalls.reverseCode 686 cn cc)

theorem sliceBody_of_check {body : Code} (h : checkSliceBody P body = true) :
    StreamSliceCalls.SliceBody P cn cc cf ct sliceOut body := by
  simp only [checkSliceBody, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨hz, hs, hb, ha, hr⟩ := h
  obtain ⟨fd, hf, ps, he⟩ := helper_of_check ha
  obtain ⟨fr, hfr, prs, her⟩ := helper_of_check hr
  obtain ⟨r3, r4, hrev⟩ := paramsTwo prs
  obtain ⟨r0, _, h0, ps⟩ := paramsCons ps
  obtain ⟨r1, _, h1, ps⟩ := paramsCons ps
  obtain ⟨r2, _, h2, ps⟩ := paramsCons ps
  exact ⟨279, 686, fd, fr, r0, r1, r2, r3, r4, _, _, Driver.firCodeEq_eq hb, hz, hs,
    by decide, hf, by rw [h0, h1, h2, List.map_eq_nil_iff.mp ps], he, hfr, hrev, her⟩

def checkSliceResult (P : Program) (cert : ShapeCert) (d : Nat)
    (c : CtorInfo) (tail : List IxCC.Shape.Shape) : Bool :=
  let feat := scanFeatures P
  match cert.data? d with
  | none => false
  | some D =>
    D.ctors == [(c.key, .enum 9369 :: tail)] &&
    !dataIsPtr P cert feat d && !dataFieldNeedsPtr P cert feat d (.data 4) &&
    checkCtor P c &&
    repOf P cert feat (.enum 9369) == .enum 9369 && repOf P cert feat (.data 4) == .data 4

theorem skipOut_of_check (h : checkSliceResult P cert 20 skipOut [.data 4] = true)
    (ok : BoolOutLayout P cert (.enum 9369)) :
    ∃ e, ∃ L : SkipResLayout P cert 20 skipOut (index P skipOut) e (.enum 9369) (.data 4),
      L.okL = ok := by
  simp only [checkSliceResult] at h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    obtain ⟨cs, np, rp, hc, re, rr⟩ := h
    obtain ⟨e, he, hk, ha⟩ := ctor_of_check hc
    exact ⟨e, ⟨D, .enum 9369, .data 4, ok, hd, np, rp, by simp [cs], he, hk, ha, re, rr⟩, rfl⟩

theorem sliceOut_of_check (h : checkSliceResult P cert 73 sliceOut [.data 4, .data 4] = true)
    (ok : BoolOutLayout P cert (.enum 9369)) :
    ∃ e, ∃ L : ParseBytesLayout P cert 73 sliceOut (index P sliceOut) e
      (.enum 9369) (.data 4) (.data 4), L.okL = ok := by
  simp only [checkSliceResult] at h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    obtain ⟨cs, np, rp, hc, re, rr⟩ := h
    obtain ⟨e, he, hk, ha⟩ := ctor_of_check hc
    exact ⟨e, ⟨D, .enum 9369, .data 4, .data 4, ok, hd, np, rp, rp, by simp [cs], he, hk, ha,
      re, rr, rr⟩, rfl⟩

def skipSpec (P : Program) (nNm sNm : String) : StageBSpec :=
  ⟨funName 280, [nNm, sNm], .skipBytesN (some ⟨dataName 20, ctorName P skipOut, boolKind P⟩)⟩

def checkSkip (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  match P.fun? 280 with
  | none => false
  | some fd =>
    checkBigSlotBridge P cert plan [4, 20] 280 &&
    checkBytes P cert && checkBool P cert && checkSliceResult P cert 20 skipOut [.data 4] &&
    fd.params.map Prod.fst == [0,1] && funParamReps P cert 280 fd == [.nat natLimit, .data 4] &&
    funRetRep P cert 280 == .data 20 && checkSkipBody P fd.body

theorem skip_of_check {nNm sNm : String} (hne : nNm ≠ sNm)
    (h : checkSkip P cert plan = true) :
    Codec P cert plan F (bytes P) 280 (skipSpec P nNm sNm) := by
  unfold checkSkip at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨slots, hb, ho, hout, ps, rp, rr, body⟩ := h
    obtain ⟨en, ec, ⟨lb⟩⟩ := bytes_of_check hb
    obtain ⟨hp, ok, wrap, hm⟩ := bool_of_check (F := F) ho
    obtain ⟨eo, lr, hl⟩ := skipOut_of_check hout ok
    obtain ⟨r0, r1, hr⟩ := paramsTwo ps
    rw [← hl] at wrap hm
    refine Codec.skipBytesN (bIn := natLimit) (bigSlotBridge_of_check slots)
      lb lr hne rfl rfl rfl rfl rfl wrap ?_ rr hp lb.hKeyNe rfl hf hr
      (.inr ⟨rfl, skipBody_of_check body⟩) hm
    intro f eq
    cases Option.some.inj (hf.symm.trans eq)
    exact rp

def sliceSpec (P : Program) (nNm sNm : String) : StageBSpec :=
  ⟨funName 128, [nNm, sNm], .readBytesSlice (some ⟨dataName 73, ctorName P sliceOut, boolKind P⟩)⟩

def checkSlice (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  match P.fun? 128 with
  | none => false
  | some fd =>
    checkBigSlotBridge P cert plan [4, 73] 128 &&
    checkBytes P cert && checkBool P cert && checkSliceResult P cert 73 sliceOut [.data 4, .data 4] &&
    fd.params.map Prod.fst == [0,1] && funParamReps P cert 128 fd == [.nat natLimit, .data 4] &&
    funRetRep P cert 128 == .data 73 && checkSliceBody P fd.body

theorem slice_of_check {nNm sNm : String} (hne : nNm ≠ sNm)
    (h : checkSlice P cert plan = true) :
    Codec P cert plan F (bytes P) 128 (sliceSpec P nNm sNm) := by
  unfold checkSlice at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨slots, hb, ho, hout, ps, rp, rr, body⟩ := h
    obtain ⟨en, ec, ⟨lb⟩⟩ := bytes_of_check hb
    obtain ⟨hp, ok, wrap, hm⟩ := bool_of_check (F := F) ho
    obtain ⟨eo, lr, hl⟩ := sliceOut_of_check hout ok
    obtain ⟨r0, r1, hr⟩ := paramsTwo ps
    rw [← hl] at wrap hm
    refine Codec.readBytesSlice (bIn := natLimit) (bigSlotBridge_of_check slots)
      lb lr hne rfl rfl rfl rfl rfl wrap ?_ rr hp lb.hKeyNe rfl rfl rfl hf hr
      (.inr ⟨rfl, sliceBody_of_check body⟩) hm
    intro f eq
    cases Option.some.inj (hf.symm.trans eq)
    exact rp

end IxCC.AiurBackend.StreamBindings.CodecCheck
