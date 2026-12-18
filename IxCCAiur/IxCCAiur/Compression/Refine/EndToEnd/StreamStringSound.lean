import IxCCAiur.Compression.Refine.EndToEnd.StreamStringCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound

/-! Turn checked FIR bodies, slots, and pre-fusion wrappers into the complete
set of string implementations. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.StringCheck

open IxCC.Fir (Program FunId Code Fun)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn funName natLimit qualifyExprF qualifyExpr qualifyName)
open BigNatLower (BigNatPlan BigRep)
open BigNatWholeProof (bigFast paramBigReps retBigRep)
open ScalarEncoder (pinned checkFn fn_of_check)
open CodecBytesBoundSound (BoolBigOutAdapter BoolOutLayout)
open InlineFuseDriverBridge (unfusedWorldExcept)

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}

private theorem entry_of_check {g : FunId} {ps : List BigRep} {ret : BigRep} {body : Code}
    (h : checkEntry P cert plan g ps ret body = true) :
    (∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = ps) ∧
    retBigRep cert plan (bigFast P cert) g = ret ∧
    ∃ fd, P.fun? g = some fd ∧ fd.params.map Prod.fst = List.range ps.length ∧ fd.body = body := by
  unfold checkEntry at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨params, rp, rr, code⟩ := h
    refine ⟨?_, rr, fd, hf, params, Driver.firCodeEq_eq code⟩
    intro f eq
    cases Option.some.inj (hf.symm.trans eq)
    exact rp

private theorem single {fd : Fun} (h : fd.params.map Prod.fst = [0]) :
    ∃ r, fd.params = [(0, r)] := by
  cases e : fd.params with
  | nil => simp [e] at h
  | cons a as =>
    rcases a with ⟨v, r⟩
    simp [e] at h
    exact ⟨r, by rw [h.1, h.2]⟩

open private ScalarEncoder.two_params from IxCCAiur.Compression.Refine.EndToEnd.StreamScalarSound

private theorem helper_of_check {g : FunId} {body : Code} (h : checkHelper P g body = true) :
    ∃ fd r s, P.fun? g = some fd ∧ fd.params = [(0, r), (1, s)] ∧ fd.body = body := by
  unfold checkHelper at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨r, s, e⟩ := ScalarEncoder.two_params fd.params h.1
    exact ⟨fd, r, s, hf, e, Driver.firCodeEq_eq h.2⟩

variable {F : Type} [Field F] [DecidableEq F]
variable {s : Aiur.Generic.Source F} {skip : List String} {fns : List Fn}

set_option maxHeartbeats 1500000 in
theorem of_check (hash : StreamHashCalls.Hash P) (fc : Gadgets.FieldCompatible F)
    (h : checkSource s skip P cert plan fns = true) :
    let w := unfusedWorldExcept skip s.world fns
    ScalarEncoder P cert plan w 937 ∧ Core P cert plan hash w 873 ∧
    Core P cert plan hash w 874 ∧ Core P cert plan hash w 883 ∧ Core P cert plan hash w 939 := by
  simp only [checkSource, check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨encoder, hbool, fir, wrap, lib, hs, hb, io⟩ := h
  have hix := IxVMCertChain.ixvmIOWorld_unfusedWorldExcept fns lib hs
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hb) io)
  refine ⟨ScalarEncoder.of_check fc hix encoder, ?_⟩
  simp only [ScalarEncoder.check, Bool.and_eq_true, and_assoc] at encoder
  obtain ⟨keys, layout, _, adapters⟩ := encoder
  obtain ⟨⟨en, ec, ⟨L⟩⟩, clean⟩ := ScalarEncoder.list_of_check
    (show ScalarEncoder.checkList P cert plan pinned.d pinned.cn pinned.cc (.natLt 256) 256 = true from layout)
  simp only [ScalarEncoder.checkWrappers, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at adapters
  obtain ⟨_, hto, hfrom, toFn, fromFn, _⟩ := adapters
  have matchList := StreamStrings.Matches.ofWire fc hix L clean (List.mem_singleton_self _)
    (ScalarEncoder.ctor_inj keys) hto hfrom (fn_of_check toFn) (fn_of_check fromFn)
  simp only [CodecCheck.checkBool, Bool.and_eq_true, beq_iff_eq, and_assoc] at hbool
  obtain ⟨hp, hcf, hct, hem⟩ := hbool
  obtain ⟨ef, hef, hkf, haf⟩ := CodecCheck.ctor_of_check hcf
  obtain ⟨et, het, hkt, hat⟩ := CodecCheck.ctor_of_check hct
  let ok := BoolOutLayout.ofEnum CodecCheck.cf CodecCheck.ct _ _ ef et hem
    (by simp) (by simp) hef het hkf hkt haf hat
  have pins := ScalarEncoder.pins_of_check hp
  simp only [checkWrappers, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at wrap
  obtain ⟨heName, size, last, eq, append⟩ := wrap
  have sizeFn := fn_of_check (skip := skip) (base := s.world) size
  have lastFn := fn_of_check (skip := skip) (base := s.world) last
  have eqFn := fn_of_check (skip := skip) (base := s.world) eq
  have appendFn := fn_of_check (skip := skip) (base := s.world) append
  simp [unwrap, eqExpr, qualifyExprF, qualifyExpr, qualifyName, hto, hfrom, heName,
    Aiur.Generic.Expr.map, Lower.qualifyPat, Aiur.Generic.Pattern.map] at sizeFn lastFn eqFn appendFn
  simp only [checkFir, Bool.and_eq_true, and_assoc] at fir
  obtain ⟨fs, fl, hl, fe, he, fa⟩ := fir
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pr, rr, fd, hf, ps, body⟩ := entry_of_check fs
    obtain ⟨r, params⟩ := single (fd := fd) ps
    exact .strByteSizeField (bOut := natLimit) (aNm := "l105209") (le_refl _)
      L.hKeyNe hf params body _ matchList sizeFn pr rr
  · obtain ⟨pr, rr, fd, hf, ps, body⟩ := entry_of_check fl
    obtain ⟨r, params⟩ := single (fd := fd) ps
    obtain ⟨f, ra, rb, hg, pg, bg⟩ := helper_of_check hl
    exact .strLastChar (bOut := 68174848) (aNm := "l105215") pins L.hKeyNe hf params
      ⟨938, f, ra, rb, body, hg, pg, bg⟩ _ matchList (by decide) lastFn pr rr
  · obtain ⟨pr, rr, fd, hf, ps, body⟩ := entry_of_check fe
    obtain ⟨r, t, params⟩ := ScalarEncoder.two_params fd.params ps
    obtain ⟨f, ra, rb, hg, pg, bg⟩ := helper_of_check he
    refine .strEq (aNm := "l105581") (bNm := "l105582") pins L.hKeyNe hf params
      ⟨423, f, ra, rb, body, hg, pg, bg⟩ _ matchList (BoolBigOutAdapter.ofBoolOutLayout ok)
      ?_ (by decide) ?_ pr rr
    · intro b
      cases b <;> rfl
    · simp only [BoolBigOutAdapter.ofBoolOutLayout, ok, BoolOutLayout.wrapExpr, TypedRep.enumQName]
      exact eqFn
  · obtain ⟨pr, rr, fd, hf, ps, body⟩ := entry_of_check fa
    obtain ⟨r, t, params⟩ := ScalarEncoder.two_params fd.params ps
    exact .strAppend (aNm := "l109042") (bNm := "l109043") L.hKeyNe rfl hf params body
      _ matchList (by decide) appendFn pr rr

/-- info: 'IxCC.AiurBackend.StreamBindings.StringCheck.of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_check

end IxCC.AiurBackend.StreamBindings.StringCheck
