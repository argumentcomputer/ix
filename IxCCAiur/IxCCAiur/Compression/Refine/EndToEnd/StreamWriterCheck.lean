import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecCheck

/-! Check the three writer implementations as a unit, preserving the calls
from digest-to-stream to prepend-digest and from prepend-digest to write-u32. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.CodecCheck

open Aiur
open IxCC.Fir (Program FunId CtorInfo Code Fun)
open IxCC.Fir.Shape (ShapeCert)
open Lower (funName natLimit)
open TypedRep (Rep scanFeatures dataIsPtr dataName)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open CodecBytesBoundSound StreamElimStageB
open ScalarEncoder (index)

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}

def checkWriter (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (g : FunId) (rs : List Rep) (body : Code) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    checkBigSlotBridge P cert plan [4, 0] g &&
    fd.params.map Prod.fst == List.range rs.length &&
    funParamReps P cert g fd == rs && funRetRep P cert g == .data 4 &&
    Driver.firCodeEq fd.body body

def checkWriters (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  checkBytes P cert && checkDigest P cert && !dataIsPtr P cert (scanFeatures P) 0 &&
  checkWriter P cert plan 425 [.nat natLimit, .data 4] (StreamWriterCalls.wordCode cc) &&
  checkWriter P cert plan 246 [.data 0, .data 4] (StreamWriterCalls.prependCode cd 425) &&
  checkWriter P cert plan 245 [.data 0] (.bind 1 (.ctor cn []) (.tcall 246 [.var 0, .var 1]))

def digestDesc (P : Program) : BytesPrimLink.DigestWordsDesc :=
  ⟨dataName 0, ctorName P cd, false⟩

def wordSpec : StageBSpec := ⟨funName 425, ["l57059", "l57060"], .writeU32Le⟩

def prependSpec (P : Program) : StageBSpec :=
  ⟨funName 246, ["l32941", "l32942"], .prependDigest (digestDesc P)⟩

def streamSpec (P : Program) : StageBSpec :=
  ⟨funName 245, ["l32939"], .digestToStream (digestDesc P)⟩

theorem digestIn_of_check (h : checkDigest P cert = true) :
    ∃ e, Nonempty (DigestWordsInLayout P cert 0 cd (index P cd) e natLimit) := by
  obtain ⟨e, ⟨L⟩⟩ := digest_of_check h
  refine ⟨e, ⟨⟨L, ?_⟩⟩⟩
  unfold checkDigest at h
  rw [L.hdata] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hc := L.hctor
  simp only [h.1.1, List.mem_singleton, Prod.mk.injEq] at hc
  intro k fl hm
  simpa only [h.1.1, List.mem_singleton, Prod.mk.injEq, hc.2] using hm

theorem pairParams {fd : Fun} (h : fd.params.map Prod.fst = [0, 1]) :
    ∃ r s, fd.params = [(0, r), (1, s)] := by
  cases e : fd.params with
  | nil => simp [e] at h
  | cons a as =>
    cases as with
    | nil => simp [e] at h
    | cons b bs =>
      rcases a with ⟨v, r⟩
      rcases b with ⟨w, s⟩
      simp [e] at h
      exact ⟨r, s, by rw [h.1, h.2.1, h.2.2]⟩

theorem oneParam {fd : Fun} (h : fd.params.map Prod.fst = [0]) :
    ∃ r, fd.params = [(0, r)] := by
  cases e : fd.params with
  | nil => simp [e] at h
  | cons a as =>
    rcases a with ⟨v, r⟩
    simp [e] at h
    exact ⟨r, by rw [h.1, h.2]⟩

variable {F : Type} [Field F]

theorem writer_of_check {g : FunId} {rs : List Rep} {body : Code}
    (h : checkWriter P cert plan g rs body = true) :
    BigSlotBridge (F := F) P cert plan g ∧
    (∀ fd, P.fun? g = some fd → funParamReps P cert g fd = rs) ∧
    funRetRep P cert g = .data 4 ∧
    ∃ fd, P.fun? g = some fd ∧ fd.params.map Prod.fst = List.range rs.length ∧ fd.body = body := by
  unfold checkWriter at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨hs, ps, rp, rr, code⟩ := h
    refine ⟨bigSlotBridge_of_check hs, ?_, rr, fd, hf, ps, Driver.firCodeEq_eq code⟩
    intro f eq
    cases Option.some.inj (hf.symm.trans eq)
    exact rp

theorem writers_of_check [DecidableEq F] (h : checkWriters P cert plan = true) :
    Codec P cert plan F (bytes P) 425 wordSpec ∧
    Codec P cert plan F (bytes P) 246 (prependSpec P) ∧
    Codec P cert plan F (bytes P) 245 (streamSpec P) := by
  simp only [checkWriters, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at h
  obtain ⟨hb, hd, hnp, hw, hp, hs⟩ := h
  obtain ⟨en, ec, ⟨lb⟩⟩ := bytes_of_check hb
  obtain ⟨ed, ⟨ld⟩⟩ := digestIn_of_check hd
  obtain ⟨sw, pw, rw, fw, ew, mw, bw⟩ := writer_of_check (F := F) hw
  obtain ⟨sp, pp, rp, fp, ep, mp, bp⟩ := writer_of_check (F := F) hp
  obtain ⟨ss, ps, rs, fs, es, ms, bs⟩ := writer_of_check (F := F) hs
  obtain ⟨rw0, rw1, aw⟩ := pairParams (fd := fw) mw
  obtain ⟨rp0, rp1, ap⟩ := pairParams (fd := fp) mp
  obtain ⟨rs0, as⟩ := oneParam (fd := fs) ms
  have body : StreamWriterCalls.PrependBody P cd cc fp.body :=
    ⟨425, fw, rw0, rw1, bp, ew, aw, bw⟩
  refine ⟨.writeU32Le sw lb rfl rfl (by decide) (by decide) pw rw rfl ew aw (.inr bw),
    .prependDigest sp ld lb rfl hnp.symm rfl rfl (by decide) (by decide) (by decide)
      pp rp rfl ep ap (.inr body),
    .digestToStream ss ld lb rfl hnp.symm rfl rfl rfl ps rs rfl rfl es as
      (.inr ⟨246, fp, rp0, rp1, bs, ep, ap, body⟩)⟩

/-- info: 'IxCC.AiurBackend.StreamBindings.CodecCheck.writers_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms writers_of_check

end IxCC.AiurBackend.StreamBindings.CodecCheck
