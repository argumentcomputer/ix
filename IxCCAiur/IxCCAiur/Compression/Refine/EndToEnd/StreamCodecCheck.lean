import IxCCAiur.Compression.Refine.EndToEnd.StreamSlotCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamScalarCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodec

/-! Structural evidence for the linked `read_addr32` implementation. The checked
layout includes slot upgrades, enum ordering, and both nested data structures. -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.CodecCheck

open Aiur
open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open Lower (qualified funName ctorNameOf natLimit)
open TypedRep (Rep scanFeatures repOf dataIsPtr dataFieldNeedsPtr dataName enumName)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep DigestWordsLayout)
open CodecBytesBoundSound StreamElimStageB
open ScalarEncoder (index checkPins pins_of_check)

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}

def ctor (id tag fields : Nat) : CtorInfo :=
  ⟨.src id, tag, fields, 0, List.replicate fields .shared⟩

def cn := ctor 2683 0 0
def cc := ctor 2684 1 2
def cf := ctor 9351 0 0
def ct := ctor 9352 1 0
def cw := ctor 5090 0 3
def cd := ctor 5115 0 8
def co := ctor 7029 0 3

def ctorName (P : Program) (c : CtorInfo) := ctorNameOf (index P c) c.key

def checkCtor (P : Program) (c : CtorInfo) : Bool :=
  match P.ctors[index P c]? with
  | some e => e.key == c.key && e.arity == c.arity
  | none => false

theorem ctor_of_check {c : CtorInfo} (h : checkCtor P c = true) :
    ∃ e, P.ctors[index P c]? = some e ∧ e.key = c.key ∧ e.arity = c.arity := by
  unfold checkCtor at h
  split at h
  · exact ⟨_, by assumption, by simpa only [Bool.and_eq_true, beq_iff_eq] using h⟩
  · contradiction

def bytes (P : Program) : WitnessIO.DataByteListDesc :=
  ⟨dataName 4, ctorName P cn, ctorName P cc⟩

def checkBytes (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  match cert.data? 4 with
  | none => false
  | some D =>
    D.ctors == [(cn.key, []), (cc.key, [.nat, .data 4])] &&
    !dataIsPtr P cert feat 4 && dataFieldNeedsPtr P cert feat 4 (.data 4) &&
    ctorName P cn != ctorName P cc && checkCtor P cn && checkCtor P cc &&
    repOf P cert feat .nat == .nat natLimit && repOf P cert feat (.data 4) == .data 4

theorem bytes_of_check (h : checkBytes P cert = true) :
    ∃ en ec, Nonempty (DataByteListLayout P cert 4 cn cc (index P cn) (index P cc) en ec) := by
  unfold checkBytes at h
  dsimp only at h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, and_assoc] at h
    obtain ⟨ctors, np, tp, ne, hn, hc, rn, rd⟩ := h
    obtain ⟨en, enAt, enKey, enAr⟩ := ctor_of_check hn
    obtain ⟨ec, ecAt, ecKey, ecAr⟩ := ctor_of_check hc
    refine ⟨en, ec, ⟨⟨D, .nat, .data 4, hd, np, tp, ?_, ?_, ?_, by decide,
      ne, enAt, ecAt, enKey, ecKey, enAr, ecAr,
      .inr ⟨natLimit, by decide, rn⟩, rd⟩⟩⟩
    · simp [ctors]
    · simp [ctors]
    · intro k fl hm
      simpa only [ctors, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using hm

def checkDigest (P : Program) (cert : ShapeCert) : Bool :=
  match cert.data? 0 with
  | none => false
  | some D =>
    D.ctors == [(cd.key, List.replicate 8 .nat)] &&
    checkCtor P cd && repOf P cert (scanFeatures P) .nat == .nat natLimit

theorem digest_of_check (h : checkDigest P cert = true) :
    ∃ e, Nonempty (DigestWordsLayout P cert 0 cd (index P cd) e natLimit) := by
  unfold checkDigest at h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, he, hk, ha⟩ := ctor_of_check h.1.2
    refine ⟨e, ⟨⟨D, List.replicate 8 .nat, hd, by simp [h.1.1], he, hk, ha,
      rfl, ?_, by decide⟩⟩⟩
    intro sh hm
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hm
    exact h.2

def boolKind (P : Program) : CodecPrimLink.BoolRepKind :=
  .boolEnum ⟨enumName 9350, ctorName P cf, ctorName P ct⟩

def checkBool (P : Program) (cert : ShapeCert) : Bool :=
  checkPins P cf ct && checkCtor P cf && checkCtor P ct &&
  cert.enum? 9350 == some [cf.key, ct.key]

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem bool_of_check (h : checkBool P cert = true) :
    CertifiedBindings23Concrete.FirBoolPins P cf ct ∧
    ∃ L : BoolOutLayout P cert (.enum 9350),
      stageBWrapBoolF (F := F) (boolKind P) (.var "_c_ok") = L.wrapExpr (.var "_c_ok") ∧
      CertifiedBindingsCodecBytes.FirBoolLayoutMatches L cf ct false := by
  simp only [checkBool, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨hp, hf, ht, hem⟩ := h
  obtain ⟨ef, hef, hkf, haf⟩ := ctor_of_check hf
  obtain ⟨et, het, hkt, hat⟩ := ctor_of_check ht
  refine ⟨pins_of_check hp, BoolOutLayout.ofEnum cf ct (index P cf) (index P ct) ef et
    hem (by simp) (by simp) hef het hkf hkt haf hat, rfl, ?_⟩
  intro b
  cases b <;> rfl

def checkAddrOut (P : Program) (cert : ShapeCert) : Bool :=
  let feat := scanFeatures P
  match cert.data? 16 with
  | none => false
  | some D =>
    D.ctors == [(co.key, [.enum 9350, .data 0, .data 4])] &&
    !dataIsPtr P cert feat 16 && !dataIsPtr P cert feat 0 &&
    !dataFieldNeedsPtr P cert feat 16 (.data 0) && !dataFieldNeedsPtr P cert feat 16 (.data 4) &&
    checkCtor P co &&
    repOf P cert feat (.enum 9350) == .enum 9350 &&
    repOf P cert feat (.data 0) == .data 0 && repOf P cert feat (.data 4) == .data 4

theorem addrOut_of_check (h : checkAddrOut P cert = true)
    {ew : IxCC.Lam.CtorInfo} (digest : DigestWordsLayout P cert 0 cd (index P cd) ew natLimit)
    (ok : BoolOutLayout P cert (.enum 9350)) :
    ∃ e, ∃ L : ParseAddrWordsLayout P cert 16 co (index P co) e (.enum 9350) 0 cd
        (index P cd) ew natLimit (.data 4), L.okL = ok := by
  unfold checkAddrOut at h
  dsimp only at h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    obtain ⟨ctors, np, dp, wp, rp, hc, re, rw, rr⟩ := h
    obtain ⟨e, he, hk, ha⟩ := ctor_of_check hc
    exact ⟨e, ⟨D, .enum 9350, .data 0, .data 4, ok, digest, hd, np, dp, wp, rp,
      by simp [ctors], he, hk, ha, re, rw, rr⟩, rfl⟩

def addrSpec (P : Program) (sNm : String) : StageBSpec :=
  ⟨funName 17, [sNm], .readAddr32 (some
    ⟨dataName 16, ctorName P co, boolKind P, .digestStruct ⟨dataName 0, ctorName P cd⟩⟩)⟩

def checkAddr32 (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  match P.fun? 17 with
  | none => false
  | some fd =>
    checkBigSlotBridge P cert plan [4, 0, 16] 17 &&
    checkBytes P cert && checkDigest P cert && checkBool P cert && checkAddrOut P cert &&
    fd.params.map Prod.fst == [0] && funParamReps P cert 17 fd == [.data 4] &&
    funRetRep P cert 17 == .data 16 &&
    Driver.firCodeEq fd.body (StreamAddrCalls.code cn cc cf ct cw cd co)

theorem addr32_of_check (sNm : String) (h : checkAddr32 P cert plan = true) :
    Codec P cert plan F (bytes P) 17 (addrSpec P sNm) := by
  unfold checkAddr32 at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨slots, hb, hd, ho, hout, ps, rp, rr, body⟩ := h
    obtain ⟨en, ec, ⟨lb⟩⟩ := bytes_of_check hb
    obtain ⟨ew, ⟨dw⟩⟩ := digest_of_check hd
    obtain ⟨hp, ok, wrap, hm⟩ := bool_of_check (F := F) ho
    obtain ⟨eo, lr, hl⟩ := addrOut_of_check hout dw ok
    have hparams : ∃ r, fd.params = [(0, r)] := by
      cases e : fd.params with
      | nil => simp [e] at ps
      | cons a as =>
        rcases a with ⟨v, r⟩
        simp [e] at ps
        exact ⟨r, by rw [ps.1, ps.2]⟩
    obtain ⟨r, hr⟩ := hparams
    rw [← hl] at wrap hm
    refine Codec.readAddr32 (cWord := cw) (dd := ⟨dataName 0, ctorName P cd⟩)
      (bigSlotBridge_of_check slots) lb lr rfl rfl rfl rfl rfl rfl rfl rfl wrap ?_ rr
      hp lb.hKeyNe rfl rfl rfl rfl hf hr (Driver.firCodeEq_eq body) hm
    intro f eq
    cases Option.some.inj (hf.symm.trans eq)
    exact rp

/-- info: 'IxCC.AiurBackend.StreamBindings.CodecCheck.addr32_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addr32_of_check

end IxCC.AiurBackend.StreamBindings.CodecCheck
