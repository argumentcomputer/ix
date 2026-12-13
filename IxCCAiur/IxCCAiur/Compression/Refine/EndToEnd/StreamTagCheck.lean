import IxCCAiur.Compression.Refine.EndToEnd.StreamSliceCheck

/-! The three tag readers share the wide decoder, word helper, and output
layout. Only the four-bit reader also calls the division helper. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.CodecCheck

open IxCC.Fir (Program FunId Code)
open IxCC.Fir.Shape (ShapeCert)
open Lower (funName natLimit)
open TypedRep (scanFeatures repOf dataName)
open BigNatLower (BigNatPlan)
open BoundLink (funParamReps funRetRep)
open CodecBytesBoundSound StreamElimStageB
open ScalarEncoder (index)

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
variable {F : Type} [Field F] [DecidableEq F]

def tagOut := ctor 7781 0 5
def tagPair := ctor 2928 0 2
def tagLayout : StreamTagCalls.Layout := ⟨cn, cc, cf, ct, tagOut⟩

def tagDesc (P : Program) : StageBTagDesc :=
  ⟨dataName 32, ctorName P tagOut, true, boolKind P, true⟩

def checkTagOut (P : Program) (cert : ShapeCert) : Bool :=
  checkSliceResult P cert 32 tagOut [.nat, .nat, .nat, .data 4] &&
  repOf P cert (scanFeatures P) .nat == .nat natLimit

theorem tagOut_of_check (h : checkTagOut P cert = true)
    (ok : BoolOutLayout P cert (.enum 9350)) :
    ∃ e, ∃ L : ParseTagNLayout P cert 32 tagOut (index P tagOut) e
      true true (.enum 9350) natLimit (.data 4), L.okL = ok := by
  simp only [checkTagOut, checkSliceResult, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h, rn⟩ := h
  split at h
  · contradiction
  · next D hd =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
    obtain ⟨cs, np, rp, hc, re, rr⟩ := h
    obtain ⟨e, he, hk, ha⟩ := ctor_of_check hc
    refine ⟨e, ⟨D, [.enum 9350, .nat, .nat, .nat, .data 4], ok, hd, np,
      by simp [cs], he, hk, ha, rp, by decide, ?_⟩, rfl⟩
    exact ⟨.enum 9350, .nat, .nat, .nat, .data 4, rfl, re, rn, rn, rn, rr⟩

def checkWide (P : Program) : Bool :=
  checkHelper P 121 [0,1,2,3,4,5,6] (StreamTagCalls.wideCode tagLayout cw 277) &&
  checkHelper P 277 [0,1] (StreamTagWord.code cn cc cf ct cw)

theorem wide_of_check (h : checkWide P = true) :
    StreamTagCalls.WideBody P 121 tagLayout cw := by
  simp only [checkWide, Bool.and_eq_true] at h
  obtain ⟨fd, hf, ps, he⟩ := helper_of_check h.1
  obtain ⟨fw, hfw, pws, hew⟩ := helper_of_check h.2
  obtain ⟨s0, s1, hw⟩ := paramsTwo pws
  obtain ⟨r0, _, h0, ps⟩ := paramsCons ps
  obtain ⟨r1, _, h1, ps⟩ := paramsCons ps
  obtain ⟨r2, _, h2, ps⟩ := paramsCons ps
  obtain ⟨r3, _, h3, ps⟩ := paramsCons ps
  obtain ⟨r4, _, h4, ps⟩ := paramsCons ps
  obtain ⟨r5, _, h5, ps⟩ := paramsCons ps
  obtain ⟨r6, _, h6, ps⟩ := paramsCons ps
  exact ⟨fd, 277, fw, r0, r1, r2, r3, r4, r5, r6, s0, s1, hf,
    by rw [h0, h1, h2, h3, h4, h5, h6, List.map_eq_nil_iff.mp ps], he, hfw, hw, hew⟩

def checkTagDiv (P : Program) : Bool :=
  checkHelper P 120 [0] (StreamTagCalls.divCode tagPair)

theorem div_of_check (h : checkTagDiv P = true) :
    StreamTagCalls.DivBody P 120 tagPair := by
  obtain ⟨fd, hf, ps, he⟩ := helper_of_check h
  obtain ⟨r, _, hr, ps⟩ := paramsCons ps
  exact ⟨fd, r, rfl, hf, by rw [hr, List.map_eq_nil_iff.mp ps], he⟩

inductive TagKind where
  | tag0
  | tag2
  | tag4

def TagKind.id : TagKind → FunId
  | .tag0 => 115
  | .tag2 => 485
  | .tag4 => 50

def TagKind.body : TagKind → Code
  | .tag0 => StreamTagCalls.code0 tagLayout 121
  | .tag2 => StreamTagCalls.code2 tagLayout 121
  | .tag4 => StreamTagCalls.code4 tagLayout 121 120 tagPair

def TagKind.op (P : Program) : TagKind → StageBOpKind
  | .tag0 => .readTag0 (some (tagDesc P))
  | .tag2 => .readTag2 (some (tagDesc P))
  | .tag4 => .readTag4 (some (tagDesc P))

def TagKind.spec (k : TagKind) (P : Program) (sNm : String) : StageBSpec :=
  ⟨funName k.id, [sNm], k.op P⟩

def TagKind.check (k : TagKind) (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  match P.fun? k.id with
  | none => false
  | some fd =>
    checkBigSlotBridge P cert plan [4, 32] k.id &&
    checkBytes P cert && checkBool P cert && checkTagOut P cert &&
    fd.params.map Prod.fst == [0] && funParamReps P cert k.id fd == [.data 4] &&
    funRetRep P cert k.id == .data 32 && checkWide P &&
    Driver.firCodeEq fd.body k.body && (match k with | .tag4 => checkTagDiv P | _ => true)

theorem TagKind.of_check {k : TagKind} (sNm : String) (h : k.check P cert plan = true) :
    Codec P cert plan F (bytes P) k.id (k.spec P sNm) := by
  unfold TagKind.check at h
  split at h
  · contradiction
  · next fd hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨slots, hb, ho, hout, ps, rp, rr, wide, body, hdiv⟩ := h
    obtain ⟨en, ec, ⟨lb⟩⟩ := bytes_of_check hb
    obtain ⟨hp, ok, wrap, hm⟩ := bool_of_check (F := F) ho
    obtain ⟨eo, lr, hl⟩ := tagOut_of_check hout ok
    obtain ⟨r, _, hr, ps⟩ := paramsCons ps
    rw [List.map_eq_nil_iff.mp ps] at hr
    rw [← hl] at wrap hm
    have hparams : ∀ f, P.fun? k.id = some f → funParamReps P cert k.id f = [.data 4] := by
      intro f eq
      cases Option.some.inj (hf.symm.trans eq)
      exact rp
    have pins : StreamTagCalls.Pins P tagLayout := ⟨hp, lb.hKeyNe, rfl, rfl⟩
    have slot := bigSlotBridge_of_check (F := F) slots
    have hw := wide_of_check wide
    have code := Driver.firCodeEq_eq body
    cases k with
    | tag0 =>
      exact Codec.readTag0 (td := tagDesc P) (sNm := sNm) slot lb lr
        rfl rfl rfl rfl rfl wrap hparams rr pins rfl rfl hw ⟨rfl, rfl⟩ hf hr code hm
    | tag2 =>
      exact Codec.readTag2 (td := tagDesc P) (sNm := sNm) slot lb lr
        rfl rfl rfl rfl rfl rfl wrap hparams rr pins rfl rfl hw ⟨rfl, rfl⟩ hf hr code hm
    | tag4 =>
      exact Codec.readTag4 (td := tagDesc P) (sNm := sNm) slot lb lr
        rfl rfl rfl rfl rfl rfl wrap hparams rr pins rfl rfl hw ⟨rfl, rfl⟩ hf hr
        ⟨120, tagPair, div_of_check hdiv, code⟩ hm

def tag0Spec := TagKind.tag0.spec
def checkTag0 := TagKind.tag0.check

theorem tag0_of_check (sNm : String) (h : checkTag0 P cert plan = true) :
    Codec P cert plan F (bytes P) 115 (tag0Spec P sNm) :=
  TagKind.of_check (k := .tag0) sNm h

def tag2Spec := TagKind.tag2.spec
def checkTag2 := TagKind.tag2.check

theorem tag2_of_check (sNm : String) (h : checkTag2 P cert plan = true) :
    Codec P cert plan F (bytes P) 485 (tag2Spec P sNm) :=
  TagKind.of_check (k := .tag2) sNm h

def tag4Spec := TagKind.tag4.spec
def checkTag4 := TagKind.tag4.check

theorem tag4_of_check (sNm : String) (h : checkTag4 P cert plan = true) :
    Codec P cert plan F (bytes P) 50 (tag4Spec P sNm) :=
  TagKind.of_check (k := .tag4) sNm h

end IxCC.AiurBackend.StreamBindings.CodecCheck
