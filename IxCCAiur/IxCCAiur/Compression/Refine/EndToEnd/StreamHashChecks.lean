import IxCCAiur.Compression.Refine.EndToEnd.StreamHashWords
import IxCCAiur.Compression.Refine.EndToEnd.StreamSlotCheck
import IxCCAiur.Driver

/-! # Checking the linked Stage A hash binding

The functions, constructor declarations, shapes and BigNat plan are all
read from the same linked input. A candidate supplies lookup indices and
template parameters only. The checks reconstruct the hypotheses consumed
by `StreamHashWords.Binding.sound`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamHashWords

open IxCC.Fir (Program FunId CtorInfo Code)
open IxCC.Fir.Shape (ShapeCert)
open TypedRep BigNatLower
open CodecBytesBoundSound CertifiedBindings23Concrete StreamElimBridge
open Lower (ctorNameOf)
open StreamBlake

variable {F : Type} [Field F] [DecidableEq F]
variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {g : FunId}

def checkBoolPins (P : Program) (f t : CtorInfo) : Bool :=
  decide (P.known.boolFalse = some f.key ∧ P.known.boolTrue = some t.key ∧
    P.ctorInfo? f.key = some f ∧ P.ctorInfo? t.key = some t ∧ f.key ≠ t.key ∧
    f.arity = 0 ∧ t.arity = 0)

theorem checkBoolPins_sound {f t : CtorInfo} (h : checkBoolPins P f t = true) :
    FirBoolPins P f t := by
  obtain ⟨a, b, c, d, e, i, j⟩ := of_decide_eq_true h
  exact ⟨a, b, c, d, e, i, j⟩

def checkPins (P : Program) (l : Layout) : Bool :=
  checkBoolPins P l.cf l.ct &&
  decide (l.cn.key ≠ l.cc.key ∧ l.sn.key ≠ l.sc.key ∧ l.cn.arity = 0 ∧
    l.sn.arity = 0 ∧ l.sc.arity = 2 ∧ l.cd.arity = 8 ∧ l.cb.arity = 16 ∧
    l.cw.arity = 3 ∧ P.known.natSucc = some l.u ∧ l.z ≠ l.u)

theorem checkPins_sound {l : Layout} (h : checkPins P l = true) : Pins P l := by
  simp only [checkPins, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h, a, b, c, d, e, f, i, j, k, m⟩ := h
  exact ⟨checkBoolPins_sound h, a, b, c, d, e, f, i, j, k, m⟩

def checkBody (P : Program) (g : FunId) (ps : List Nat) (body : Code) : Bool :=
  match P.fun? g with
  | none => false
  | some fd => fd.params.map Prod.fst == ps && Driver.firCodeEq fd.body body

theorem checkBody_sound {ps : List Nat} {body : Code}
    (h : checkBody P g ps body = true) : Body P g ps body := by
  unfold checkBody at h
  split at h
  · contradiction
  · rename_i fd hfd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fd, hfd, h.1, Driver.firCodeEq_eq h.2⟩

def checkImplementation (P : Program) (g : FunId) (l : Layout) (round : FunId) : Bool :=
  l.hash == g && checkPins P l &&
  ((checkBody P l.take [0] (wordCode l) && checkBody P l.loop [0,1,2,3,4,5] (loopCode l)) ||
    checkBody P l.loop [0,1,2,3,4,5] (loopCodeInline l)) &&
  checkBody P l.merge [0,1,2] (mergeCode l) &&
  checkBody P l.finish [0,1,2] (finalizeCode l) &&
  checkBody P l.hash [0] (hashCode l) &&
  checkBody P l.comp [0,1,2,3,4] (compressCode l.cd l.cb round) &&
  checkBody P round [0,1] (roundCode l.cb)

theorem checkImplementation_sound {l : Layout} {round : FunId}
    (h : checkImplementation P g l round = true) :
    Implementation P g l.cn l.cc l.cd := by
  simp only [checkImplementation, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hg, hp⟩, htl⟩, hm⟩, hf⟩, hh⟩, hc⟩, hr⟩ := h
  have pins := checkPins_sound hp
  have hloop : (Body P l.take [0] (wordCode l) ∧ Body P l.loop [0,1,2,3,4,5] (loopCode l)) ∨
      Body P l.loop [0,1,2,3,4,5] (loopCodeInline l) := by
    rcases htl with ⟨ht, hl⟩ | hl
    · exact Or.inl ⟨checkBody_sound ht, checkBody_sound hl⟩
    · exact Or.inr (checkBody_sound hl)
  have he : Entry P g l.cn l.cc l.cd l.comp l.cb :=
    ⟨l, hg, rfl, rfl, rfl, rfl, rfl, pins, hloop, checkBody_sound hm,
      checkBody_sound hf, checkBody_sound hh⟩
  obtain ⟨fd, hfd, hp, hb⟩ := checkBody_sound hc
  obtain ⟨fr, hfr, hq, hr⟩ := checkBody_sound hr
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at hp hq
  obtain ⟨⟨_, a⟩, _, r0, rfl, ⟨_, b⟩, _, r1, rfl, ⟨_, c⟩, _, r2, rfl,
    ⟨_, d⟩, _, r3, rfl, ⟨_, e⟩, _, r4, rfl, rfl⟩ := hp
  obtain ⟨⟨_, x⟩, _, s0, rfl, ⟨_, y⟩, _, s1, rfl, rfl⟩ := hq
  exact ⟨l.comp, l.cb, round, fd, fr, a, b, c, d, e, x, y, he, pins.cd, pins.cb, hfd,
    by simp [r0,r1,r2,r3,r4], hb, hfr, by simp [s0,s1], hr⟩

/-- Check the ordinary signature and discharge the BigNat heap bridge on
the closed set containing the byte list and digest. -/
def checkSlots (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (g : FunId)
    (dByte dOut : Nat) : Bool :=
  match P.fun? g with
  | none => false
  | some fd =>
    BoundLink.funParamReps P cert g fd == [.data dByte] &&
    BoundLink.funRetRep P cert g == .data dOut &&
    StreamBindings.checkBigSlotBridge P cert plan [dByte, dOut] g

omit [DecidableEq F] in
theorem checkSlots_sound {dByte dOut : Nat}
    (h : checkSlots P cert plan g dByte dOut = true) :
    BigSlotBridge (F := F) P cert plan g ∧
    (∀ fd, P.fun? g = some fd → BoundLink.funParamReps P cert g fd = [.data dByte]) ∧
    BoundLink.funRetRep P cert g = .data dOut := by
  unfold checkSlots at h
  split at h
  · contradiction
  rename_i fd hf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨StreamBindings.bigSlotBridge_of_check h.2, ?_, h.1.2⟩
  intro f he
  have := Option.some.inj (hf.symm.trans he)
  subst f
  exact h.1.1

structure Candidate where
  layout : Layout
  round : FunId
  dByte : Nat
  dOut : Nat
  idxNil : Nat
  idxCons : Nat
  idxOut : Nat
  bound : Nat

private def ctor (id tag arity : Nat) : CtorInfo :=
  ⟨.src id, tag, arity, 0, List.replicate arity .shared⟩

/-- Concrete lookup data for the linked stream preset. These numbers are
untrusted arguments. `check` re-reads the constructors, calls and layouts
from the given program and shape certificate. -/
def pinned : Candidate :=
  { layout := ⟨ctor 2846 0 0, ctor 2847 1 2, ctor 9838 0 0, ctor 9839 1 0,
      ctor 477 0 0, ctor 478 1 2, ctor 5429 0 8, ctor 8867 0 16,
      ctor 8986 0 3, .src 3248, .src 3249, 13, 75, 0, 190, 191, 345, 189⟩
    round := 346, dByte := 4, dOut := 0, idxNil := 14, idxCons := 21,
    idxOut := 0, bound := Lower.natLimit }

def byteDesc (c : Candidate) : WitnessIO.DataByteListDesc :=
  { enumName := dataName c.dByte, nilCtor := ctorNameOf c.idxNil c.layout.cn.key
    consCtor := ctorNameOf c.idxCons c.layout.cc.key }

def digestDesc (c : Candidate) : WitnessIO.DigestWordsDesc :=
  { enumName := dataName c.dOut, mkCtor := ctorNameOf c.idxOut c.layout.cd.key }

private def checkHead : Rep → Bool
  | .w8 => true
  | .nat b => decide (256 ≤ b)
  | _ => false

private theorem checkHead_sound {r : Rep} (h : checkHead r = true) :
    r = .w8 ∨ ∃ b, 256 ≤ b ∧ r = .nat b := by
  cases r <;> simp_all [checkHead]

/-- Fetch both the constructor-table entries and the shape certificate.
Only a two-constructor byte list is accepted. -/
def checkInput (P : Program) (cert : ShapeCert) (c : Candidate) : Bool :=
  match cert.data? c.dByte, P.ctors[c.idxNil]?, P.ctors[c.idxCons]? with
  | some D, some en, some ec =>
    match D.ctors with
    | [(kn, []), (kc, [s,t])] =>
      let feat := scanFeatures P
      decide (kn = c.layout.cn.key ∧ kc = c.layout.cc.key ∧ kn ≠ kc ∧
        ctorNameOf c.idxNil kn ≠ ctorNameOf c.idxCons kc ∧
        en.key = kn ∧ ec.key = kc ∧ en.arity = 0 ∧ ec.arity = 2) &&
      !dataIsPtr P cert feat c.dByte &&
      dataFieldNeedsPtr P cert feat c.dByte (.data c.dByte) &&
      checkHead (repOf P cert feat s) && repOf P cert feat t == .data c.dByte
    | _ => false
  | _, _, _ => false

theorem checkInput_sound {c : Candidate} (h : checkInput P cert c = true) :
    ∃ en ec, Nonempty (DataByteListLayout P cert c.dByte c.layout.cn c.layout.cc
      c.idxNil c.idxCons en ec) := by
  unfold checkInput at h
  split at h
  · rename_i D en ec hd hn hc
    split at h
    · rename_i kn kc s t he
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl,rfl,ne,names,enKey,ecKey,enAr,ecAr⟩, noPtr⟩, ptr⟩, hh⟩, ht⟩ := h
      refine ⟨en, ec, ⟨D, s, t, hd, noPtr, ptr, ?_, ?_, ?_, ne, names, hn, hc,
        enKey, ecKey, enAr, ecAr, checkHead_sound hh, ht⟩⟩
      · simp [he]
      · simp [he]
      · intro k fl
        simp [he]
    · contradiction
  · contradiction

/-- Check the single digest constructor and all eight field representations. -/
def checkOutput (P : Program) (cert : ShapeCert) (c : Candidate) : Bool :=
  match cert.data? c.dOut, P.ctors[c.idxOut]? with
  | some D, some e =>
    match D.ctors with
    | [(key, fl)] =>
      decide (key = c.layout.cd.key ∧ e.key = key ∧ e.arity = 8 ∧ fl.length = 8 ∧
        Aiur.Library.U32.base ≤ c.bound) &&
      fl.all fun sh => repOf P cert (scanFeatures P) sh == .nat c.bound
    | _ => false
  | _, _ => false

theorem checkOutput_sound {c : Candidate} (h : checkOutput P cert c = true) :
    ∃ e, Nonempty (BoundLink.DigestWordsLayout P cert c.dOut c.layout.cd c.idxOut e c.bound) := by
  unfold checkOutput at h
  split at h
  · rename_i D e hd he
    split at h
    · rename_i key fl hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hk, ar, len, hb⟩, hr⟩ := h
      exact ⟨e, ⟨D, fl, hd, by simp [hc], he, hk, ar, len, hr, hb⟩⟩
    · contradiction
  · contradiction

/-- Full hash-binding check. Descriptor and name equality connect the FIR
signature to the actual Stage A substitution. -/
def check (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (d : WitnessIO.DataByteListDesc) (spec : F13StageASpec) (g : FunId) (c : Candidate) : Bool :=
  decide (Lower.funName g = spec.fnName ∧ byteDesc c = d ∧ spec.dOut = digestDesc c) &&
  !dataIsPtr P cert (scanFeatures P) c.dOut &&
  checkInput P cert c && checkOutput P cert c &&
  checkSlots P cert plan g c.dByte c.dOut && checkImplementation P g c.layout c.round

theorem check_components {d : WitnessIO.DataByteListDesc} {spec : F13StageASpec} {c : Candidate}
    (h : check P cert plan d spec g c = true) :
    Lower.funName g = spec.fnName ∧
      ∃ b : Binding P cert plan F d spec g,
        b.cNil = c.layout.cn ∧ b.cCons = c.layout.cc ∧ b.cOut = c.layout.cd := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hg, hd, ho⟩, hbox⟩, hi⟩, he⟩, hs⟩, hb⟩ := h
  obtain ⟨en, ec, ⟨input⟩⟩ := checkInput_sound hi
  obtain ⟨e, ⟨output⟩⟩ := checkOutput_sound he
  obtain ⟨slots, params, ret⟩ := checkSlots_sound (F := F) hs
  exact ⟨hg, ⟨{
    dByte := c.dByte, idxNil := c.idxNil, idxCons := c.idxCons
    cNil := c.layout.cn, cCons := c.layout.cc, eNil := en, eCons := ec
    dOut := c.dOut, idx := c.idxOut, b := c.bound, cOut := c.layout.cd, entry := e
    input, output, inputDesc := hd, outputDesc := ho, slots, unboxed := hbox, params, ret
    implementation := checkImplementation_sound hb
  }, rfl, rfl, rfl⟩⟩

theorem check_sound {d : WitnessIO.DataByteListDesc} {spec : F13StageASpec} {c : Candidate}
    (h : check P cert plan d spec g c = true) :
    Lower.funName g = spec.fnName ∧ Nonempty (Binding P cert plan F d spec g) := by
  obtain ⟨hg, b, _⟩ := check_components (F := F) h
  exact ⟨hg, ⟨b⟩⟩


open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Lower (Fn qualified funName)
open TypedLower (LoweredProgram)
open StreamElimStageB StreamElimStageBBridge CertifiedBindings23

/-- Specialize the semantic theorem to the executable gate. The only
remaining conditions are the environment checks and clock guards shared
with the other binding proofs. -/
theorem checked_sound
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {g : FunId}
    {skip : List String} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : WitnessIO.DataByteListDesc} {boundNames closed extSet subNames : List String}
    {retCert : List (String × RetSafety)} {spec : F13StageASpec} {stageBSpecs : List StageBSpec}
    {slope slack maxDepth : Nat}
    {c : Candidate} (h : check P cert plan d spec g c = true)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3 : Blake3Spec.checkBlake3World s = true)
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames retCert (some spec) stageBSpecs = true)
    (hs : 63 ≤ slope) (ht : 73 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundSoundRelativeBelow P cert plan
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames (some spec) stageBSpecs)
      g (qualified (funName g)) slope slack maxDepth := by
  obtain ⟨hname, ⟨binding⟩⟩ := check_sound (F := F) h
  exact binding.sound fc hlib hb3 hStageAB hname hs ht hmax

/-- info: 'IxCC.AiurBackend.StreamHashWords.checked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_sound

end IxCC.AiurBackend.StreamHashWords
