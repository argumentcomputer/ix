import IxCCAiur.Compression.Refine.EndToEnd.StreamBlakeLoop
import IxCCAiur.Compression.Refine.EndToEnd.StreamBlakeRound
import IxCCAiur.Compression.Refine.EndToEnd.StreamBlakeCompress
import IxCCAiur.StreamElimStageBBridge
import IxCCAiur.CertifiedBindings23Concrete

/-! # The Stage A BLAKE3 binding in the combined virtual world

The combined stream transformation installs its own byte-list reader and
`hash_words` body. Derive both function contracts and the library contracts
from that world, retaining only the representation and FIR implementation
obligations of the actual linked function.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamHashWords

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program FunId CtorInfo Val)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn qualified funName ctorNameOf)
open TypedRep (dataName dataIsPtr scanFeatures)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open CodecBytesBoundSound StreamElimBridge StreamElimStageB StreamElimStageBBridge
open CertifiedBindings23 CertifiedBindings23Concrete
open IxCCAiur.IxVM.Blake3Linear
open IxCCAiur.IxVM.Wire (byteListOfUInt8List byteListLen)
open private IxCCAiur.IxVM.Blake3Linear.hashBlockFastFirDepth_bound from IxCCAiur.IxVM.Blake3Linear
open private CertifiedBindings23.byteListLen_ofUInt8List from IxCCAiur.CertifiedBindings23

variable {F : Type} [Field F] [DecidableEq F]

/-- The general world template quantifies its FIR simulation over all depths,
even above the cutover cap. Account for the trailing byte loop after the block
fuel is exhausted. The pinned slope permits a full tick per byte. -/
theorem firDepth_native {bytes : List UInt8} {depth slope slack : Nat}
    (hNat : Blake3.Pure.NativeInput bytes) (hlen : bytes.length ≤ 64 * (depth + 1))
    (hs : 63 ≤ slope) (ht : 73 ≤ slack) :
    blake3LinearByteListWordsFirDepth (byteListOfUInt8List bytes) ≤
      (slope + 1) * (depth + 1) + slack := by
  have hpop : ∀ k, k ≤ byteListLen (byteListOfUInt8List bytes) → popcount (0 + k) ≤ 64 := by
    rw [CertifiedBindings23.byteListLen_ofUInt8List]
    intro k hk
    rw [Nat.zero_add]
    exact popcount_le_of_lt_pow 64 k (lt_of_le_of_lt hk hNat)
  have hb := IxCCAiur.IxVM.Blake3Linear.hashBlockFastFirDepth_bound 64 linearBlockFuel
    (byteListOfUInt8List bytes) 0 0 0 (by decide) hpop
  rw [CertifiedBindings23.byteListLen_ofUInt8List] at hb
  have hmul : 64 * (depth + 1) ≤ (slope + 1) * (depth + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold blake3LinearByteListWordsFirDepth
  split at hb <;> omega

omit [DecidableEq F] in
theorem reader (w : World F) (lpOrig : LoweredProgram) (d : WitnessIO.DataByteListDesc)
    (boundNames : List String) (spec : F13StageASpec) (stageBSpecs : List StageBSpec) :
    Gadgets.WorldHasFn (virtualOrigWorldAB w lpOrig d boundNames (some spec) stageBSpecs)
      (qualified (virtualToStream64Name d)) ["xs"] (virtualToStream64Body d) := by
  intro args types locals expr hprep
  simp only [virtualOrigWorldAB, beq_self_eq_true, ↓reduceIte] at hprep
  split at hprep
  · cases hprep
    exact ⟨rfl, rfl, rfl, rfl⟩
  · contradiction

/-- The entry point, compressor, and round must resolve in the same linked
program. This evidence concerns instructions, argument lists and layouts. -/
def Implementation (P : Program) (g : FunId) (cn cc cd : CtorInfo) : Prop :=
  ∃ compressor cb round fd fr r0 r1 r2 r3 r4 s0 s1,
    StreamBlake.Entry P g cn cc cd compressor cb ∧ cd.arity = 8 ∧ cb.arity = 16 ∧
    P.fun? compressor = some fd ∧
    fd.params = [(0, r0), (1, r1), (2, r2), (3, r3), (4, r4)] ∧
    fd.body = StreamBlake.compressCode cd cb round ∧
    P.fun? round = some fr ∧ fr.params = [(0, s0), (1, s1)] ∧
    fr.body = StreamBlake.roundCode cb

theorem Implementation.run {P : Program} {g : FunId} {cn cc cd : CtorInfo}
    (impl : Implementation P g cn cc cd)
    (v : Val) (bytes : List UInt8) (hfb : FirByteListVal cn.key cc.key bytes v)
    (hnat : Blake3.Pure.NativeInput bytes) (hlen : bytes.length < 64 * linearBlockFuel) :
    IxCC.Fir.run P (blake3LinearByteListWordsFirDepth (byteListOfUInt8List bytes)) g [v] =
      .ok (BoundLink.firDigestWords cd
        (cvOfDigestWords (blake3LinearByteListWords (byteListOfUInt8List bytes)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, entry, hd, hb, hf, hp, hc, hfr, hpr, hr⟩ := impl
  have round := StreamBlake.round_of_body hfr hpr hr hb
  have comp := StreamBlake.compress hd hb round hf hp hc
  exact entry.run comp v bytes hfb hnat hlen


/-- FIR layouts and code identities for the linked hash. -/
structure Binding (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (F : Type)
    [Field F] [DecidableEq F] (d : WitnessIO.DataByteListDesc) (spec : F13StageASpec)
    (g : FunId) where
  dByte : Nat
  idxNil : Nat
  idxCons : Nat
  cNil : CtorInfo
  cCons : CtorInfo
  eNil : IxCC.Lam.CtorInfo
  eCons : IxCC.Lam.CtorInfo
  dOut : Nat
  idx : Nat
  b : Nat
  cOut : CtorInfo
  entry : IxCC.Lam.CtorInfo
  input : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons
  output : BoundLink.DigestWordsLayout P cert dOut cOut idx entry b
  inputDesc : input.toWitnessDesc = d
  outputDesc : spec.dOut = { enumName := dataName dOut, mkCtor := ctorNameOf idx cOut.key }
  slots : BigSlotBridge (F := F) P cert plan g
  unboxed : dataIsPtr P cert (scanFeatures P) dOut = false
  params : ∀ fd, P.fun? g = some fd → BoundLink.funParamReps P cert g fd = [.data dByte]
  ret : BoundLink.funRetRep P cert g = .data dOut
  implementation : Implementation P g cNil cCons cOut

theorem Binding.sound
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {g : FunId}
    {skip : List String} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : WitnessIO.DataByteListDesc} {boundNames closed extSet subNames : List String}
    {retCert : List (String × RetSafety)} {spec : F13StageASpec} {stageBSpecs : List StageBSpec}
    {slope slack maxDepth : Nat}
    (B : Binding P cert plan F d spec g)
    (fc : TypedGadgets.FieldCompatible64 F)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3 : Blake3Spec.checkBlake3World s = true)
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames retCert (some spec) stageBSpecs = true)
    (hname : funName g = spec.fnName)
    (hs : 63 ≤ slope) (ht : 73 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundSoundRelativeBelow P cert plan
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames (some spec) stageBSpecs)
      g (qualified (funName g)) slope slack maxDepth := by
  unfold checkStreamElimStageABBridge at hStageAB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hStageAB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSub⟩, _⟩, h13⟩, _⟩, hU8⟩, hSkip⟩, _⟩, _⟩, _⟩ := hStageAB
  have hne : spec.fnName ≠ virtualToStream64Name d := by
    have hc := h13.1
    unfold checkF13StageA at hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    exact hc.1.1.1.1.1.1.2
  have lib := Blake3Spec.blake3LibraryWorld_of_check hb3
  have vlib := blake3LibraryWorld_virtualOrigWorldAB hlib hSub lib
  have u8 := u8FromFieldSpec_virtualOrigWorldAB hSkip hU8 hlib hSub lib
  let sIn := StreamElimBridge.StreamInBridge.ofToStream64 fc.toFieldCompatible u8 B.input
    (by rw [B.inputDesc]; exact reader _ _ _ _ _ _)
  refine blake3_hash_words_certified_bigBoundSoundRelativeBelow_world (argNm := spec.argNm)
    (show maxDepth ≤ 2 ^ 57 by unfold Lower.natLimit at hmax; omega) vlib (Blake3Spec.Blake3Contracts.ofLibraryWorld fc.toU32Compatible vlib)
    B.slots sIn B.output B.unboxed ?_ B.params B.ret ?_
  · have hw := virtualOrigWorldAB_hasFn_f13
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) lpOrig d boundNames spec
      stageBSpecs hne
    unfold virtualF13Body at hw
    rw [B.outputDesc] at hw
    rw [hname]
    simp only [sIn, StreamElimBridge.StreamInBridge.ofToStream64, B.inputDesc]
    exact hw
  · intro depth v bytes hfb hd hlen hnat _
    refine ⟨_, firDepth_native (depth := depth) hnat (by omega) hs ht, ?_⟩
    have hr := B.implementation.run v bytes hfb hnat (by unfold linearBlockFuel; unfold Lower.natLimit at hmax; omega)
    rw [blake3LinearByteListWords_eq_hashModel bytes hnat] at hr
    change IxCC.Fir.run P _ g _ = .ok (BoundLink.firDigestWords B.cOut
      (cvOfDigestWords (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV
        (Aiur.Library.Blake3.hashModel bytes)))) at hr
    rw [cvOfDigestWords_digestWordsOfCV] at hr
    exact hr

/-- info: 'IxCC.AiurBackend.StreamHashWords.Binding.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binding.sound

end IxCC.AiurBackend.StreamHashWords
