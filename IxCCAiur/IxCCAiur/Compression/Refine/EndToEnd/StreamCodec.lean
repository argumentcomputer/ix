import IxCCAiur.Compression.Refine.EndToEnd.StreamWriterCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamSliceCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamSlice
import IxCCAiur.Compression.Refine.EndToEnd.StreamTagCalls
import IxCCAiur.Compression.Refine.EndToEnd.StreamTagWide
import IxCCAiur.Compression.Refine.EndToEnd.StreamWrites

/-! # Stage B bindings for the combined virtual world

Derive the codec contracts and wrapper bodies from the checked transformation.
The implementation witnesses specify FIR code and representations. No parser
or serializer execution hypothesis is required.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open Lower (Fn funName qualified ctorNameOf)
open TypedRep (dataQName dataIsPtr scanFeatures)
open BoundLink (funParamReps funRetRep)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open WitnessIO (DataByteListDesc)
open CodecBytesBoundSound StreamElimBridge StreamElimStageB StreamElimStageBBridge
open CertifiedBindings23Concrete CertifiedBindingsCodecBytes

variable {F : Type} [Field F] [DecidableEq F]

inductive Codec (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (F : Type)
    [Field F] [DecidableEq F] (d : DataByteListDesc) (g : FunId) : StageBSpec → Prop where
  | digestToStream {dw : BytesPrimLink.DigestWordsDesc} {dNm : String}
    {dIn idxIn bIn dByte idxNil idxCons : Nat}
    {cIn cNil cCons : CtorInfo} {eIn eNil eCons : IxCC.Lam.CtorInfo}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dByte)
    {fd : Fun} {r0 : IxCC.Fir.Rep}
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeDigestToStream cIn cNil cCons ∨
      StreamWriterCalls.StreamBody P cIn cNil cCons fd.body) :
    Codec P cert plan F d g ⟨funName g, [dNm], .digestToStream dw⟩
  | prependDigest {dw : BytesPrimLink.DigestWordsDesc} {dNm tNm : String}
    {dIn idxIn bIn dByte idxNil idxCons : Nat}
    {cIn cNil cCons : CtorInfo} {eIn eNil eCons : IxCC.Lam.CtorInfo}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hNeDT : dNm ≠ tNm)
    (hNotSbT : strHasPrefix "_sb_" tNm = false)
    (hNotBpT : strHasPrefix "_bp_" tNm = false)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dByte])
    (hRet : funRetRep P cert g = .data dByte)
    {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodePrependDigest cIn cCons ∨
      StreamWriterCalls.PrependBody P cIn cCons fd.body) :
    Codec P cert plan F d g ⟨funName g, [dNm, tNm], .prependDigest dw⟩
  | writeU32Le {wNm tNm : String}
    {bW dByte idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hNeWT : wNm ≠ tNm)
    (hNotSbT : strHasPrefix "_sb_" tNm = false)
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, .data dByte])
    (hRet : funRetRep P cert g = .data dByte)
    {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeWriteU32Le cCons ∨
      fd.body = StreamWriterCalls.wordCode cCons) :
    Codec P cert plan F d g ⟨funName g, [wNm, tNm], .writeU32Le⟩
  | readTag0 {td : StageBTagDesc} {sNm : String}
    {dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    {fd : Fun} {r0 : IxCC.Fir.Rep}
    {cFalse cTrue cw : CtorInfo} {wideId : FunId}
    (hp : StreamTagCalls.Pins P ⟨cNil,cCons,cFalse,cTrue,cOut⟩)
    (hc : cCons.arity = 2) (hw : cw.arity = 3)
    (hwide : StreamTagCalls.WideBody P wideId ⟨cNil,cCons,cFalse,cTrue,cOut⟩ cw)
    (hflags : td.hasFlag = true ∧ td.splitTagToU32 = true)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = StreamTagCalls.code0 ⟨cNil,cCons,cFalse,cTrue,cOut⟩ wideId)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue false) :
    Codec P cert plan F d g ⟨funName g, [sNm], .readTag0 (some td)⟩
  | readTag2 {td : StageBTagDesc} {sNm : String}
    {dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hHasFl : td.hasFlag = true)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    {fd : Fun} {r0 : IxCC.Fir.Rep}
    {cFalse cTrue cw : CtorInfo} {wideId : FunId}
    (hp : StreamTagCalls.Pins P ⟨cNil,cCons,cFalse,cTrue,cOut⟩)
    (hc : cCons.arity = 2) (hw : cw.arity = 3)
    (hwide : StreamTagCalls.WideBody P wideId ⟨cNil,cCons,cFalse,cTrue,cOut⟩ cw)
    (hflags : td.hasFlag = true ∧ td.splitTagToU32 = true)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = StreamTagCalls.code2 ⟨cNil,cCons,cFalse,cTrue,cOut⟩ wideId)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue false) :
    Codec P cert plan F d g ⟨funName g, [sNm], .readTag2 (some td)⟩
  | readTag4 {td : StageBTagDesc} {sNm : String}
    {dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hHasFl : td.hasFlag = true)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    {fd : Fun} {r0 : IxCC.Fir.Rep}
    {cFalse cTrue cw : CtorInfo} {wideId : FunId}
    (hp : StreamTagCalls.Pins P ⟨cNil,cCons,cFalse,cTrue,cOut⟩)
    (hc : cCons.arity = 2) (hw : cw.arity = 3)
    (hwide : StreamTagCalls.WideBody P wideId ⟨cNil,cCons,cFalse,cTrue,cOut⟩ cw)
    (hflags : td.hasFlag = true ∧ td.splitTagToU32 = true)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : ∃ div cp, StreamTagCalls.DivBody P div cp ∧
      fd.body = StreamTagCalls.code4 ⟨cNil,cCons,cFalse,cTrue,cOut⟩ wideId div cp)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue false) :
    Codec P cert plan F d g ⟨funName g, [sNm], .readTag4 (some td)⟩
  | readAddr32 {ad : StageBAddrDesc} {dd : CodecPrimLink.DigestWordsDesc}
    {sNm : String}
    {dByte idxNil idxCons dOut idx dWords idxW bW : Nat}
    {cNil cCons cOut cWords : CtorInfo} {eNil eCons entry eW : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW (.data dByte))
    (hWordsK : ad.wordsKind = .digestStruct dd)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified ad.enumName = dataQName dOut)
    (hctOut : ad.mkCtor = ctorNameOf idx cOut.key)
    (hqW : qualified dd.enumName = dataQName dWords)
    (hctW : dd.mkCtor = ctorNameOf idxW cWords.key)
    (hOkWrap : stageBWrapBoolF (F := F) ad.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    {fd : Fun} {r0 : IxCC.Fir.Rep}
    {cFalse cTrue cWord : CtorInfo}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hc : cCons.arity = 2) (hw : cWord.arity = 3)
    (hWordsAr : cWords.arity = 8) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = StreamAddrCalls.code cNil cCons cFalse cTrue cWord cWords cOut)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue false) :
    Codec P cert plan F d g ⟨funName g, [sNm], .readAddr32 (some ad)⟩
  | skipBytesN {sd : StageBSkipDesc} {nNm sNm : String}
    {bIn dByte idxNil idxCons dOut idx : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : SkipResLayout P cert dOut cOut idx entry rOk (.data dByte))
    (hNeNS : nNm ≠ sNm)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified sd.enumName = dataQName dOut)
    (hctOut : sd.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) sd.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, .data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeSkipBytesN cNil cCons cFalse cTrue cOut asFieldNat ∨
      (asFieldNat = false ∧ StreamSliceCalls.SkipBody P cNil cCons cFalse cTrue cOut fd.body))
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat) :
    Codec P cert plan F d g ⟨funName g, [nNm, sNm], .skipBytesN (some sd)⟩
  | readBytesSlice {bd : StageBBytesDesc} {nNm sNm : String}
    {bIn dByte idxNil idxCons dOut idx : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk (.data dByte) (.data dByte))
    (hNeNS : nNm ≠ sNm)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified bd.enumName = dataQName dOut)
    (hctOut : bd.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) bd.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, .data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeReadBytesSlice cNil cCons cFalse cTrue cOut asFieldNat ∨
      (asFieldNat = false ∧ StreamSliceCalls.SliceBody P cNil cCons cFalse cTrue cOut fd.body))
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat) :
    Codec P cert plan F d g ⟨funName g, [nNm, sNm], .readBytesSlice (some bd)⟩

set_option maxHeartbeats 2500000 in
theorem Codec.sound
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {g : FunId}
    {skip : List String} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {spec : F13StageASpec}
    {stageBSpecs : List StageBSpec} {sp : StageBSpec} {slope slack maxDepth : Nat}
    (B : Codec P cert plan F d g sp) (fc : Gadgets.FieldCompatible F)
    (facts : StageABVirtualWorldFacts s skip lpOrig fnsRun d boundNames (some spec) stageBSpecs)
    (mem : sp ∈ stageBSpecs) (hs : 15 ≤ slope) (ht : 3 ≤ slack) :
    BigBoundSoundRelativeBelow P cert plan
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames (some spec) stageBSpecs)
      g (qualified (funName g)) slope slack maxDepth := by
  have hSlack : 1 ≤ slack := by omega
  have wf := facts.hasStageB sp mem
  cases B with
  | @digestToStream dw dNm dIn idxIn bIn dByte idxNil idxCons cIn cNil cCons eIn eNil eCons hslots hIn hByte hqIn hboxIn hqD hnilD hconsD hParam hRet fd r0 hNilAr hConsAr hfun hparams hbody =>
    refine stageB_digest_to_stream_bigBoundSoundRelativeBelow fc facts.u8Orig
      hslots hIn hByte hqIn hboxIn hqD hnilD hconsD wf hParam hRet ?_
    intro c ws hk
    rcases hbody with hbody | hbody
    · exact ⟨1, hSlack, StreamWrites.digestToStream hNilAr hConsAr hk hfun hparams hbody ws⟩
    · exact ⟨3, by omega, StreamWriterCalls.digestToStream hNilAr hConsAr hk hfun hparams hbody ws⟩
  | @prependDigest dw dNm tNm dIn idxIn bIn dByte idxNil idxCons cIn cNil cCons eIn eNil eCons hslots hIn hByte hqIn hboxIn hqD hconsD hNeDT hNotSbT hNotBpT hParam hRet fd r0 r1 hConsAr hfun hparams hbody =>
    refine stageB_prepend_digest_bigBoundSoundRelativeBelow fc facts.u8Orig
      hslots hIn hByte hqIn hboxIn hqD hconsD hNeDT hNotSbT hNotBpT wf hParam hRet ?_
    intro c ws v ns hk _
    rcases hbody with hbody | hbody
    · exact ⟨1, hSlack, StreamWrites.prependDigest hConsAr hk hfun hparams hbody ws v⟩
    · exact ⟨2, by omega, StreamWriterCalls.prependDigest hConsAr hk hfun hparams hbody ws v⟩
  | @writeU32Le wNm tNm bW dByte idxNil idxCons cNil cCons eNil eCons hslots hByte hqD hconsD hNeWT hNotSbT hParam hRet fd r0 r1 hConsAr hfun hparams hbody =>
    refine stageB_write_u32_le_bigBoundSoundRelativeBelow fc facts.u8Orig
      hslots hByte hqD hconsD hNeWT hNotSbT wf hParam hRet ?_
    intro n v ns _ _
    rcases hbody with hbody | hbody
    · exact ⟨1, hSlack, StreamWrites.writeWord hConsAr hfun hparams hbody n v⟩
    · exact ⟨1, by omega, StreamWriterCalls.writeWord hConsAr hfun hparams hbody n v⟩
  | @readTag0 td sNm dByte idxNil idxCons dOut idx bNum cNil cCons cOut eNil eCons entry rOk hslots hByte L hqD hnilD hconsD hqOut hctOut hOkWrap hParam hRet fd r0 cFalse cTrue cw wideId hp hc hw hwide hflags hfun hparams hbody hOkM =>
    have anyCodec : stageBSpecs.any (fun p => p.kind.needsCodecPrim) = true :=
      List.any_eq_true.mpr ⟨_, mem, rfl⟩
    refine stageB_read_tag0_bigBoundSoundRelativeBelow fc facts.u8Orig facts.vcOrig
      (facts.codecWorldAdd anyCodec) (facts.codecBaseOrig anyCodec) (facts.hfBwdAdd anyCodec)
      facts.prepAdd (facts.hfBwdOpt anyCodec) (facts.codecContractsOpt anyCodec)
      hslots hByte L hqD hnilD hconsD hqOut hctOut hOkWrap wf hParam hRet ?_
    have wide : StreamTagCalls.Wide P ⟨cNil,cCons,cFalse,cTrue,cOut⟩ wideId :=
      fun _ _ _ _ _ hh hv hb => StreamTagCalls.runWide hp hc hw hwide hh hv hb
    intro v ns hv hb
    have ev := StreamTagCalls.read0 hp wide hfun hparams hbody v ns hv hb
    cases eq : decodeTagN0Nat ns with
    | none =>
      rw [eq] at ev
      obtain ⟨r, hr, hrun⟩ := ev
      refine ⟨r, hr, 3, ht, ?_⟩
      simpa only [stageBTagFirVal, hflags.1, hflags.2, hOkM, StreamTagCalls.failVal,
        firBoolVal, Bool.false_eq_true, ↓reduceIte] using hrun
    | some p =>
      obtain ⟨n, tl⟩ := p
      rw [eq] at ev
      obtain ⟨r, hr, hrun⟩ := ev
      refine ⟨r, hr, 3, ht, ?_⟩
      simpa only [stageBTagFirVal, hflags.1, hflags.2, hOkM, StreamTagCalls.okVal,
        tagLimbs, firBoolVal, Bool.false_eq_true, ↓reduceIte] using hrun
  | @readTag2 td sNm dByte idxNil idxCons dOut idx bNum cNil cCons cOut eNil eCons entry rOk hslots hByte L hHasFl hqD hnilD hconsD hqOut hctOut hOkWrap hParam hRet fd r0 cFalse cTrue cw wideId hp hc hw hwide hflags hfun hparams hbody hOkM =>
    have anyCodec : stageBSpecs.any (fun p => p.kind.needsCodecPrim) = true :=
      List.any_eq_true.mpr ⟨_, mem, rfl⟩
    refine stageB_read_tag2_bigBoundSoundRelativeBelow fc facts.u8Orig facts.vcOrig
      (facts.codecWorldAdd anyCodec) (facts.codecBaseOrig anyCodec) (facts.hfBwdAdd anyCodec)
      facts.prepAdd (facts.hfBwdOpt anyCodec) (facts.codecContractsOpt anyCodec)
      hslots hByte L hHasFl hqD hnilD hconsD hqOut hctOut hOkWrap wf hParam hRet ?_
    have wide : StreamTagCalls.Wide P ⟨cNil,cCons,cFalse,cTrue,cOut⟩ wideId :=
      fun _ _ _ _ _ hh hv hb => StreamTagCalls.runWide hp hc hw hwide hh hv hb
    intro v ns hv hb
    have ev := StreamTagCalls.read2 hp wide hfun hparams hbody v ns hv hb
    cases eq : decodeTagN2Nat ns with
    | none =>
      rw [eq] at ev
      obtain ⟨r, hr, hrun⟩ := ev
      refine ⟨r, hr, 3, ht, ?_⟩
      simpa only [stageBTagFirVal, hflags.1, hflags.2, hOkM, StreamTagCalls.failVal,
        firBoolVal, Bool.false_eq_true, ↓reduceIte] using hrun
    | some p =>
      obtain ⟨f, n, tl⟩ := p
      rw [eq] at ev
      obtain ⟨r, hr, hrun⟩ := ev
      refine ⟨r, hr, 3, ht, ?_⟩
      simpa only [stageBTagFirVal, hflags.1, hflags.2, hOkM, StreamTagCalls.okVal,
        tagLimbs, firBoolVal, Bool.false_eq_true, ↓reduceIte] using hrun
  | @readTag4 td sNm dByte idxNil idxCons dOut idx bNum cNil cCons cOut eNil eCons entry rOk hslots hByte L hHasFl hqD hnilD hconsD hqOut hctOut hOkWrap hParam hRet fd r0 cFalse cTrue cw wideId hp hc hw hwide hflags hfun hparams hbody hOkM =>
    have anyCodec : stageBSpecs.any (fun p => p.kind.needsCodecPrim) = true :=
      List.any_eq_true.mpr ⟨_, mem, rfl⟩
    refine stageB_read_tag4_bigBoundSoundRelativeBelow fc facts.u8Orig facts.vcOrig
      (facts.codecWorldAdd anyCodec) (facts.codecBaseOrig anyCodec) (facts.hfBwdAdd anyCodec)
      facts.prepAdd (facts.hfBwdOpt anyCodec) (facts.codecContractsOpt anyCodec)
      hslots hByte L hHasFl hqD hnilD hconsD hqOut hctOut hOkWrap wf hParam hRet ?_
    have wide : StreamTagCalls.Wide P ⟨cNil,cCons,cFalse,cTrue,cOut⟩ wideId :=
      fun _ _ _ _ _ hh hv hb => StreamTagCalls.runWide hp hc hw hwide hh hv hb
    obtain ⟨_, _, hdiv, hbody⟩ := hbody
    intro v ns hv hb
    have ev := StreamTagCalls.read4 hp wide hdiv hfun hparams hbody v ns hv hb
    cases eq : decodeTagN4Nat ns with
    | none =>
      rw [eq] at ev
      obtain ⟨r, hr, hrun⟩ := ev
      refine ⟨r, hr, 3, ht, ?_⟩
      simpa only [stageBTagFirVal, hflags.1, hflags.2, hOkM, StreamTagCalls.failVal,
        firBoolVal, Bool.false_eq_true, ↓reduceIte] using hrun
    | some p =>
      obtain ⟨f, n, tl⟩ := p
      rw [eq] at ev
      obtain ⟨r, hr, hrun⟩ := ev
      refine ⟨r, hr, 3, ht, ?_⟩
      simpa only [stageBTagFirVal, hflags.1, hflags.2, hOkM, StreamTagCalls.okVal,
        tagLimbs, firBoolVal, Bool.false_eq_true, ↓reduceIte] using hrun
  | @readAddr32 ad dd sNm dByte idxNil idxCons dOut idx dWords idxW bW cNil cCons cOut cWords eNil eCons entry eW rOk hslots hByte L hWordsK hqD hnilD hconsD hqOut hctOut hqW hctW hOkWrap hParam hRet fd r0 cFalse cTrue cWord hp hne hc hw hWordsAr hOutAr hfun hparams hbody hOkM =>
    refine stageB_read_addr32_bigBoundSoundRelativeBelow fc facts.u8Orig facts.vcOrig
      hslots hByte L hWordsK hqD hnilD hconsD hqOut hctOut hqW hctW hOkWrap wf hParam hRet ?_
    exact StreamAddrCalls.run hSlack hp hne hOkM hc hw hWordsAr hOutAr hfun hparams hbody
  | @skipBytesN sd nNm sNm bIn dByte idxNil idxCons dOut idx cNil cCons cOut eNil eCons entry rOk hslots hByte L hNeNS hqD hnilD hconsD hqOut hctOut hOkWrap hParam hRet fd r0 r1 cFalse cTrue asFieldNat hp hne hOutAr hfun hparams hbody hOkM =>
    refine stageB_skip_bytes_n_bigBoundSoundRelativeBelow fc facts.vcOrig
      hslots hByte L hNeNS hqD hnilD hconsD hqOut hctOut hOkWrap wf hParam hRet ?_
    rcases hbody with hbody | ⟨rfl, hbody⟩
    · exact StreamSlice.skipBody (by omega) hSlack hp hne hOutAr hfun hparams hbody L hOkM
    · exact StreamSliceCalls.skipBody (by omega) (by omega) hp hne hOutAr hfun hparams hbody L hOkM
  | @readBytesSlice bd nNm sNm bIn dByte idxNil idxCons dOut idx cNil cCons cOut eNil eCons entry rOk hslots hByte L hNeNS hqD hnilD hconsD hqOut hctOut hOkWrap hParam hRet fd r0 r1 cFalse cTrue asFieldNat hp hne hNilAr hConsAr hOutAr hfun hparams hbody hOkM =>
    refine stageB_read_bytes_slice_bigBoundSoundRelativeBelow fc facts.vcOrig
      hslots hByte L hNeNS hqD hnilD hconsD hqOut hctOut hOkWrap wf hParam hRet ?_
    rcases hbody with hbody | ⟨rfl, hbody⟩
    · exact StreamSlice.sliceBody hs hSlack hp hne hNilAr hConsAr hOutAr hfun hparams hbody L hOkM
    · exact StreamSliceCalls.sliceBody hs (by omega) hp hne hNilAr hConsAr hOutAr hfun hparams hbody L hOkM

end IxCC.AiurBackend.StreamBindings
