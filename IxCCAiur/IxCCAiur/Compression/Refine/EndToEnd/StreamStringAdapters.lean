import IxCCAiur.Compression.Refine.EndToEnd.StreamStrings
import IxCCAiur.BoundAdapters

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamStrings

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open CodecBytesBoundSound BoundAdapters
open BigNatLower (BigNatPlan)
open Lower (qualified qualifyExprF hasDoubleColon)
open Gadgets (WorldHasFn FieldCompatible)
open TypedRep (repOf scanFeatures)
open WitnessIO (IxVMIOWorld dataByteListToStreamName dataByteListToStreamBody
  streamToDataByteListName streamToDataByteListBody)
open CodecPrimSpec (CodecPrimBaseContracts)
open CodecPrimLink (codecDataByteListToStreamName codecStreamToDataByteListName
  codecDataByteListToStreamBody codecStreamToDataByteListBody)

variable {F : Type} [Field F] [DecidableEq F]

private theorem byteListVal (cNil cCons : CtorInfo) (bs : List UInt8) :
    FirByteListVal cNil.key cCons.key bs (firByteList cNil cCons bs) := by
  induction bs with
  | nil => exact .nil rfl
  | cons _ _ ih => exact .cons rfl ih

theorem Matches.ofWitness {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hw8 : repOf P cert (scanFeatures P) L.shHead = .w8)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hNoColFrom : hasDoubleColon (WitnessIO.streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc)))
    (hfnFrom : WorldHasFn world (qualified (WitnessIO.streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (WitnessIO.streamToDataByteListBody L.toWitnessDesc))) :
    Matches (ByteStreamBigAdapter.ofWitnessIODataByteList
      fc hix L hclean hdMem hw8 hCtorIdxInj hNoColTo hNoColFrom hfnTo hfnFrom) cNil cCons :=
  ⟨fun _ _ h => h, byteListVal cNil cCons⟩

theorem Matches.ofCodec {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hfnTo : WorldHasFn world (qualified (codecDataByteListToStreamName L.toDesc)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody L.toDesc .field)))
    (hfnFrom : WorldHasFn world (qualified (codecStreamToDataByteListName L.toDesc)) ["s"]
      (qualifyExprF F (codecStreamToDataByteListBody L.toDesc .field))) :
    Matches (ByteStreamBigAdapter.ofCodecDataByteList
      fc base L hclean hdMem hfnTo hfnFrom) cNil cCons :=
  ⟨fun _ _ h => h, byteListVal cNil cCons⟩

theorem Matches.ofWire {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {dids : List Nat}
    (fc : FieldCompatible F) (hix : IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hclean : DataIdsSlotClean P cert plan dids) (hdMem : dByte ∈ dids)
    (hCtorIdxInj : ∀ (idx₁ idx₂ : Nat) (e₁ e₂ : IxCC.Lam.CtorInfo),
      P.ctors[idx₁]? = some e₁ → P.ctors[idx₂]? = some e₂ →
      e₁.key = e₂.key → idx₁ = idx₂)
    (hNoColTo : hasDoubleColon (dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hNoColFrom : hasDoubleColon (streamToDataByteListName L.toWitnessDesc).toList = false)
    (hfnTo : WorldHasFn world (qualified (dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (dataByteListToStreamBody L.toWitnessDesc)))
    (hfnFrom : WorldHasFn world (qualified (streamToDataByteListName L.toWitnessDesc)) ["s"]
      (qualifyExprF F (streamToDataByteListBody L.toWitnessDesc))) :
    Matches (wireByteList_byteStreamBigAdapter
      fc hix L hclean hdMem hCtorIdxInj hNoColTo hNoColFrom hfnTo hfnFrom) cNil cCons :=
  ⟨fun _ _ h => wireByteListVal_ofUInt8List_iff.mp h, byteListVal cNil cCons⟩

end IxCC.AiurBackend.StreamStrings
