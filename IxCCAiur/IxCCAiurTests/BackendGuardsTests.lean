import LSpec
import Batteries.Tactic.OpenPrivate
import IxCCAiur.AggrStreamABI
import IxCCAiur.ParamsEntrySound
import IxCCAiur.Frontend.Semantics
import IxCCAiur.PolyContainer

/-! # Compiled checks for the aggregation ABI, parameter readers and frontend

Each of these 57 assertions runs in `ixcc-aiur-tests`. The original
kernel proofs and axiom checks stay with the definitions they certify.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.BackendGuardsTests

namespace Aggregation
open IxCC.AiurBackend.AggrStreamABI
open private IxCC.AiurBackend.AggrStreamABI.Entry.rootName from IxCCAiur.AggrStreamABI

def spec : LSpec.Spec := LSpec.describe "AggrStreamABI" do
  LSpec.itCheck "an IxVM wrap cannot claim the recursive wrap name" (fun () =>
    !Entry.wrapIxvm.aliasAllowed Entry.wrapAggregate.publicName
  )
  LSpec.itCheck "a range leaf cannot claim the envelope name" (fun () =>
    !Entry.rangeLeaf.aliasAllowed Entry.envelope.publicName
  )
  LSpec.itCheck "the envelope accepts its own name" (fun () =>
    Entry.envelope.aliasAllowed "MultiStark::ix_aggr"
  )
  LSpec.itCheck "flat joins distinguish child order" (fun () =>
    !(Entry.pairFlat false true).aliasAllowed (Entry.pairFlat true false).publicName
  )
  LSpec.itCheck "structural joins cannot claim flat join names" (fun () =>
    !(Entry.pairTree true true).aliasAllowed (Entry.pairFlat true true).publicName
  )
  LSpec.itCheck "a structural join accepts its own name" (fun () =>
    (Entry.pairTree false true).aliasAllowed "MultiStark::ix_aggr_pair_tree_ixvm_aggr"
  )
  LSpec.itCheck "the dispatcher has twelve entries" (fun () =>
    Entry.all.length == 12
  )
  LSpec.itCheck "each public name is distinct" (fun () =>
    (Entry.all.map Entry.publicName).eraseDups.length == 12
  )
  LSpec.itCheck "the pair entries cover shapes two through nine in order" (fun () =>
    (Entry.all.filterMap fun e => match e with
        | .pairFlat .. | .pairTree .. => e.shape? | _ => none) == [2, 3, 4, 5, 6, 7, 8, 9]
  )
  LSpec.itCheck "the flat IxVM pair selects its own root" (fun () =>
    (Entry.pairFlat false false).rootName == "AggrPairEntry.verifyPairFlatIxvmIxvm"
  )
  LSpec.itCheck "the mixed structural pair selects its own root" (fun () =>
    (Entry.pairTree true false).rootName == "AggrPairEntry.verifyPairTreeAggrIxvm"
  )
  LSpec.itCheck "the flat pair has twenty slots" (fun () =>
    (Entry.pairFlat false false).slots.length == 20
  )
  LSpec.itCheck "the structural pair has eighteen slots" (fun () =>
    (Entry.pairTree false false).slots.length == 18
  )
  LSpec.itCheck "slot names are unique for each entry" (fun () =>
    Entry.all.all fun e => (e.slots.map Prod.fst).eraseDups.length == e.slots.length
  )
  LSpec.itCheck "only children of the same kind share a key slot" (fun () =>
    Entry.all.all fun e => match e with
      | .pairFlat l r | .pairTree l r =>
        (e.slots.map Prod.snd).eraseDups.length + (if l == r then 1 else 0) == e.slots.length
      | _ => true
  )

end Aggregation

namespace Parameters
open IxCC.AiurBackend IxCC.AiurBackend.ParamsEntry
open IxCC.AiurBackend.Lower (isPlainExpr)
open private exOptBoolProg exOptBoolCert exOptBoolGenVals exOptBoolArgs from IxCCAiur.ParamsEntrySound

def spec : LSpec.Spec := LSpec.describe "ParamsEntrySound" do
  LSpec.itCheck "the u32 check is a plain expression" (fun () =>
    isPlainExpr checkU32Body == true
  )
  LSpec.itCheck "the parameter alias is a plain expression" (fun () =>
    isPlainExpr (paramsAliasBodyF Nat "Prog::main0") == true
  )
  LSpec.itCheck "the parameter reader has six functions" (fun () =>
    (paramsReaderFns default).length == 6
  )
  LSpec.itCheck "the streaming reader has five functions" (fun () =>
    (paramsStreamReaderFns default).length == 5
  )
  LSpec.itCheck "the digest expands in word order" (fun () =>
    digestToNats { w0 := 0, w1 := 1, w2 := 2, w3 := 3, w4 := 4, w5 := 5, w6 := 6, w7 := 7 } ==
      [0, 1, 2, 3, 4, 5, 6, 7]
  )
  LSpec.itCheck "the entry has sixteen parameters" (fun () =>
    paramsEntryParamNames.length == 16
  )
  LSpec.itCheck "the 64-byte address expands in word order" (fun () =>
    addr64ToNats { lo := { w0 := 0, w1 := 1, w2 := 2, w3 := 3, w4 := 4, w5 := 5, w6 := 6, w7 := 7 },
                   hi := { w0 := 8, w1 := 9, w2 := 10, w3 := 11, w4 := 12, w5 := 13, w6 := 14, w7 := 15 } } ==
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  )
  LSpec.itCheck "the generated fixture has nine readers" (fun () =>
    (genReaderFns exOptBoolProg exOptBoolCert).length == 9
  )
  LSpec.itCheck "the generated reader body is plain" (fun () =>
    Lower.isPlainExpr (genParamsEntryFor exOptBoolProg exOptBoolCert 0).body == true
  )
  LSpec.itCheck "the generated shape values recover the FIR arguments" (fun () =>
    GenShapeVal.toFirList? exOptBoolProg exOptBoolCert exOptBoolGenVals == some exOptBoolArgs
  )
  LSpec.itCheck "FIR arguments encode in stream order" (fun () =>
    encodeGenVals exOptBoolProg exOptBoolCert (exOptBoolCert.fn 0).params exOptBoolArgs ==
      [1, 42, 1, 0, 7, 0, 1, 1, 1, 2, 0, 99]
  )
  LSpec.itCheck "shape values encode in stream order" (fun () =>
    encodeGenShapeValList exOptBoolProg exOptBoolCert exOptBoolGenVals ==
      [1, 42, 1, 0, 7, 0, 1, 1, 1, 2, 0, 99]
  )
  LSpec.itCheck "the u8 maximum encodes in one word" (fun () =>
    encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w8 255) == [255]
  )
  LSpec.itCheck "the u16 fixture encodes in one word" (fun () =>
    encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w16 0x1234) == [0x1234]
  )
  LSpec.itCheck "the u32 fixture encodes little endian" (fun () =>
    encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w32 0x04030201) == [1, 2, 3, 4]
  )
  LSpec.itCheck "the u64 fixture encodes little endian" (fun () =>
    encodeGenShapeVal exOptBoolProg exOptBoolCert (.word .w64 0x0807060504030201) ==
      [1, 2, 3, 4, 5, 6, 7, 8]
  )

end Parameters

namespace Frontend
open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire
open IxCCAiur.IxVM
open IxCCAiur.Frontend

private def feFixtureSrc : String := "def idType (x : Type) : Type := x"

private def feFixtureSrcBytes : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListOfByteArray feFixtureSrc.toUTF8

private def feFixtureSrcAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureSrcBytes

private def feFixtureStx : Stx :=
  match parseModuleBytesRaw (ixvmWireToSym feFixtureSrcBytes) defaultParserEnv with
  | some (stx, _) => stx
  | none => .missing

private def feFixtureStxBytes : IxCCAiur.IxVM.Wire.ByteList :=
  toIxvmByteList (encodeSyntaxAcc feFixtureStx .nil)

private def feFixtureStxAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureStxBytes

private def feFixtureElabEnv : IxElabEnv :=
  match elabModuleSyntaxCorePure feFixtureStx IxElabEnv.empty false with
  | .ok env => env
  | .error _ => IxElabEnv.empty

private def feFixtureAlphaAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 (toIxvmByteList (encodeAlphaEnv feFixtureElabEnv))

private def feFixtureParseClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x00, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureStxAddr))

private def feFixtureParseDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureParseClaim

private def feFixtureParseParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureParseClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

private def feFixtureElabClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x01, 0x04])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.byteListAppend
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureAlphaAddr)
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureStxAddr)))

private def feFixtureElabDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureElabClaim

private def feFixtureElabParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureElabClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

private def feFixtureElabStxClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x01, 0x04])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList IxCCAiur.IxVM.Wire.zeroAddr64)
      (IxCCAiur.IxVM.Wire.byteListAppend
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureAlphaAddr)
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureStxAddr)))

private def feFixtureElabStxDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureElabStxClaim

private def feFixtureElabStxParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureElabStxClaim
    blobs := [(feFixtureStxAddr.lo, feFixtureStxBytes)] }

private def feFixtureIxonLiteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv :=
  match Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest feFixtureElabEnv with
  | .ok e => e
  | .error _ => Ix.Frontend.Circuit.IxonLite.IxonLiteEnv.empty

private def feFixtureIxonRootAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  match Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest feFixtureIxonLiteEnv.claimable with
  | some r => ofFeDigest r
  | none => IxCCAiur.IxVM.Wire.zeroAddr64

private def feFixtureSingleConstAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  match Ix.Frontend.Circuit.IxonLite.lastElem? feFixtureIxonLiteEnv.named with
  | some (_, a) => ofFeDigest a
  | none => IxCCAiur.IxVM.Wire.zeroAddr64

private def feFixtureIxonEnvClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x02, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureIxonRootAddr))

private def feFixtureIxonEnvDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureIxonEnvClaim

private def feFixtureIxonEnvParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureIxonEnvClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

private def feFixtureSingleConstClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x03, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSingleConstAddr))

private def feFixtureSingleConstDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureSingleConstClaim

private def feFixtureSingleConstParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureSingleConstClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

def spec : LSpec.Spec := LSpec.describe "Frontend.Semantics" do
  LSpec.itCheck "parse accepts the exact digest" (fun () =>
    verifyParsePure feFixtureParseParams
      feFixtureParseDigest.lo.w0 feFixtureParseDigest.lo.w1 feFixtureParseDigest.lo.w2 feFixtureParseDigest.lo.w3
      feFixtureParseDigest.lo.w4 feFixtureParseDigest.lo.w5 feFixtureParseDigest.lo.w6 feFixtureParseDigest.lo.w7
      feFixtureParseDigest.hi.w0 feFixtureParseDigest.hi.w1 feFixtureParseDigest.hi.w2 feFixtureParseDigest.hi.w3
      feFixtureParseDigest.hi.w4 feFixtureParseDigest.hi.w5 feFixtureParseDigest.hi.w6 feFixtureParseDigest.hi.w7 == 1
  )
  LSpec.itCheck "parse rejects a changed low half" (fun () =>
    verifyParsePure feFixtureParseParams
      (feFixtureParseDigest.lo.w0 + 1) feFixtureParseDigest.lo.w1 feFixtureParseDigest.lo.w2 feFixtureParseDigest.lo.w3
      feFixtureParseDigest.lo.w4 feFixtureParseDigest.lo.w5 feFixtureParseDigest.lo.w6 feFixtureParseDigest.lo.w7
      feFixtureParseDigest.hi.w0 feFixtureParseDigest.hi.w1 feFixtureParseDigest.hi.w2 feFixtureParseDigest.hi.w3
      feFixtureParseDigest.hi.w4 feFixtureParseDigest.hi.w5 feFixtureParseDigest.hi.w6 feFixtureParseDigest.hi.w7 == 0
  )
  LSpec.itCheck "parse rejects a changed high half" (fun () =>
    verifyParsePure feFixtureParseParams
      feFixtureParseDigest.lo.w0 feFixtureParseDigest.lo.w1 feFixtureParseDigest.lo.w2 feFixtureParseDigest.lo.w3
      feFixtureParseDigest.lo.w4 feFixtureParseDigest.lo.w5 feFixtureParseDigest.lo.w6 feFixtureParseDigest.lo.w7
      (feFixtureParseDigest.hi.w0 + 1) feFixtureParseDigest.hi.w1 feFixtureParseDigest.hi.w2 feFixtureParseDigest.hi.w3
      feFixtureParseDigest.hi.w4 feFixtureParseDigest.hi.w5 feFixtureParseDigest.hi.w6 feFixtureParseDigest.hi.w7 == 0
  )
  LSpec.itCheck "elaborate source accepts the exact digest" (fun () =>
    verifyElabPure feFixtureElabParams
      feFixtureElabDigest.lo.w0 feFixtureElabDigest.lo.w1 feFixtureElabDigest.lo.w2 feFixtureElabDigest.lo.w3
      feFixtureElabDigest.lo.w4 feFixtureElabDigest.lo.w5 feFixtureElabDigest.lo.w6 feFixtureElabDigest.lo.w7
      feFixtureElabDigest.hi.w0 feFixtureElabDigest.hi.w1 feFixtureElabDigest.hi.w2 feFixtureElabDigest.hi.w3
      feFixtureElabDigest.hi.w4 feFixtureElabDigest.hi.w5 feFixtureElabDigest.hi.w6 feFixtureElabDigest.hi.w7 == 1
  )
  LSpec.itCheck "elaborate source rejects a changed low half" (fun () =>
    verifyElabPure feFixtureElabParams
      (feFixtureElabDigest.lo.w0 + 1) feFixtureElabDigest.lo.w1 feFixtureElabDigest.lo.w2 feFixtureElabDigest.lo.w3
      feFixtureElabDigest.lo.w4 feFixtureElabDigest.lo.w5 feFixtureElabDigest.lo.w6 feFixtureElabDigest.lo.w7
      feFixtureElabDigest.hi.w0 feFixtureElabDigest.hi.w1 feFixtureElabDigest.hi.w2 feFixtureElabDigest.hi.w3
      feFixtureElabDigest.hi.w4 feFixtureElabDigest.hi.w5 feFixtureElabDigest.hi.w6 feFixtureElabDigest.hi.w7 == 0
  )
  LSpec.itCheck "elaborate source rejects a changed high half" (fun () =>
    verifyElabPure feFixtureElabParams
      feFixtureElabDigest.lo.w0 feFixtureElabDigest.lo.w1 feFixtureElabDigest.lo.w2 feFixtureElabDigest.lo.w3
      feFixtureElabDigest.lo.w4 feFixtureElabDigest.lo.w5 feFixtureElabDigest.lo.w6 feFixtureElabDigest.lo.w7
      (feFixtureElabDigest.hi.w0 + 1) feFixtureElabDigest.hi.w1 feFixtureElabDigest.hi.w2 feFixtureElabDigest.hi.w3
      feFixtureElabDigest.hi.w4 feFixtureElabDigest.hi.w5 feFixtureElabDigest.hi.w6 feFixtureElabDigest.hi.w7 == 0
  )
  LSpec.itCheck "elaborate syntax accepts the exact digest" (fun () =>
    verifyElabStxPure feFixtureElabStxParams
      feFixtureElabStxDigest.lo.w0 feFixtureElabStxDigest.lo.w1 feFixtureElabStxDigest.lo.w2 feFixtureElabStxDigest.lo.w3
      feFixtureElabStxDigest.lo.w4 feFixtureElabStxDigest.lo.w5 feFixtureElabStxDigest.lo.w6 feFixtureElabStxDigest.lo.w7
      feFixtureElabStxDigest.hi.w0 feFixtureElabStxDigest.hi.w1 feFixtureElabStxDigest.hi.w2 feFixtureElabStxDigest.hi.w3
      feFixtureElabStxDigest.hi.w4 feFixtureElabStxDigest.hi.w5 feFixtureElabStxDigest.hi.w6 feFixtureElabStxDigest.hi.w7 == 1
  )
  LSpec.itCheck "elaborate syntax rejects a changed low half" (fun () =>
    verifyElabStxPure feFixtureElabStxParams
      (feFixtureElabStxDigest.lo.w0 + 1) feFixtureElabStxDigest.lo.w1 feFixtureElabStxDigest.lo.w2 feFixtureElabStxDigest.lo.w3
      feFixtureElabStxDigest.lo.w4 feFixtureElabStxDigest.lo.w5 feFixtureElabStxDigest.lo.w6 feFixtureElabStxDigest.lo.w7
      feFixtureElabStxDigest.hi.w0 feFixtureElabStxDigest.hi.w1 feFixtureElabStxDigest.hi.w2 feFixtureElabStxDigest.hi.w3
      feFixtureElabStxDigest.hi.w4 feFixtureElabStxDigest.hi.w5 feFixtureElabStxDigest.hi.w6 feFixtureElabStxDigest.hi.w7 == 0
  )
  LSpec.itCheck "elaborate syntax rejects a changed high half" (fun () =>
    verifyElabStxPure feFixtureElabStxParams
      feFixtureElabStxDigest.lo.w0 feFixtureElabStxDigest.lo.w1 feFixtureElabStxDigest.lo.w2 feFixtureElabStxDigest.lo.w3
      feFixtureElabStxDigest.lo.w4 feFixtureElabStxDigest.lo.w5 feFixtureElabStxDigest.lo.w6 feFixtureElabStxDigest.lo.w7
      (feFixtureElabStxDigest.hi.w0 + 1) feFixtureElabStxDigest.hi.w1 feFixtureElabStxDigest.hi.w2 feFixtureElabStxDigest.hi.w3
      feFixtureElabStxDigest.hi.w4 feFixtureElabStxDigest.hi.w5 feFixtureElabStxDigest.hi.w6 feFixtureElabStxDigest.hi.w7 == 0
  )
  LSpec.itCheck "IxonLite environment accepts the exact digest" (fun () =>
    verifyElabIxonLitePure feFixtureIxonEnvParams
      feFixtureIxonEnvDigest.lo.w0 feFixtureIxonEnvDigest.lo.w1 feFixtureIxonEnvDigest.lo.w2 feFixtureIxonEnvDigest.lo.w3
      feFixtureIxonEnvDigest.lo.w4 feFixtureIxonEnvDigest.lo.w5 feFixtureIxonEnvDigest.lo.w6 feFixtureIxonEnvDigest.lo.w7
      feFixtureIxonEnvDigest.hi.w0 feFixtureIxonEnvDigest.hi.w1 feFixtureIxonEnvDigest.hi.w2 feFixtureIxonEnvDigest.hi.w3
      feFixtureIxonEnvDigest.hi.w4 feFixtureIxonEnvDigest.hi.w5 feFixtureIxonEnvDigest.hi.w6 feFixtureIxonEnvDigest.hi.w7 == 1
  )
  LSpec.itCheck "IxonLite environment rejects a changed low half" (fun () =>
    verifyElabIxonLitePure feFixtureIxonEnvParams
      (feFixtureIxonEnvDigest.lo.w0 + 1) feFixtureIxonEnvDigest.lo.w1 feFixtureIxonEnvDigest.lo.w2 feFixtureIxonEnvDigest.lo.w3
      feFixtureIxonEnvDigest.lo.w4 feFixtureIxonEnvDigest.lo.w5 feFixtureIxonEnvDigest.lo.w6 feFixtureIxonEnvDigest.lo.w7
      feFixtureIxonEnvDigest.hi.w0 feFixtureIxonEnvDigest.hi.w1 feFixtureIxonEnvDigest.hi.w2 feFixtureIxonEnvDigest.hi.w3
      feFixtureIxonEnvDigest.hi.w4 feFixtureIxonEnvDigest.hi.w5 feFixtureIxonEnvDigest.hi.w6 feFixtureIxonEnvDigest.hi.w7 == 0
  )
  LSpec.itCheck "IxonLite environment rejects a changed high half" (fun () =>
    verifyElabIxonLitePure feFixtureIxonEnvParams
      feFixtureIxonEnvDigest.lo.w0 feFixtureIxonEnvDigest.lo.w1 feFixtureIxonEnvDigest.lo.w2 feFixtureIxonEnvDigest.lo.w3
      feFixtureIxonEnvDigest.lo.w4 feFixtureIxonEnvDigest.lo.w5 feFixtureIxonEnvDigest.lo.w6 feFixtureIxonEnvDigest.lo.w7
      (feFixtureIxonEnvDigest.hi.w0 + 1) feFixtureIxonEnvDigest.hi.w1 feFixtureIxonEnvDigest.hi.w2 feFixtureIxonEnvDigest.hi.w3
      feFixtureIxonEnvDigest.hi.w4 feFixtureIxonEnvDigest.hi.w5 feFixtureIxonEnvDigest.hi.w6 feFixtureIxonEnvDigest.hi.w7 == 0
  )
  LSpec.itCheck "IxonLite single constant accepts the exact digest" (fun () =>
    verifyElabIxonLitePure feFixtureSingleConstParams
      feFixtureSingleConstDigest.lo.w0 feFixtureSingleConstDigest.lo.w1 feFixtureSingleConstDigest.lo.w2 feFixtureSingleConstDigest.lo.w3
      feFixtureSingleConstDigest.lo.w4 feFixtureSingleConstDigest.lo.w5 feFixtureSingleConstDigest.lo.w6 feFixtureSingleConstDigest.lo.w7
      feFixtureSingleConstDigest.hi.w0 feFixtureSingleConstDigest.hi.w1 feFixtureSingleConstDigest.hi.w2 feFixtureSingleConstDigest.hi.w3
      feFixtureSingleConstDigest.hi.w4 feFixtureSingleConstDigest.hi.w5 feFixtureSingleConstDigest.hi.w6 feFixtureSingleConstDigest.hi.w7 == 1
  )
  LSpec.itCheck "IxonLite single constant rejects a changed low half" (fun () =>
    verifyElabIxonLitePure feFixtureSingleConstParams
      (feFixtureSingleConstDigest.lo.w0 + 1) feFixtureSingleConstDigest.lo.w1 feFixtureSingleConstDigest.lo.w2 feFixtureSingleConstDigest.lo.w3
      feFixtureSingleConstDigest.lo.w4 feFixtureSingleConstDigest.lo.w5 feFixtureSingleConstDigest.lo.w6 feFixtureSingleConstDigest.lo.w7
      feFixtureSingleConstDigest.hi.w0 feFixtureSingleConstDigest.hi.w1 feFixtureSingleConstDigest.hi.w2 feFixtureSingleConstDigest.hi.w3
      feFixtureSingleConstDigest.hi.w4 feFixtureSingleConstDigest.hi.w5 feFixtureSingleConstDigest.hi.w6 feFixtureSingleConstDigest.hi.w7 == 0
  )
  LSpec.itCheck "IxonLite single constant rejects a changed high half" (fun () =>
    verifyElabIxonLitePure feFixtureSingleConstParams
      feFixtureSingleConstDigest.lo.w0 feFixtureSingleConstDigest.lo.w1 feFixtureSingleConstDigest.lo.w2 feFixtureSingleConstDigest.lo.w3
      feFixtureSingleConstDigest.lo.w4 feFixtureSingleConstDigest.lo.w5 feFixtureSingleConstDigest.lo.w6 feFixtureSingleConstDigest.lo.w7
      (feFixtureSingleConstDigest.hi.w0 + 1) feFixtureSingleConstDigest.hi.w1 feFixtureSingleConstDigest.hi.w2 feFixtureSingleConstDigest.hi.w3
      feFixtureSingleConstDigest.hi.w4 feFixtureSingleConstDigest.hi.w5 feFixtureSingleConstDigest.hi.w6 feFixtureSingleConstDigest.hi.w7 == 0
  )

end Frontend

namespace Containers
open PolyContainerPure
open IxCC IxCC.AiurBackend
open IxCC.Fir IxCC.Key IxCC.Shape IxCC.Fir.Shape IxCC.Fir.PolyShape
open IxCC.AiurBackend.TypedRep IxCC.AiurBackend.TypedLower IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward IxCC.AiurBackend.PolySpec IxCC.AiurBackend.Claim

private def runSpecObs (x y : Nat) : Option IxCC.Sem.Obs :=
  match specializeFir polyContainerFir polyPlan with
  | .error _ => none
  | .ok P' =>
    match Fir.run P' 40 0 [.lit (.nat x), .lit (.nat y)] with
    | .ok v' => Fir.obsV (erasePolyVal polyPlan.instMap v')
    | _ => none

private def runOrigObs (x y : Nat) : Option IxCC.Sem.Obs :=
  match Fir.run polyContainerFir 40 0 [.lit (.nat x), .lit (.nat y)] with
  | .ok v => Fir.obsV v
  | _ => none

def spec : LSpec.Spec := LSpec.describe "PolyContainer" do
  LSpec.itCheck "the inferred specialization plan passes" (fun () =>
    checkPolyPlan polyContainerFir polyPlan == true
  )
  LSpec.itCheck "the full specialization statistics match" (fun () =>
    computeStats == expectedStats
  )
  LSpec.itCheck "specialized zero input returns none" (fun () =>
    runSpecObs 0 7 == some (.ctor 10 [])
  )
  LSpec.itCheck "original zero input returns none" (fun () =>
    runOrigObs 0 7 == some (.ctor 10 [])
  )
  LSpec.itCheck "specialized input five returns the first score pair" (fun () =>
    runSpecObs 5 7 == some (.ctor 11 [.ctor 20 [.nat 10, .nat 19]])
  )
  LSpec.itCheck "original input five returns the first score pair" (fun () =>
    runOrigObs 5 7 == some (.ctor 11 [.ctor 20 [.nat 10, .nat 19]])
  )
  LSpec.itCheck "specialized input ten returns the second score pair" (fun () =>
    runSpecObs 10 3 == some (.ctor 11 [.ctor 20 [.nat 15, .nat 16]])
  )
  LSpec.itCheck "original input ten returns the second score pair" (fun () =>
    runOrigObs 10 3 == some (.ctor 11 [.ctor 20 [.nat 15, .nat 16]])
  )
  LSpec.itCheck "the instance map agrees with the certificate" (fun () =>
    polyPlanCert.instMap == polyPlan.instMap
  )
  LSpec.itCheck "exports agree with the certificate" (fun () =>
    polyPlanCert.exports == polyPlan.exports
  )
  LSpec.itCheck "function counts agree with the certificate" (fun () =>
    polyPlanCert.funs.length == polyPlan.funs.length
  )

end Containers

def suite : LSpec.Spec := do
  Aggregation.spec
  Parameters.spec
  Frontend.spec
  Containers.spec

end IxCCAiurTests.BackendGuardsTests
