import IxCCAiur.StreamElimStageBComb
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimStageB

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn funName qualified qualifyName qualifyExpr qualifyExprF qualifyTy
   vE litE addE subE callE letE matchE seqE natLimit isPlainExpr isPlainList
   hasDoubleColon moduleName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName dataIsPtr scanFeatures)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BigLoweredWorld BTVR BTVRs bigFast paramBigReps retBigRep RelClockBound)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.Blake3Spec (byteStreamEnum)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListDesc DataByteListRel)
open IxCC.AiurBackend.CompressionIntrinsics
  (canElimByteList rewriteByteListFn ByteListAbsTy absTyOfLower absTyOfLowerList isProgQualified)
open IxCC.AiurBackend.CompressionIntrinsicsProof (StreamValRel)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.StreamElimBridge
  (ValNoStreamOrD ValHasAbsTy2 ShadowValRel ShadowHeap
   U8FromFieldSpec u8FromFieldSpec_of_check checkU8FromFieldMap
   enumClosureNoD computeNoDEnums absTyNoDClosed absTyNoDClosedList)
open IxCC.AiurBackend.BoundLink (DigestWordsLayout)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow BigSlotBridge
   DigestWordsInLayout ParseTagNLayout ParseAddrWordsLayout
   ParseBytesLayout SkipResLayout DataByteListLayout
   StreamInBridge StreamOutBridge firDigestWordsNat unpackDigestWordsBody
   wrapWords8Body mkTagResultBody)

private def mulE (a b : Expr) : Expr := .binary .mul a b

/-! ## Section 2: Lockstep `DataByteList` `IxCodec` Mirrors & Bidirectional Bisimulation -/

section VCodecMirrors

variable {F : Type} [Field F] [DecidableEq F]

/-- Unqualified local name of a proof-only `DataByteList` mirror of an `IxCodec` helper. -/
def vCodecLocalName (d : DataByteListDesc) (sfx : String) : String :=
  "_ixvm_v_codec_" ++ d.enumName ++ "_" ++ sfx

/-- Qualified `Prog::` name of a proof-only `DataByteList` mirror of an `IxCodec` helper. -/
def vCodecQual (d : DataByteListDesc) (sfx : String) : String :=
  qualified (vCodecLocalName d sfx)

/-- Suffix list of all 10 proof-only `DataByteList` `IxCodec` mirrors. -/
def vCodecSuffixes : List String :=
  [ "read_u64_le"
  , "read_tag_u64_add"
  , "read_tag_wide"
  , "read_tag_tail"
  , "read_tag0"
  , "read_tag2"
  , "read_tag4"
  , "read_addr32"
  , "skip_bytes_n"
  , "read_bytes_slice" ]

/-- All 10 unqualified virtual `IxCodec` helper names for `d`. -/
def vCodecLocalNames (d : DataByteListDesc) : List String :=
  vCodecSuffixes.map (vCodecLocalName d)

/-- Elaborated `UInt8::from_field` call wrapper over `Aiur.Generic.Expr F`. -/
def u8FromFF (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::from_field" (some []) [e]

/-- Elaborated `UInt8::to_field` call wrapper over `Aiur.Generic.Expr F`. -/
def u8ToFF (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

def pack2FF (b0 b1 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add b0 (.binary .mul (.literal ((256 : Nat) : F)) b1)

def pack3FF (b0 b1 b2 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add (pack2FF b0 b1) (.binary .mul (.literal ((65536 : Nat) : F)) b2)

def pack7FF (b0 b1 b2 b3 b4 b5 b6 : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (pack4FF b0 b1 b2 b3)
        (.binary .mul (.literal ((4294967296 : Nat) : F)) b4))
      (.binary .mul (.literal ((1099511627776 : Nat) : F)) b5))
    (.binary .mul (.literal ((281474976710656 : Nat) : F)) b6)

/-- 1. Virtual `DataByteList` mirror of `IxCodec::read_u64_le` (uses `UInt8::from_field` on popped
bytes so every popped byte is range-checked `< 256` on arbitrary `List Nat` tails!). -/
def vCodecReadU64LeBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  .matchValue (.var "n")
    [ (.literal ((2 : Nat) : F),
       popDBytesF d fail ["b0", "b1"] (.var "s") "rest" <|
       .tuple [.literal 1, pack2FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1")),
               .literal 0, .var "rest"])
    , (.literal ((3 : Nat) : F),
       popDBytesF d fail ["b0", "b1", "b2"] (.var "s") "rest" <|
       .tuple [.literal 1,
               pack3FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1")) (u8FromFF (.var "b2")),
               .literal 0, .var "rest"])
    , (.literal ((4 : Nat) : F),
       popDBytesF d fail ["b0", "b1", "b2", "b3"] (.var "s") "rest" <|
       .tuple [.literal 1,
               pack4FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1"))
                 (u8FromFF (.var "b2")) (u8FromFF (.var "b3")),
               .literal 0, .var "rest"])
    , (.literal ((8 : Nat) : F),
       popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "rest" <|
       .tuple [.literal 1,
               pack7FF (u8FromFF (.var "b0")) (u8FromFF (.var "b1")) (u8FromFF (.var "b2"))
                 (u8FromFF (.var "b3")) (u8FromFF (.var "b4")) (u8FromFF (.var "b5"))
                 (u8FromFF (.var "b6")),
               u8FromFF (.var "b7"), .var "rest"])
    , (.wildcard, fail) ]

/-- 2. Virtual `DataByteList` mirror of `IxCodec::read_tag_u64_add`. -/
def vCodecReadTagU64AddBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "rest"
    (elabNatExpr CodecPrimSpec.codecReadTagU64AddCont)

/-- 3. Virtual `DataByteList` mirror of `IxCodec::read_tag_wide`. -/
def vCodecReadTagWideBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  elabNatExpr (CodecPrimSpec.codecReadTagWideBody (vCodecQual d))

/-- 4. Virtual `DataByteList` mirror of `IxCodec::read_tag_tail` (uses `UInt8::from_field` on `lo`). -/
def vCodecReadTagTailBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  .matchValue (.call "UInt8::raw_lt" (some []) [.var "q", .var "h"])
    [ (.literal 1,
       popDOneF d (.var "s") "lo" "rest" fail <|
       .tuple [.literal 1,
               .binary .add
                 (.binary .add
                   (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
                   (.binary .mul (.literal ((256 : Nat) : F)) (.var "q")))
                 (u8FromFF (.var "lo")),
               .literal 0, .var "rest"])
    , (.wildcard,
       .call (vCodecQual d "read_tag_wide") (some [])
         [.binary .sub (.var "q") (.var "h"), .var "h", .var "s"]) ]

/-- 5. Virtual `DataByteList` mirror of `IxCodec::read_tag0`. -/
def vCodecReadTag0BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .literal 0, .literal 0, .var "s"]
  popDOneF d (.var "s") "b" "rest" fail <|
  .letValue (.bind "bf") (u8ToFF (.var "b")) <|
  .matchValue (.call "UInt8::raw_lt" (some []) [.var "bf", .literal ((128 : Nat) : F)])
    [ (.literal 1, .tuple [.literal 1, .var "bf", .literal 0, .var "rest"])
    , (.wildcard,
       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
         (.call (vCodecQual d "read_tag_tail") (some [])
           [.binary .sub (.var "bf") (.literal ((128 : Nat) : F)),
            .literal ((64 : Nat) : F), .var "rest"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
         , (.wildcard, fail) ]) ]

/-- 6. Virtual `DataByteList` mirror of `IxCodec::read_tag2`. -/
def vCodecReadTag2BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F :=
    .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]
  popDOneF d (.var "s") "b" "rest" fail <|
  .letValue (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
    (.call "UInt8::bit_decomposition" (some []) [.var "b"]) <|
  .letValue (.bind "flag")
    (.binary .add (.var "k6") (.binary .mul (.literal ((2 : Nat) : F)) (.var "k7"))) <|
  .letValue (.bind "low")
    (.binary .add (.binary .add (.binary .add (.binary .add (.var "k0")
      (.binary .mul (.literal ((2 : Nat) : F)) (.var "k1")))
      (.binary .mul (.literal ((4 : Nat) : F)) (.var "k2")))
      (.binary .mul (.literal ((8 : Nat) : F)) (.var "k3")))
      (.binary .mul (.literal ((16 : Nat) : F)) (.var "k4"))) <|
  .matchValue (.var "k5")
    [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
    , (.wildcard,
       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
         (.call (vCodecQual d "read_tag_tail") (some [])
           [.var "low", .literal ((16 : Nat) : F), .var "rest"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
         , (.wildcard, fail) ]) ]

/-- 7. Virtual `DataByteList` mirror of `IxCodec::read_tag4` (Variant B: narrow `ixcc.divmod`
bit-split, using `UInt8::from_field` on `b` so popped bytes are range-checked `< 256` on
arbitrary `List Nat` tails). -/
def vCodecReadTag4BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F :=
    .tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]
  popDOneF d (.var "s") "b" "rest" fail <|
  .letValue (.bind "bf") (u8FromFF (.var "b")) <|
  .letValue (.tuple [.bind "flag", .bind "rem16"])
    (.hint (.tuple [.field, .field]) (.tuple [.var "bf", .literal ((16 : Nat) : F)]) "ixcc.divmod") <|
  .letValue (.tuple [.bind "k3", .bind "_low"])
    (.hint (.tuple [.field, .field]) (.tuple [.var "rem16", .literal ((8 : Nat) : F)]) "ixcc.divmod") <|
  .letValue (.bind "low")
    (.binary .sub
      (.binary .sub (.var "bf") (.binary .mul (.literal ((16 : Nat) : F)) (.var "flag")))
      (.binary .mul (.literal ((8 : Nat) : F)) (.var "k3"))) <|
  .letValue (.tuple [.wildcard, .wildcard])
    (.call "UInt8::from_fields" (some [])
      [.binary .mul (.literal ((32 : Nat) : F)) (.var "low"), .var "flag"]) <|
  .letValue .wildcard
    (.builtin (.assertEq (Lower.assertion "codec.read_tag4: k3 bool"))
      [.binary .mul (.var "k3") (.binary .sub (.var "k3") (.literal ((1 : Nat) : F))),
       .literal ((0 : Nat) : F)]) <|
  .matchValue (.var "k3")
    [ (.literal 0, .tuple [.literal 1, .var "flag", .var "low", .literal 0, .var "rest"])
    , (.wildcard,
       .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
         (.call (vCodecQual d "read_tag_tail") (some [])
           [.var "low", .literal ((4 : Nat) : F), .var "rest"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "flag", .var "lo", .var "hi", .var "r"])
         , (.wildcard, fail) ]) ]

/-- Pop 4 bytes from `cur` (`DataByteList`), check each via `UInt8::from_field`, pack LE word
into `wVar`, bind tail to `restVar`, and continue with `contExpr`. -/
def popDWord4F (d : DataByteListDesc) (cur : Aiur.Generic.Expr F) (wVar restVar : String)
    (failExpr contExpr : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  popDBytesF d failExpr ["_b0", "_b1", "_b2", "_b3"] cur restVar <|
  .letValue (.bind wVar)
    (pack4FF (u8FromFF (.var "_b0")) (u8FromFF (.var "_b1"))
      (u8FromFF (.var "_b2")) (u8FromFF (.var "_b3"))) contExpr

/-- 8. Virtual `DataByteList` mirror of `IxCodec::read_addr32`. -/
def vCodecReadAddr32BodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F :=
    .tuple [.literal 0,
            .array [.literal 0, .literal 0, .literal 0, .literal 0,
                    .literal 0, .literal 0, .literal 0, .literal 0],
            .var "s"]
  popDWord4F d (.var "s") "_w0" "_s1" fail <|
  popDWord4F d (.var "_s1") "_w1" "_s2" fail <|
  popDWord4F d (.var "_s2") "_w2" "_s3" fail <|
  popDWord4F d (.var "_s3") "_w3" "_s4" fail <|
  popDWord4F d (.var "_s4") "_w4" "_s5" fail <|
  popDWord4F d (.var "_s5") "_w5" "_s6" fail <|
  popDWord4F d (.var "_s6") "_w6" "_s7" fail <|
  popDWord4F d (.var "_s7") "_w7" "_s8" fail <|
  .tuple [.literal 1,
          .array [.var "_w0", .var "_w1", .var "_w2", .var "_w3",
                  .var "_w4", .var "_w5", .var "_w6", .var "_w7"],
          .var "_s8"]

/-- 9. Virtual `DataByteList` mirror of `IxCodec::skip_bytes_n` (8-byte unrolled, zero `.store`). -/
def vCodecSkipBytesNBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, .var "s"]
  let arm (bs : List String) : Aiur.Generic.Expr F :=
    popDBytesF d fail bs (.var "s") "rest" <| .tuple [.literal 1, .var "rest"]
  .matchValue (.var "n")
    [ (.literal ((0 : Nat) : F), .tuple [.literal 1, .var "s"])
    , (.literal ((1 : Nat) : F), arm ["b0"])
    , (.literal ((2 : Nat) : F), arm ["b0", "b1"])
    , (.literal ((3 : Nat) : F), arm ["b0", "b1", "b2"])
    , (.literal ((4 : Nat) : F), arm ["b0", "b1", "b2", "b3"])
    , (.literal ((5 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4"])
    , (.literal ((6 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5"])
    , (.literal ((7 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
    , (.wildcard,
       popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "r8" <|
       .letValue (.tuple [.bind "ok", .bind "rest"])
         (.call (vCodecQual d "skip_bytes_n") (some [])
           [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"]) <|
       .matchValue (.var "ok")
         [ (.literal 1, .tuple [.literal 1, .var "rest"])
         , (.wildcard, fail) ]) ]

/-- 10. Virtual `DataByteList` mirror of `IxCodec::read_bytes_slice` (8-byte unrolled). -/
def vCodecReadBytesSliceBodyF (d : DataByteListDesc) : Aiur.Generic.Expr F :=
  let fail : Aiur.Generic.Expr F := .tuple [.literal 0, dataNilF d, .var "s"]
  let arm (bs : List String) : Aiur.Generic.Expr F :=
    popDBytesF d fail bs (.var "s") "rest" <|
    .tuple [.literal 1, consDVarsF d bs (dataNilF d), .var "rest"]
  .matchValue (.var "n")
    [ (.literal ((0 : Nat) : F), .tuple [.literal 1, dataNilF d, .var "s"])
    , (.literal ((1 : Nat) : F), arm ["b0"])
    , (.literal ((2 : Nat) : F), arm ["b0", "b1"])
    , (.literal ((3 : Nat) : F), arm ["b0", "b1", "b2"])
    , (.literal ((4 : Nat) : F), arm ["b0", "b1", "b2", "b3"])
    , (.literal ((5 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4"])
    , (.literal ((6 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5"])
    , (.literal ((7 : Nat) : F), arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
    , (.wildcard,
       popDBytesF d fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "s") "r8" <|
       .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
         (.call (vCodecQual d "read_bytes_slice") (some [])
           [.binary .sub (.var "n") (.literal ((8 : Nat) : F)), .var "r8"]) <|
       .matchValue (.var "ok")
         [ (.literal 1,
            .tuple [.literal 1,
                    consDVarsF d ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (.var "tl"),
                    .var "rest"])
         , (.wildcard, .tuple [.literal 0, .var "tl", .var "s"]) ]) ]

/-- Complete table `(qualifiedName, params, body)` of all 10 proof-only `DataByteList` `IxCodec`
mirrors for `d`. -/
def vCodecFns (d : DataByteListDesc) : List (String × List String × Aiur.Generic.Expr F) :=
  [ (vCodecQual d "read_u64_le",      ["n", "s"],       vCodecReadU64LeBodyF d)
  , (vCodecQual d "read_tag_u64_add", ["h", "s"],       vCodecReadTagU64AddBodyF d)
  , (vCodecQual d "read_tag_wide",    ["c", "h", "s"],  vCodecReadTagWideBodyF d)
  , (vCodecQual d "read_tag_tail",    ["q", "h", "s"],  vCodecReadTagTailBodyF d)
  , (vCodecQual d "read_tag0",        ["s"],            vCodecReadTag0BodyF d)
  , (vCodecQual d "read_tag2",        ["s"],            vCodecReadTag2BodyF d)
  , (vCodecQual d "read_tag4",        ["s"],            vCodecReadTag4BodyF d)
  , (vCodecQual d "read_addr32",      ["s"],            vCodecReadAddr32BodyF d)
  , (vCodecQual d "skip_bytes_n",     ["n", "s"],       vCodecSkipBytesNBodyF d)
  , (vCodecQual d "read_bytes_slice", ["n", "s"],       vCodecReadBytesSliceBodyF d) ]

/-- Exact `prepare` & `WorldHasFn` interface for all 10 `vCodecFns d` in `wOrig`. -/
structure VCodecWorld (w : World F) (d : DataByteListDesc) : Prop where
  prep : ∀ entry ∈ vCodecFns (F := F) d, ∀ args : List (SourceValue F),
    args.length = entry.2.1.length →
    w.prepare entry.1 args = .ok ([], entry.2.1.zip args, entry.2.2)
  hasFn : ∀ entry ∈ vCodecFns (F := F) d,
    WorldHasFn w entry.1 entry.2.1 entry.2.2

/-- Extract `WorldHasFn` for a named `IxCodec::` helper from `CodecPrimWorld`. -/
private theorem codecWorld_fn_of_mem {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w)
    {nm : String} {ps : List String} {body : Expr}
    (hmem : (nm, ps, body) ∈ CodecPrimSpec.expectedCodecPrimFnsNat) :
    WorldHasFn w nm ps (elabNatExpr body) :=
  hW.hasFn (nm, ps, elabNatExpr body) (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)

omit [DecidableEq F] in
/-- Helper: extract `prepare` for a `vCodecFns` entry from `VCodecWorld`. -/
private theorem vCodecWorld_prep_of_mem {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) {nm : String} {ps : List String} {body : Aiur.Generic.Expr F}
    (hmem : (nm, ps, body) ∈ vCodecFns (F := F) d) {args : List (SourceValue F)}
    (hlen : args.length = ps.length) :
    w.prepare nm args = .ok ([], ps.zip args, body) :=
  hVC.prep (nm, ps, body) hmem args hlen

private theorem codecWorld_fn_read_u64_le {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_u64_le" ["n", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadU64LeBody .field)) :=
  codecWorld_fn_of_mem hW (.head _)

private theorem codecWorld_fn_read_tag_u64_add {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag_u64_add" ["h", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadTagU64AddBody .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.head _))

private theorem codecWorld_fn_read_tag_wide {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag_wide" ["c", "h", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadTagWideBody (fun nm => "IxCodec::" ++ nm))) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.head _)))

private theorem codecWorld_fn_read_tag_tail {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag_tail" ["q", "h", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadTagTailBody (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.head _))))

private theorem codecWorld_fn_read_tag0 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag0" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadTag0Body (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private theorem codecWorld_fn_read_tag2 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag2" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadTag2Body (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private theorem codecWorld_fn_read_tag4 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_tag4" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadTag4Body (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

private theorem codecWorld_fn_read_addr32 {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_addr32" ["s"]
      (elabNatExpr (CodecPrimSpec.codecReadAddr32Body .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

private theorem codecWorld_fn_read_bytes_slice {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::read_bytes_slice" ["n", "s"]
      (elabNatExpr (CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

private theorem codecWorld_fn_skip_bytes_n {w : World F} (hW : CodecPrimSpec.CodecPrimWorld w) :
    WorldHasFn w "IxCodec::skip_bytes_n" ["n", "s"]
      (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
  codecWorld_fn_of_mem hW (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_u64_le {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "read_u64_le") [a0, a1] =
      .ok ([], [("n", a0), ("s", a1)], vCodecReadU64LeBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.head _) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag_u64_add {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag_u64_add") [a0, a1] =
      .ok ([], [("h", a0), ("s", a1)], vCodecReadTagU64AddBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.head _)) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag_wide {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 a2 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag_wide") [a0, a1, a2] =
      .ok ([], [("c", a0), ("h", a1), ("s", a2)], vCodecReadTagWideBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.head _))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag_tail {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 a2 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag_tail") [a0, a1, a2] =
      .ok ([], [("q", a0), ("h", a1), ("s", a2)], vCodecReadTagTailBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.head _)))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag0 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag0") [a0] =
      .ok ([], [("s", a0)], vCodecReadTag0BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag2 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag2") [a0] =
      .ok ([], [("s", a0)], vCodecReadTag2BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_tag4 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_tag4") [a0] =
      .ok ([], [("s", a0)], vCodecReadTag4BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_addr32 {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 : SourceValue F) :
    w.prepare (vCodecQual d "read_addr32") [a0] =
      .ok ([], [("s", a0)], vCodecReadAddr32BodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_skip_bytes_n {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "skip_bytes_n") [a0, a1] =
      .ok ([], [("n", a0), ("s", a1)], vCodecSkipBytesNBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_prep_read_bytes_slice {w : World F} {d : DataByteListDesc}
    (hVC : VCodecWorld w d) (a0 a1 : SourceValue F) :
    w.prepare (vCodecQual d "read_bytes_slice") [a0, a1] =
      .ok ([], [("n", a0), ("s", a1)], vCodecReadBytesSliceBodyF d) :=
  vCodecWorld_prep_of_mem hVC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) rfl

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_u64_le {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_u64_le") ["n", "s"] (vCodecReadU64LeBodyF d) :=
  hVC.hasFn _ (.head _)

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag_u64_add {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag_u64_add") ["h", "s"] (vCodecReadTagU64AddBodyF d) :=
  hVC.hasFn _ (.tail _ (.head _))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag_wide {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag_wide") ["c", "h", "s"] (vCodecReadTagWideBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.head _)))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag_tail {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag_tail") ["q", "h", "s"] (vCodecReadTagTailBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.head _))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag0 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag0") ["s"] (vCodecReadTag0BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag2 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag2") ["s"] (vCodecReadTag2BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_tag4 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_tag4") ["s"] (vCodecReadTag4BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_addr32 {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_addr32") ["s"] (vCodecReadAddr32BodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_skip_bytes_n {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "skip_bytes_n") ["n", "s"] (vCodecSkipBytesNBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

omit [DecidableEq F] in
private theorem vCodecWorld_hasFn_read_bytes_slice {w : World F} {d : DataByteListDesc} (hVC : VCodecWorld w d) :
    WorldHasFn w (vCodecQual d "read_bytes_slice") ["n", "s"] (vCodecReadBytesSliceBodyF d) :=
  hVC.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

private theorem evalExprN_u8ToF_to_fromF_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {nm : String} {b : UInt8}
    {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS)
    (hu8 : U8FromFieldSpec wD)
    (hfS : locS.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
    (hfD : locD.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
    (ev : EvalExprN wS depth [] locS (u8ToFF (.var nm)) hS rS hS') :
    hS' = hS ∧ rS = .field (b.toNat : F) ∧
      EvalExprN wD depth [] locD (u8FromFF (.var nm)) hD (.field (b.toNat : F)) hD := by
  obtain ⟨d0, v, _, hlt, evV, cal⟩ := KernelPrimSpec.evalExprN_call1_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS evV
  obtain ⟨rfl, rfl⟩ := hbase.u8_to_field _ _ _ _ cal.toEvalFn
  exact ⟨rfl, rfl, .call (Nat.zero_lt_of_lt hlt) (.cons (.var hfD) .nil) (hu8.eval_depth0 b hD)⟩

private theorem evalExprN_pack2_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {s0 s1 : String} {b0 b1 : UInt8}
    {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack2FF (u8ToFF (.var s0)) (u8ToFF (.var s1))) hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD (pack2FF (u8FromFF (.var s0)) (u8FromFF (.var s1))) hD rS hD := by
  obtain ⟨v0, v1, _, e0, e1, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, rfl, d0⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS0 hfD0 e0
  obtain ⟨vc, vb, _, ec, eb, hmul⟩ := Backward.evalExprN_binary_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, rfl, d1⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS1 hfD1 eb
  exact ⟨rfl, .binary d0 (.binary .literal d1 hmul) hop⟩

private theorem evalExprN_pack3_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {s0 s1 s2 : String} {b0 b1 b2 : UInt8}
    {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfS2 : locS.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfD2 : locD.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack3FF (u8ToFF (.var s0)) (u8ToFF (.var s1)) (u8ToFF (.var s2))) hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD
        (pack3FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2))) hD rS hD := by
  obtain ⟨v01, v2, _, e01, e2, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, d01⟩ := evalExprN_pack2_fwd hbase hu8 hfS0 hfD0 hfS1 hfD1 e01
  obtain ⟨vc, vb, _, ec, eb, hmul⟩ := Backward.evalExprN_binary_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, rfl, d2⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS2 hfD2 eb
  exact ⟨rfl, .binary d01 (.binary .literal d2 hmul) hop⟩

private theorem evalExprN_pack4_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F} {s0 s1 s2 s3 : String}
    {b0 b1 b2 b3 : UInt8} {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfS2 : locS.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfD2 : locD.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfS3 : locS.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (hfD3 : locD.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack4FF (u8ToFF (.var s0)) (u8ToFF (.var s1)) (u8ToFF (.var s2)) (u8ToFF (.var s3)))
      hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD
        (pack4FF (u8FromFF (.var s0)) (u8FromFF (.var s1))
          (u8FromFF (.var s2)) (u8FromFF (.var s3))) hD rS hD := by
  obtain ⟨v012, v3, _, e012, e3, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, d012⟩ := evalExprN_pack3_fwd hbase hu8 hfS0 hfD0 hfS1 hfD1 hfS2 hfD2 e012
  obtain ⟨vc, vb, _, ec, eb, hmul⟩ := Backward.evalExprN_binary_inv e3
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, rfl, d3⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS3 hfD3 eb
  exact ⟨rfl, .binary d012 (.binary .literal d3 hmul) hop⟩

private theorem evalExprN_pack7_fwd {wS wD : World F} {depth : Nat}
    {locS locD : Environment F Nat} {hS hS' hD : Heap F}
    {s0 s1 s2 s3 s4 s5 s6 : String} {b0 b1 b2 b3 b4 b5 b6 : UInt8} {rS : SourceValue F}
    (hbase : CodecPrimSpec.CodecPrimBaseContracts wS) (hu8 : U8FromFieldSpec wD)
    (hfS0 : locS.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfD0 : locD.find? (·.1 == s0) = some (s0, .field (b0.toNat : F)))
    (hfS1 : locS.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfD1 : locD.find? (·.1 == s1) = some (s1, .field (b1.toNat : F)))
    (hfS2 : locS.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfD2 : locD.find? (·.1 == s2) = some (s2, .field (b2.toNat : F)))
    (hfS3 : locS.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (hfD3 : locD.find? (·.1 == s3) = some (s3, .field (b3.toNat : F)))
    (hfS4 : locS.find? (·.1 == s4) = some (s4, .field (b4.toNat : F)))
    (hfD4 : locD.find? (·.1 == s4) = some (s4, .field (b4.toNat : F)))
    (hfS5 : locS.find? (·.1 == s5) = some (s5, .field (b5.toNat : F)))
    (hfD5 : locD.find? (·.1 == s5) = some (s5, .field (b5.toNat : F)))
    (hfS6 : locS.find? (·.1 == s6) = some (s6, .field (b6.toNat : F)))
    (hfD6 : locD.find? (·.1 == s6) = some (s6, .field (b6.toNat : F)))
    (ev : EvalExprN wS depth [] locS
      (pack7FF (u8ToFF (.var s0)) (u8ToFF (.var s1)) (u8ToFF (.var s2)) (u8ToFF (.var s3))
        (u8ToFF (.var s4)) (u8ToFF (.var s5)) (u8ToFF (.var s6))) hS rS hS') :
    hS' = hS ∧
      EvalExprN wD depth [] locD
        (pack7FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2))
          (u8FromFF (.var s3)) (u8FromFF (.var s4)) (u8FromFF (.var s5)) (u8FromFF (.var s6)))
        hD rS hD := by
  obtain ⟨v05, v6, _, e05, e6, hop6⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨v04, v5, _, e04, e5, hop5⟩ := Backward.evalExprN_binary_inv e05
  obtain ⟨v03, v4, _, e03, e4, hop4⟩ := Backward.evalExprN_binary_inv e04
  obtain ⟨rfl, d03⟩ := evalExprN_pack4_fwd hbase hu8 hfS0 hfD0 hfS1 hfD1 hfS2 hfD2 hfS3 hfD3 e03
  obtain ⟨vc4, vb4, _, ec4, eb4, hm4⟩ := Backward.evalExprN_binary_inv e4
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec4
  obtain ⟨rfl, rfl, d4⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS4 hfD4 eb4
  obtain ⟨vc5, vb5, _, ec5, eb5, hm5⟩ := Backward.evalExprN_binary_inv e5
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec5
  obtain ⟨rfl, rfl, d5⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS5 hfD5 eb5
  obtain ⟨vc6, vb6, _, ec6, eb6, hm6⟩ := Backward.evalExprN_binary_inv e6
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec6
  obtain ⟨rfl, rfl, d6⟩ := evalExprN_u8ToF_to_fromF_fwd hbase hu8 hfS6 hfD6 eb6
  exact ⟨rfl, .binary (.binary (.binary d03 (.binary .literal d4 hm4) hop4)
    (.binary .literal d5 hm5) hop5) (.binary .literal d6 hm6) hop6⟩

private theorem evalExprN_pack_val_field_sb {w : World F} {depth : Nat} {loc : Environment F Nat}
    {a b : Aiur.Generic.Expr F} {h h' : Heap F} {v : SourceValue F}
    (ev : EvalExprN w depth [] loc (.binary .add a b) h v h') :
    ∃ x : F, v = .field x := by
  obtain ⟨v1, v2, _, _, _, hop⟩ := Backward.evalExprN_binary_inv ev
  cases v1 <;> cases v2 <;> simp [evalBinOp] at hop
  exact ⟨_, hop.symm⟩


end VCodecMirrors

end IxCC.AiurBackend.StreamElimStageB
