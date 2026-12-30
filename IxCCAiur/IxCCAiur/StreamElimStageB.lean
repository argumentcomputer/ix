import IxCCAiur.StreamElimBridge
import IxCCAiur.StreamElimStageBFwd
import IxCCAiur.StreamElimStageBBwd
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
   WorldRelAgreeOn evalFnN_rel_shadow U8FromFieldSpec u8FromFieldSpec_of_check
   checkU8FromFieldMap F13StageASpec checkF13StageA discoverF13StageASpec?
   virtualToStream64Name virtualToStream64Body bound_call_blake3_hash_words
   StreamWorldBridgeN RetShape RetSafety checkCombinedRetSafetyMap
   computeCombinedRetSafetyMap retCertGuaranteesNoD retCertUncondSafe
   evalFnN_ret_shape_unfusedWorldExcept evalFnN_ret_valNoStreamOrD_unfusedWorldExcept
   enumClosureNoD computeNoDEnums absTyNoDClosed absTyNoDClosedList
   collectStageAExtCalls collectProgSubNames subworldPred
   blake3LibraryWorld_transfer exprHintsFieldOnly)
open IxCC.AiurBackend.BoundLink (DigestWordsLayout)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow BigSlotBridge
   DigestWordsInLayout ParseTagNLayout ParseAddrWordsLayout
   ParseBytesLayout SkipResLayout DataByteListLayout
   StreamInBridge StreamOutBridge firDigestWordsNat unpackDigestWordsBody
   wrapWords8Body mkTagResultBody)

/-! ## Section 3: `StageBSpec`, `virtualOrigWorldAB`, Discovery, & Decidable Checker -/

section StageBSpecsAndWorld

variable {F : Type} [Field F] [DecidableEq F]

/-- Adapted TagN result struct descriptor for Stage A × Stage B (`rest` is `d.enumName` in
`lpOrig` and `Bytes::Stream` in `fnsRun`). -/
structure StageBTagDesc where
  enumName      : String
  mkCtor        : String
  hasFlag       : Bool
  okKind        : CodecPrimLink.BoolRepKind
  splitTagToU32 : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Adapted `ParseAddrWords` result struct descriptor for Stage A × Stage B. -/
structure StageBAddrDesc where
  enumName  : String
  mkCtor    : String
  okKind    : CodecPrimLink.BoolRepKind
  wordsKind : CodecPrimLink.Words8RepKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Adapted `ParseBytes` result struct descriptor for Stage A × Stage B. -/
structure StageBBytesDesc where
  enumName : String
  mkCtor   : String
  okKind   : CodecPrimLink.BoolRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Adapted `SkipRes` result struct descriptor for Stage A × Stage B. -/
structure StageBSkipDesc where
  enumName : String
  mkCtor   : String
  okKind   : CodecPrimLink.BoolRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

/-- All 9 Stage B stream-typed bindings handled natively across Stage A (`ByteList → Bytes::Stream`). -/
inductive StageBOpKind where
  | digestToStream (dw : BytesPrimLink.DigestWordsDesc)
  | prependDigest  (dw : BytesPrimLink.DigestWordsDesc)
  | writeU32Le
  | readTag0       (td? : Option StageBTagDesc)
  | readTag2       (td? : Option StageBTagDesc)
  | readTag4       (td? : Option StageBTagDesc)
  | readAddr32     (ad? : Option StageBAddrDesc)
  | readBytesSlice (bd? : Option StageBBytesDesc)
  | skipBytesN     (sd? : Option StageBSkipDesc)
  deriving BEq, DecidableEq, Repr

/-- Specification of one Stage B stream-typed bound function in `(lpOrig, fnsRun)`. -/
structure StageBSpec where
  fnName : String
  params : List String
  kind   : StageBOpKind
  deriving BEq, DecidableEq, Repr

def StageBOpKind.needsBytesPrim : StageBOpKind → Bool
  | .digestToStream _ | .prependDigest _ => true
  | _ => false

def StageBOpKind.needsCodecPrim : StageBOpKind → Bool
  | .digestToStream _ | .prependDigest _ => false
  | _ => true

def stageBUnpackDigestE (dw : BytesPrimLink.DigestWordsDesc) (pfx : String) (e : Expr)
    (k : Expr → Expr) : Expr :=
  let scr := if dw.boxed then .load e else e
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  matchE scr
    [ (.construct (.named dw.enumName []) dw.ctorName (vs.map .bind),
       k (.array (vs.map vE))) ]

def stageBUnpackDigestF (dw : BytesPrimLink.DigestWordsDesc) (pfx : String)
    (e : Aiur.Generic.Expr F) (k : Aiur.Generic.Expr F → Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  let scr := if dw.boxed then .load e else e
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  .matchValue scr
    [ (.construct (.named (qualified dw.enumName) []) dw.ctorName (vs.map .bind),
       k (.array (vs.map .var))) ]

def stageBWrapBoolE (k : CodecPrimLink.BoolRepKind) (e : Expr) : Expr :=
  match k with
  | .field => e
  | .boolEnum bd =>
    matchE e
      [ (.literal 0, .construct bd.enumName (some []) bd.falseCtor [])
      , (.wildcard, .construct bd.enumName (some []) bd.trueCtor []) ]

def stageBWrapBoolF (k : CodecPrimLink.BoolRepKind) (e : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
  match k with
  | .field => e
  | .boolEnum bd =>
    .matchValue e
      [ (.literal 0, .construct (qualified bd.enumName) (some []) bd.falseCtor [])
      , (.wildcard, .construct (qualified bd.enumName) (some []) bd.trueCtor []) ]

def stageBWrapWords8E (k : CodecPrimLink.Words8RepKind) (wsVar : String) : Expr :=
  match k with
  | .array8 => vE wsVar
  | .digestStruct dd =>
    letE "_c_w0" (.index (vE wsVar) 0) <|
    letE "_c_w1" (.index (vE wsVar) 1) <|
    letE "_c_w2" (.index (vE wsVar) 2) <|
    letE "_c_w3" (.index (vE wsVar) 3) <|
    letE "_c_w4" (.index (vE wsVar) 4) <|
    letE "_c_w5" (.index (vE wsVar) 5) <|
    letE "_c_w6" (.index (vE wsVar) 6) <|
    letE "_c_w7" (.index (vE wsVar) 7) <|
    .construct dd.enumName (some []) dd.mkCtor
      [vE "_c_w0", vE "_c_w1", vE "_c_w2", vE "_c_w3",
       vE "_c_w4", vE "_c_w5", vE "_c_w6", vE "_c_w7"]

def stageBWrapWords8F (k : CodecPrimLink.Words8RepKind) (wsVar : String) :
    Aiur.Generic.Expr F :=
  match k with
  | .array8 => .var wsVar
  | .digestStruct dd =>
    .letValue (.bind "_c_w0") (.index (.var wsVar) 0) <|
    .letValue (.bind "_c_w1") (.index (.var wsVar) 1) <|
    .letValue (.bind "_c_w2") (.index (.var wsVar) 2) <|
    .letValue (.bind "_c_w3") (.index (.var wsVar) 3) <|
    .letValue (.bind "_c_w4") (.index (.var wsVar) 4) <|
    .letValue (.bind "_c_w5") (.index (.var wsVar) 5) <|
    .letValue (.bind "_c_w6") (.index (.var wsVar) 6) <|
    .letValue (.bind "_c_w7") (.index (.var wsVar) 7) <|
    .construct (qualified dd.enumName) (some []) dd.mkCtor
      [.var "_c_w0", .var "_c_w1", .var "_c_w2", .var "_c_w3",
       .var "_c_w4", .var "_c_w5", .var "_c_w6", .var "_c_w7"]

def stageBTagContE (td : StageBTagDesc) (fromFlagVar : Bool) : Expr :=
  let mkOut (loVar hiVar : String) : Expr :=
    letE "_c_ok_b" (stageBWrapBoolE td.okKind (vE "_c_ok")) <|
    letE "_c_rest_w" (vE "_c_rest") <|
    if fromFlagVar then
      .construct td.enumName (some []) td.mkCtor
        [vE "_c_ok_b", vE "_c_flag", vE loVar, vE hiVar, vE "_c_rest_w"]
    else if td.hasFlag then
      letE "_c_fl0" (litE 0) <|
      .construct td.enumName (some []) td.mkCtor
        [vE "_c_ok_b", vE "_c_fl0", vE loVar, vE hiVar, vE "_c_rest_w"]
    else
      .construct td.enumName (some []) td.mkCtor
        [vE "_c_ok_b", vE loVar, vE hiVar, vE "_c_rest_w"]
  if td.splitTagToU32 then
    .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
      (callE "IxCodec::split_56_8_to_32_32" [vE "_c_lo", vE "_c_hi"])
      (mkOut "_c_lo32" "_c_hi32")
  else mkOut "_c_lo" "_c_hi"

def stageBTagContF (td : StageBTagDesc) (fromFlagVar : Bool) : Aiur.Generic.Expr F :=
  let mkOut (loVar hiVar : String) : Aiur.Generic.Expr F :=
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    if fromFlagVar then
      .construct (qualified td.enumName) (some []) td.mkCtor
        [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
    else if td.hasFlag then
      .letValue (.bind "_c_fl0") (.literal 0) <|
      .construct (qualified td.enumName) (some []) td.mkCtor
        [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
    else
      .construct (qualified td.enumName) (some []) td.mkCtor
        [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]
  if td.splitTagToU32 then
    .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
      (.call "IxCodec::split_56_8_to_32_32" (some []) [.var "_c_lo", .var "_c_hi"])
      (mkOut "_c_lo32" "_c_hi32")
  else mkOut "_c_lo" "_c_hi"

/-- Exact zero-copy Stage-A+B body emitted in `fnsRun` for `spec` (zero stream adapters!). -/
def StageBSpec.expectedRunBody (spec : StageBSpec) : Option Expr :=
  match spec.kind, spec.params with
  | .digestToStream dw, [dNm] =>
    some (stageBUnpackDigestE dw "d" (vE dNm) fun ed => callE "BytesPrim::digest_to_stream" [ed])
  | .prependDigest dw, [dNm, tNm] =>
    some (stageBUnpackDigestE dw "d" (vE dNm) fun ed =>
      callE "BytesPrim::prepend_digest" [ed, vE tNm])
  | .writeU32Le, [wNm, tNm] =>
    some (callE "IxCodec::write_u32_le" [vE wNm, vE tNm])
  | .readTag0 none, [sNm] => some (callE "IxCodec::read_tag0" [vE sNm])
  | .readTag0 (some td), [sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (callE "IxCodec::read_tag0" [vE sNm]) (stageBTagContE td false))
  | .readTag2 none, [sNm] => some (callE "IxCodec::read_tag2" [vE sNm])
  | .readTag2 (some td), [sNm] =>
    if !td.hasFlag then none
    else some (.letValue
      (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (callE "IxCodec::read_tag2" [vE sNm]) (stageBTagContE td true))
  | .readTag4 none, [sNm] => some (callE "IxCodec::read_tag4" [vE sNm])
  | .readTag4 (some td), [sNm] =>
    if !td.hasFlag then none
    else some (.letValue
      (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (callE "IxCodec::read_tag4" [vE sNm]) (stageBTagContE td true))
  | .readAddr32 none, [sNm] => some (callE "IxCodec::read_addr32" [vE sNm])
  | .readAddr32 (some ad), [sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
      (callE "IxCodec::read_addr32" [vE sNm]) <|
      letE "_c_ok_b" (stageBWrapBoolE ad.okKind (vE "_c_ok")) <|
      letE "_c_ws_w" (stageBWrapWords8E ad.wordsKind "_c_ws") <|
      letE "_c_rest_w" (vE "_c_rest") <|
      .construct ad.enumName (some []) ad.mkCtor [vE "_c_ok_b", vE "_c_ws_w", vE "_c_rest_w"])
  | .readBytesSlice none, [nNm, sNm] => some (callE "IxCodec::read_bytes_slice" [vE nNm, vE sNm])
  | .readBytesSlice (some bd), [nNm, sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
      (callE "IxCodec::read_bytes_slice" [vE nNm, vE sNm]) <|
      letE "_c_ok_b" (stageBWrapBoolE bd.okKind (vE "_c_ok")) <|
      letE "_c_sl_w" (vE "_c_sl") <|
      letE "_c_rest_w" (vE "_c_rest") <|
      .construct bd.enumName (some []) bd.mkCtor [vE "_c_ok_b", vE "_c_sl_w", vE "_c_rest_w"])
  | .skipBytesN none, [nNm, sNm] => some (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm])
  | .skipBytesN (some sd), [nNm, sNm] =>
    some (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
      (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm]) <|
      letE "_c_ok_b" (stageBWrapBoolE sd.okKind (vE "_c_ok")) <|
      letE "_c_rest_w" (vE "_c_rest") <|
      .construct sd.enumName (some []) sd.mkCtor [vE "_c_ok_b", vE "_c_rest_w"])
  | _, _ => none

/-- Proof-only `DataByteList` virtual body installed in `virtualOrigWorldAB` for `spec`
(exact depth `dOrig = dOpt`, zero traversal of untouched tails!). -/
def StageBSpec.virtualOrigBodyF (d : DataByteListDesc) (spec : StageBSpec) : Aiur.Generic.Expr F :=
  match spec.kind, spec.params with
  | .digestToStream dw, [dNm] =>
    stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (dataNilF d)
  | .prependDigest dw, [dNm, tNm] =>
    stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (.var tNm)
  | .writeU32Le, [wNm, tNm] =>
    vPrependWord4F d "_sb_u32" (.var wNm) (.var tNm)
  | .readTag0 none, [sNm] => .call (vCodecQual d "read_tag0") (some []) [.var sNm]
  | .readTag0 (some td), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (.call (vCodecQual d "read_tag0") (some []) [.var sNm]) (stageBTagContF td false)
  | .readTag2 none, [sNm] => .call (vCodecQual d "read_tag2") (some []) [.var sNm]
  | .readTag2 (some td), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (.call (vCodecQual d "read_tag2") (some []) [.var sNm]) (stageBTagContF td true)
  | .readTag4 none, [sNm] => .call (vCodecQual d "read_tag4") (some []) [.var sNm]
  | .readTag4 (some td), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
      (.call (vCodecQual d "read_tag4") (some []) [.var sNm]) (stageBTagContF td true)
  | .readAddr32 none, [sNm] => .call (vCodecQual d "read_addr32") (some []) [.var sNm]
  | .readAddr32 (some ad), [sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
      (.call (vCodecQual d "read_addr32") (some []) [.var sNm]) <|
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF ad.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_ws_w") (stageBWrapWords8F ad.wordsKind "_c_ws") <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    .construct (qualified ad.enumName) (some []) ad.mkCtor
      [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]
  | .readBytesSlice none, [nNm, sNm] =>
    .call (vCodecQual d "read_bytes_slice") (some []) [.var nNm, .var sNm]
  | .readBytesSlice (some bd), [nNm, sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
      (.call (vCodecQual d "read_bytes_slice") (some []) [.var nNm, .var sNm]) <|
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF bd.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_sl_w") (.var "_c_sl") <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    .construct (qualified bd.enumName) (some []) bd.mkCtor
      [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]
  | .skipBytesN none, [nNm, sNm] =>
    .call (vCodecQual d "skip_bytes_n") (some []) [.var nNm, .var sNm]
  | .skipBytesN (some sd), [nNm, sNm] =>
    .letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
      (.call (vCodecQual d "skip_bytes_n") (some []) [.var nNm, .var sNm]) <|
    .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
    .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
    .construct (qualified sd.enumName) (some []) sd.mkCtor [.var "_c_ok_b", .var "_c_rest_w"]
  | _, _ => .literal 0

/-- **Unified Stage A × Stage B Virtual Original World (`virtualOrigWorldAB`):**
strict generalization of `StreamElimBridge.virtualOrigWorld` that additionally installs:
- the 10 proof-only `DataByteList` `IxCodec` mirrors (`vCodecFns d`), and
- every `spec ∈ stageBSpecs` mapped to `spec.virtualOrigBodyF d`! -/
def virtualOrigWorldAB (wOpt : World F) (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) : World F where
  prepare nm args :=
    if nm == qualified (virtualToStream64Name d) then
      match args with
      | [v] => .ok ([], [("xs", v)], StreamElimBridge.virtualToStream64Body d)
      | _ => .error (.unboundVariable nm)
    else if (match f13Spec? with | some spec => nm == qualified spec.fnName | none => false) then
      match f13Spec?, args with
      | some spec, [v] => .ok ([], [(spec.argNm, v)], StreamElimBridge.virtualF13Body F d spec)
      | _, _ => .error (.unboundVariable nm)
    else
      match (vCodecFns (F := F) d).find? (fun e => nm == e.1) with
      | some (_, ps, body) =>
        if args.length == ps.length then .ok ([], ps.zip args, body)
        else .error (.unboundVariable nm)
      | none =>
        match stageBSpecs.find? (fun sp => nm == qualified sp.fnName) with
        | some sp =>
          if args.length == sp.params.length then
            .ok ([], sp.params.zip args, sp.virtualOrigBodyF d)
          else .error (.unboundVariable nm)
        | none =>
          match lpOrig.program.functions.find?
              (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
          | some f =>
            if args.length == f.params.length then
              .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
            else .error (.unboundVariable nm)
          | none => wOpt.prepare nm args
  typed := wOpt.typed
  constant := wOpt.constant
  constDepth := wOpt.constDepth

/-- Predicate identifying `"Prog::"` names overridden by `virtualOrigWorldAB` (strictly excluded
from `subNames`). -/
def isExcludedVirtualProgNameAB (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) (nm : String) : Bool :=
  StreamElimBridge.isExcludedVirtualProgName lpOrig d boundNames f13Spec? nm ||
  (vCodecSuffixes.any fun sfx => nm == vCodecQual d sfx) ||
  (stageBSpecs.any fun sp => nm == qualified sp.fnName)

/-- Decidable check that `subNames` is closed under all calls in `fnsRun` and completely disjoint
from all `virtualOrigWorldAB`-overridden `"Prog::"` symbols. -/
def checkProgSubClosedAB (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) (subNames : List String) : Bool :=
  subNames.all (fun nm => !isExcludedVirtualProgNameAB lpOrig d boundNames f13Spec? stageBSpecs nm) &&
  fnsRun.all (fun f => !subNames.contains (qualified f.name) ||
    StreamElimBridge.exprCallsInSub subNames (qualifyExpr f.body))

/-- Safe unqualified enum-name predicate (`≠ d.enumName`, no `"::"`, no `'$'`). -/
def safeStageBEnumName (d : DataByteListDesc) (en : String) : Bool :=
  (en != d.enumName) && !hasDoubleColon en.toList && !en.toList.contains '$'

/-- Check a `BoolRepKind` enum declaration against `lpOrig.program.enums`. -/
def checkStageBBoolRep (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (k : CodecPrimLink.BoolRepKind) (t : Lower.Ty) : Bool :=
  match k with
  | .field => t == .field
  | .boolEnum bd =>
    safeStageBEnumName d bd.enumName &&
    (t == .named bd.enumName []) &&
    match enums.find? (·.name == bd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      (match ed.constructors.find? (·.name == bd.falseCtor) with
       | some c => c.fields.isEmpty
       | none => false) &&
      (match ed.constructors.find? (·.name == bd.trueCtor) with
       | some c => c.fields.isEmpty
       | none => false)
    | none => false

/-- Check a `Words8RepKind` declaration against `lpOrig.program.enums`. -/
def checkStageBWords8Rep (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (k : CodecPrimLink.Words8RepKind) (t : Lower.Ty) : Bool :=
  match k with
  | .array8 => t == .array .field 8
  | .digestStruct dd =>
    safeStageBEnumName d dd.enumName &&
    (t == .named dd.enumName []) &&
    match enums.find? (·.name == dd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == dd.mkCtor) with
      | some c => c.fields == List.replicate 8 .field
      | none => false
    | none => false

/-- Check a `BytesPrimLink.DigestWordsDesc` input parameter against `lpOrig.program.enums`. -/
def checkStageBDigestIn (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (dw : BytesPrimLink.DigestWordsDesc) (t : Lower.Ty) : Bool :=
  safeStageBEnumName d dw.enumName &&
  (t == if dw.boxed then .ptr (.named dw.enumName []) else .named dw.enumName []) &&
  match enums.find? (·.name == dw.enumName) with
  | some ed =>
    ed.typeParams.isEmpty &&
    match ed.constructors with
    | [c] => c.name == dw.ctorName && c.fields == List.replicate 8 .field
    | _ => false
  | none => false

/-- Check that a parameter name does not collide with Stage B / virtual temporary prefixes. -/
def safeStageBParamName (nm : String) : Bool :=
  !strHasPrefix "_sb_" nm && !strHasPrefix "_bp_" nm &&
  !strHasPrefix "_c_" nm && !strHasPrefix "_v_" nm

/-- Check `fOrig.params` and `fOrig.result` in `lpOrig` for a `StageBSpec`. -/
def checkStageBOrigSig (enums : List Aiur.Generic.EnumDecl) (d : DataByteListDesc)
    (spec : StageBSpec) (fOrig : Fn) : Bool :=
  let dTy : Lower.Ty := .named d.enumName []
  (fOrig.params.map Prod.fst == spec.params) &&
  spec.params.all safeStageBParamName &&
  decide spec.params.Nodup &&
  match spec.kind, fOrig.params with
  | .digestToStream dw, [(_, dT)] =>
    checkStageBDigestIn enums d dw dT && (fOrig.result == dTy)
  | .prependDigest dw, [(_, dT), (_, tT)] =>
    checkStageBDigestIn enums d dw dT && (tT == dTy) && (fOrig.result == dTy)
  | .writeU32Le, [(_, wT), (_, tT)] =>
    (wT == .field) && (tT == dTy) && (fOrig.result == dTy)
  | .readTag0 none, [(_, sT)] =>
    (sT == dTy) && (fOrig.result == .tuple [.field, .field, .field, dTy])
  | .readTag0 (some td), [(_, sT)] =>
    (sT == dTy) && safeStageBEnumName d td.enumName && (fOrig.result == .named td.enumName []) &&
    match enums.find? (·.name == td.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == td.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, .field, .field, tR] => !td.hasFlag && checkStageBBoolRep enums d td.okKind tOk && (tR == dTy)
        | [tOk, .field, .field, .field, tR] => td.hasFlag && checkStageBBoolRep enums d td.okKind tOk && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .readTag2 none, [(_, sT)] | .readTag4 none, [(_, sT)] =>
    (sT == dTy) && (fOrig.result == .tuple [.field, .field, .field, .field, dTy])
  | .readTag2 (some td), [(_, sT)] | .readTag4 (some td), [(_, sT)] =>
    (sT == dTy) && td.hasFlag && safeStageBEnumName d td.enumName &&
    (fOrig.result == .named td.enumName []) &&
    match enums.find? (·.name == td.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == td.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, .field, .field, .field, tR] => checkStageBBoolRep enums d td.okKind tOk && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .readAddr32 none, [(_, sT)] =>
    (sT == dTy) && (fOrig.result == .tuple [.field, .array .field 8, dTy])
  | .readAddr32 (some ad), [(_, sT)] =>
    (sT == dTy) && safeStageBEnumName d ad.enumName && (fOrig.result == .named ad.enumName []) &&
    match enums.find? (·.name == ad.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == ad.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, tW, tR] =>
          checkStageBBoolRep enums d ad.okKind tOk &&
          checkStageBWords8Rep enums d ad.wordsKind tW &&
          (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .readBytesSlice none, [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && (fOrig.result == .tuple [.field, dTy, dTy])
  | .readBytesSlice (some bd), [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && safeStageBEnumName d bd.enumName &&
    (fOrig.result == .named bd.enumName []) &&
    match enums.find? (·.name == bd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == bd.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, tSl, tR] =>
          checkStageBBoolRep enums d bd.okKind tOk && (tSl == dTy) && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | .skipBytesN none, [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && (fOrig.result == .tuple [.field, dTy])
  | .skipBytesN (some sd), [(_, nT), (_, sT)] =>
    (nT == .field) && (sT == dTy) && safeStageBEnumName d sd.enumName &&
    (fOrig.result == .named sd.enumName []) &&
    match enums.find? (·.name == sd.enumName) with
    | some ed =>
      ed.typeParams.isEmpty &&
      match ed.constructors.find? (·.name == sd.mkCtor) with
      | some c =>
        match c.fields with
        | [tOk, tR] => checkStageBBoolRep enums d sd.okKind tOk && (tR == dTy)
        | _ => false
      | none => false
    | none => false
  | _, _ => false

/-- Complete decidable check of one `StageBSpec` against `(lpOrig, fnsRun, d, boundNames, f13Spec?)`. -/
def checkStageBSpec (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String)
    (f13Spec? : Option F13StageASpec) (spec : StageBSpec) : Bool :=
  boundNames.contains spec.fnName &&
  (spec.fnName != virtualToStream64Name d) &&
  !(vCodecLocalNames d).contains spec.fnName &&
  (match f13Spec? with | some f13 => spec.fnName != f13.fnName | none => true) &&
  (match lpOrig.program.functions.find? (·.name == spec.fnName) with
   | none => false
   | some fOrig => checkStageBOrigSig lpOrig.program.enums d spec fOrig) &&
  (match fnsRun.find? (·.name == spec.fnName), spec.expectedRunBody with
   | some fRun, some expBody =>
     (fRun.params.map Prod.fst == spec.params) && (fRun.body == expBody)
   | _, _ => false)

/-- Decidable check that every non-`f13`, non-`StageB` bound function in `lpOrig` is `D`-free on
all params and result, lies in `subNames`, and is certified `ValNoStreamOrD`-returning in `cert`. -/
def checkBoundNonSpecialStageAB (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (closed boundNames subNames : List String) (cert : List (String × RetSafety))
    (f13Spec? : Option F13StageASpec) (stageBSpecs : List StageBSpec) : Bool :=
  lpOrig.program.functions.all fun f =>
    if !boundNames.contains f.name then true
    else if (match f13Spec? with | some spec => f.name == spec.fnName | none => false) then true
    else if stageBSpecs.any (·.fnName == f.name) then true
    else
      absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) &&
      absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) &&
      subNames.contains (qualified f.name) &&
      retCertGuaranteesNoD cert (qualified f.name)

/-- Auto-discover all Stage B stream-typed bindings in `(lpOrig, fnsRun)` (all 9 ops, both
canonical and adapted monomorphic result structs). -/
def discoverStageBSpecs (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String)
    (f13Spec? : Option F13StageASpec) : List StageBSpec :=
  let enums := lpOrig.program.enums
  let dTy : Lower.Ty := .named d.enumName []
  let tryCand (fOrig : Fn) (kind : StageBOpKind) : Option StageBSpec :=
    let sp : StageBSpec := { fnName := fOrig.name, params := fOrig.params.map Prod.fst, kind }
    if checkStageBSpec lpOrig fnsRun d boundNames f13Spec? sp then some sp else none
  let findTag (split : Bool) (ty : Lower.Ty) : Option StageBTagDesc :=
    match CodecPrimLink.findParseTagNDesc enums ty with
    | some td =>
      match td.restKind with
      | .dataByteList dm =>
        if dm.enumName == d.enumName then
          some { enumName := td.enumName, mkCtor := td.mkCtor, hasFlag := td.hasFlag,
                 okKind := td.okKind, splitTagToU32 := split }
        else none
      | _ => none
    | none => none
  let findAddr (ty : Lower.Ty) : Option StageBAddrDesc :=
    match CodecPrimLink.findParseAddrWordsDesc enums ty with
    | some ad =>
      match ad.restKind with
      | .dataByteList dm =>
        if dm.enumName == d.enumName then
          some { enumName := ad.enumName, mkCtor := ad.mkCtor,
                 okKind := ad.okKind, wordsKind := ad.wordsKind }
        else none
      | _ => none
    | none => none
  let findBytes (ty : Lower.Ty) : Option StageBBytesDesc :=
    match CodecPrimLink.findParseBytesDesc enums ty with
    | some bd =>
      match bd.sliceKind, bd.restKind with
      | .dataByteList dm1, .dataByteList dm2 =>
        if dm1.enumName == d.enumName && dm2.enumName == d.enumName then
          some { enumName := bd.enumName, mkCtor := bd.mkCtor, okKind := bd.okKind }
        else none
      | _, _ => none
    | none => none
  let findSkip (ty : Lower.Ty) : Option StageBSkipDesc :=
    match CodecPrimLink.findSkipResDesc enums ty with
    | some sd =>
      match sd.restKind with
      | .dataByteList dm =>
        if dm.enumName == d.enumName then
          some { enumName := sd.enumName, mkCtor := sd.mkCtor, okKind := sd.okKind }
        else none
      | _ => none
    | none => none
  lpOrig.program.functions.filterMap fun fOrig =>
    if !boundNames.contains fOrig.name then none
    else if (match f13Spec? with | some f13 => fOrig.name == f13.fnName | none => false) then none
    else
      match fnsRun.find? (·.name == fOrig.name) with
      | none => none
      | some _ =>
        let cands : List StageBOpKind :=
          match fOrig.params with
          | [(_, t0)] =>
            if t0 == dTy then
              [ .readTag0 none, .readTag2 none, .readTag4 none, .readAddr32 none ] ++
              (match findTag true fOrig.result with
               | some td => [.readTag0 (some td), .readTag2 (some td), .readTag4 (some td)]
               | none => []) ++
              (match findTag false fOrig.result with
               | some td => [.readTag0 (some td), .readTag2 (some td), .readTag4 (some td)]
               | none => []) ++
              (match findAddr fOrig.result with
               | some ad => [.readAddr32 (some ad)]
               | none => [])
            else
              match BytesPrimLink.findDigestWordsDesc enums t0 with
              | some dw => [.digestToStream dw]
              | none => []
          | [(_, t0), (_, t1)] =>
            if t0 == .field && t1 == dTy then
              [ .writeU32Le, .readBytesSlice none, .skipBytesN none ] ++
              (match findBytes fOrig.result with | some bd => [.readBytesSlice (some bd)] | none => []) ++
              (match findSkip fOrig.result with | some sd => [.skipBytesN (some sd)] | none => [])
            else if t1 == dTy then
              match BytesPrimLink.findDigestWordsDesc enums t0 with
              | some dw => [.prependDigest dw]
              | none => []
            else []
          | _ => []
        cands.findSome? (tryCand fOrig)

/-- **Full Decidable Stage A × Stage B Bridge Checker (`checkStreamElimStageABBridge`):**
verifies EVERY hypothesis required to construct `StreamWorldBridgeN`, `BigLoweredWorld`,
`Blake3LibraryWorld`, `U8FromFieldSpec`, `VCodecWorld`, and `BigBoundHookBelow` on
`virtualOrigWorldAB` — strictly subsuming `checkStreamElimStageABridge` when `stageBSpecs = []`! -/
def checkStreamElimStageABBridge (s : Generic.Source F) (skip : List String)
    (lpOrig : LoweredProgram) (fnsRun : List Fn) (d : DataByteListDesc)
    (boundNames closed extSet subNames : List String)
    (cert : List (String × RetSafety)) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) : Bool :=
  canElimByteList d lpOrig.program &&
  enumClosureNoD d lpOrig.program.enums closed &&
  decide (lpOrig.program.functions.map (·.name)).Nodup &&
  decide (fnsRun.map (·.name)).Nodup &&
  decide (stageBSpecs.map (·.fnName)).Nodup &&
  lpOrig.program.functions.all (fun f =>
    f.name != virtualToStream64Name d && !(vCodecLocalNames d).contains f.name) &&
  fnsRun.all (fun f => !(vCodecLocalNames d).contains f.name) &&
  lpOrig.program.functions.all (fun f =>
    boundNames.contains f.name || exprHintsFieldOnly extSet f.body) &&
  extSet.all (fun nm => retCertGuaranteesNoD cert nm) &&
  checkCombinedRetSafetyMap s fnsRun d cert &&
  checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames &&
  checkBoundNonSpecialStageAB lpOrig d closed boundNames subNames cert f13Spec? stageBSpecs &&
  (match f13Spec? with
   | none => true
   | some spec =>
     checkF13StageA lpOrig fnsRun d closed boundNames cert spec &&
     !(vCodecLocalNames d).contains spec.fnName) &&
  stageBSpecs.all (checkStageBSpec lpOrig fnsRun d boundNames f13Spec?) &&
  checkU8FromFieldMap s &&
  !skip.contains "UInt8::from_field" &&
  (if stageBSpecs.any (fun sp => sp.kind.needsBytesPrim) then
     BytesPrimSpec.checkBytesPrimWorld s else true) &&
  (if stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) then
     CodecPrimSpec.checkCodecPrimWorld s else true) &&
  (if stageBSpecs.isEmpty then true else checkSkipNoStageBLib skip)

/-- Deterministically compute all Stage A × Stage B witnesses
`(closed, extSet, subNames, cert, f13Spec?, stageBSpecs)` from `(s, lpOrig, fnsRun, d, boundNames)`. -/
def computeStageABWitnesses (s : Generic.Source F) (lpOrig : LoweredProgram) (fnsRun : List Fn)
    (d : DataByteListDesc) (boundNames : List String) :
    List String × List String × List String × List (String × RetSafety) ×
      Option F13StageASpec × List StageBSpec :=
  let closed := computeNoDEnums d lpOrig.program.enums
  let extSet := collectStageAExtCalls lpOrig boundNames
  let f13Spec? := discoverF13StageASpec? lpOrig fnsRun d boundNames
  let stageBSpecs := discoverStageBSpecs lpOrig fnsRun d boundNames f13Spec?
  let nonSpecialBoundQ : List String :=
    (boundNames.filter fun nm =>
      (match f13Spec? with | some spec => nm != spec.fnName | none => true) &&
      !stageBSpecs.any (·.fnName == nm)).map qualified
  let subNames := collectProgSubNames fnsRun nonSpecialBoundQ
  let certSeeds := "Blake3::pack_digest" :: (extSet ++ nonSpecialBoundQ)
  let cert := computeCombinedRetSafetyMap s fnsRun d certSeeds
  (closed, extSet, subNames, cert, f13Spec?, stageBSpecs)

end StageBSpecsAndWorld

end IxCC.AiurBackend.StreamElimStageB
