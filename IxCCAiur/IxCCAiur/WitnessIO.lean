import IxCCAiur.WitnessIODefs
import Aiur.Library.U32
import Aiur.Library.List
import Aiur.Library.Bytes

/-! # Witness-Stream Ingress Modules, Relations & World Checkers (`IxCCAiur.WitnessIO`)

Core definitions, representation relations (`WordListRel`, `KzgInputRel`, `DataByteListRel`,
`byteListDecode`), Formal Aiur `StarkIO` / `KzgIO` / `IxVMIO` module ASTs, and decidable
world checkers. Soundness proofs live in `IxCCAiur.WitnessIOProofs` so non-proof compiler
and frontend modules do not pull `IxCCAiur.Backward` or heavy evaluation proofs. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.WitnessIO

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn vE litE letE seqE matchE callE addE subE assertion
   hasDoubleColon qualifyName qualifyExprF isPlainExpr isPlainList isPlainArms)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.World (checkNoFunction checkMap checkTable)
open IxCC.AiurBackend.Blake3Spec (byteStreamEnum bv w4 wv)

/-- Every natural byte in `bs` is strictly below `256`. -/
def isValidByteList (bs : List Nat) : Prop :=
  ∀ b ∈ bs, b < 256

/-- Canonical monomorphized enum symbol for `Lists::Node<UInt32::U32>`. -/
def wordStreamEnum : String :=
  (Aiur.Generic.Instance.mk "Lists::Node" [.array .field 4]).symbol

section Representations

variable {F : Type} [Field F]

/-- Canonical `Lists::List<UInt32::U32> = &Lists::Node<[Field; 4]>` relation on heap `h`. -/
abbrev WordListRel (h : Heap F) (ws : List UInt32) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList wordStreamEnum (fun _ w v => v = wv w) h ws ptr

/-- Flatten a list of little-endian 32-bit words into its exact `List UInt8` byte sequence. -/
def wordsToBytes (ws : List UInt32) : List UInt8 :=
  ws.flatMap fun w => (Blake3.Pure.wordBytes w).toList

/-- Canonical `KzgIO::Input = (Lists::List<UInt32::U32>, Field)` relation on heap `h`:
a word list `ws` paired with a leading byte offset `off < 4`, decoding to
`(wordsToBytes ws).drop off`. -/
def KzgInputRel (h : Heap F) (bs : List UInt8) (v : SourceValue F) : Prop :=
  ∃ (ws : List UInt32) (off : Nat) (ptr : SourceValue F),
    off < 4 ∧
    v = .tuple [ptr, .field (off : F)] ∧
    WordListRel h ws ptr ∧
    bs = (wordsToBytes ws).drop off

/-- Direct enum byte list representation for `Prog::D<id>` and `Prog::Bytes` on heap `h`:
`Nil` is `.construct enumName nilCtor []`, and `Cons b rest` is
`.construct enumName consCtor [.field b, .ptr (.enum enumName) addr]` where `h[addr]? = some tailVal`. -/
inductive DataByteListRel (enumName nilCtor consCtor : String) (h : Heap F) :
    List UInt8 → SourceValue F → Prop where
  | nil : DataByteListRel enumName nilCtor consCtor h [] (.construct enumName nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {addr : Nat} {tailVal : SourceValue F}
      (atAddr : h[addr]? = some tailVal)
      (tail : DataByteListRel enumName nilCtor consCtor h bs tailVal) :
      DataByteListRel enumName nilCtor consCtor h (b :: bs)
        (.construct enumName consCtor [.field (b.toNat : F), .ptr (.enum enumName) addr])

/-- Decode a pointer-linked `Bytes::Stream` (`Lists::List<UInt8::U8>`) value from `h`
into a Lean `List UInt8`, validating every byte is `< 256` under `toNat`. -/
def byteStreamDecode (toNat : F → Nat) (h : Heap F) :
    Nat → SourceValue F → Option (List UInt8)
  | 0, _ => none
  | fuel + 1, .ptr (.enum en) addr =>
    if en == byteStreamEnum then
      match h[addr]? with
      | some (.construct en' "Nil" []) =>
        if en' == byteStreamEnum then some [] else none
      | some (.construct en' "Cons" [.field x, tailPtr]) =>
        if en' == byteStreamEnum then
          let n := toNat x
          if n < 256 then
            (byteStreamDecode toNat h fuel tailPtr).map (UInt8.ofNat n :: ·)
          else none
        else none
      | _ => none
    else none
  | _ + 1, _ => none

/-- Decode a direct enum byte list (`Prog::D<id>` or `Prog::Bytes`) from `h`
into a Lean `List UInt8`, validating every byte is `< 256` under `toNat`. -/
def dataByteListDecode (enumName nilCtor consCtor : String) (toNat : F → Nat)
    (h : Heap F) : Nat → SourceValue F → Option (List UInt8)
  | 0, _ => none
  | _ + 1, .construct en ctor [] =>
    if en == enumName && ctor == nilCtor then some [] else none
  | fuel + 1, .construct en ctor [.field x, .ptr (.enum enTail) addr] =>
    if en == enumName && ctor == consCtor && enTail == enumName then
      let n := toNat x
      if n < 256 then
        match h[addr]? with
        | some tailVal =>
          (dataByteListDecode enumName nilCtor consCtor toNat h fuel tailVal).map
            (UInt8.ofNat n :: ·)
        | none => none
      else none
    else none
  | _ + 1, _ => none

/-- Unified computable byte-list decoder covering BOTH pointer-linked `Bytes::Stream`
(`&Lists::Node<UInt8::U8>`) and direct enum lists (`Prog::D<id>` / `Prog::Bytes`). -/
def byteListDecode (enumName nilCtor consCtor : String) (toNat : F → Nat)
    (h : Heap F) (fuel : Nat) (v : SourceValue F) : Option (List UInt8) :=
  match v with
  | .ptr _ _ => byteStreamDecode toNat h fuel v
  | .construct _ _ _ => dataByteListDecode enumName nilCtor consCtor toNat h fuel v
  | _ => none

end Representations

def wordListTy : Lower.Ty := .named "Lists::List" [u32Ty]

def kzgInputTy : Lower.Ty := .tuple [wordListTy, .field]

private def listNilE (elemTy : Lower.Ty) : Expr :=
  .store (.construct "Lists::Node" (some [elemTy]) "Nil" [])

private def listConsE (elemTy : Lower.Ty) (hd tl : Expr) : Expr :=
  .store (.construct "Lists::Node" (some [elemTy]) "Cons" [hd, tl])

private def starkIoRead1Arm (selfName : String) (elemTy : Lower.Ty) : Expr :=
  .letValue (.array [.bind "byte"])
    (.hint (.array .field 1) (.tuple [vE "channel", vE "idx"]) "stark.io.read1") <|
  letE "tail" (callE selfName [vE "channel", addE (vE "idx") (litE 1), subE (vE "len") (litE 1)]) <|
  listConsE elemTy (callE "UInt8::from_field" [vE "byte"]) (vE "tail")

private def starkIoRead8Arm (selfName : String) (elemTy : Lower.Ty) : Expr :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (.tuple [vE "channel", vE "idx"]) "stark.io.read8") <|
  .letValue (.tuple [.bind "c0", .bind "c1"]) (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  .letValue (.tuple [.bind "c2", .bind "c3"]) (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  .letValue (.tuple [.bind "c4", .bind "c5"]) (callE "UInt8::from_fields" [vE "b4", vE "b5"]) <|
  .letValue (.tuple [.bind "c6", .bind "c7"]) (callE "UInt8::from_fields" [vE "b6", vE "b7"]) <|
  letE "tail" (callE selfName [vE "channel", addE (vE "idx") (litE 8), subE (vE "len") (litE 8)]) <|
  listConsE elemTy (vE "c0") <|
  listConsE elemTy (vE "c1") <|
  listConsE elemTy (vE "c2") <|
  listConsE elemTy (vE "c3") <|
  listConsE elemTy (vE "c4") <|
  listConsE elemTy (vE "c5") <|
  listConsE elemTy (vE "c6") <|
  listConsE elemTy (vE "c7") (vE "tail")

private def starkIoReadStreamBody (selfName : String) (elemTy : Lower.Ty) : Expr :=
  let arm1 := starkIoRead1Arm selfName elemTy
  matchE (vE "len")
    [(.literal 0, listNilE elemTy),
     (.literal 1, arm1), (.literal 2, arm1), (.literal 3, arm1),
     (.literal 4, arm1), (.literal 5, arm1), (.literal 6, arm1), (.literal 7, arm1),
     (.wildcard, starkIoRead8Arm selfName elemTy)]

/-- `StarkIO::read_byte_stream(channel: Field, idx: Field, len: Field) -> Bytes::Stream`,
matching `MultiStark.Source.starkIO`'s exact channels (`"stark.io.read1"`, `"stark.io.read8"`)
and `UInt8::from_field` / `UInt8::from_fields` checked-byte validation. -/
def starkIoReadStreamFn : Fn :=
  { name := "read_byte_stream"
    params := [("channel", .field), ("idx", .field), ("len", .field)]
    result := byteStreamTy
    isInline := false
    body := starkIoReadStreamBody "read_byte_stream" u8Ty }

/-- `StarkIO::read_channel(channel: Field) -> Bytes::Stream`: queries `"stark.io.info"`
for `(idx, len)` and delegates to `StarkIO::read_byte_stream`. -/
def starkIoChannelFn : Fn :=
  { name := "read_channel"
    params := [("channel", .field)]
    result := byteStreamTy
    isInline := false
    body :=
      .letValue (.tuple [.bind "idx", .bind "len"])
        (.hint (.tuple [.field, .field]) (.tuple [vE "channel", litE 0]) "stark.io.info") <|
      callE "read_byte_stream" [vE "channel", vE "idx", vE "len"] }

/-- Formal Aiur module `StarkIO` exporting `read_byte_stream` and `read_channel`. -/
def starkIOModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "StarkIO"
      body := .definitions {
        program := { functions := [starkIoReadStreamFn, starkIoChannelFn] }
      }
    }] }

/-! ### `KzgIO` Ingress Functions (`"kzg.io.length"`, `"kzg.io.read4"`, `"kzg.io.read1"`, `"kzg.io.div"`) -/

private def kzgReadWordsBody (selfName : String) (elemTy : Lower.Ty) : Expr :=
  matchE (vE "remaining")
    [(.literal 0, listNilE elemTy),
     (.wildcard,
      letE "word"
        (callE "UInt32::from_fields"
          [.hint (.array .field 4) (.tuple [vE "channel", vE "offset"]) "kzg.io.read4"]) <|
      listConsE elemTy (vE "word")
        (callE selfName [vE "channel", subE (vE "remaining") (litE 1), addE (vE "offset") (litE 4)]))]

/-- `KzgIO::read_words(channel: Field, remaining: Field, offset: Field) -> Lists::List<UInt32::U32>`. -/
def kzgIoReadWordsFn : Fn :=
  { name := "read_words"
    params := [("channel", .field), ("remaining", .field), ("offset", .field)]
    result := wordListTy
    isInline := false
    body := kzgReadWordsBody "read_words" u32Ty }

/-- `KzgIO::read_byte(channel: Field, offset: Field) -> UInt8::U8`. -/
def kzgIoReadByteFn : Fn :=
  { name := "read_byte"
    params := [("channel", .field), ("offset", .field)]
    result := u8Ty
    isInline := true
    body := callE "UInt8::from_field"
      [.hint .field (.tuple [vE "channel", vE "offset"]) "kzg.io.read1"] }

/-- `KzgIO::split4(count: Field) -> (Field, Field)`: splits `count = 4 * words + lead`
with `lead ∈ {0, 1, 2, 3}` via `"kzg.io.div"`. -/
def kzgIoSplit4Fn : Fn :=
  { name := "split4"
    params := [("count", .field)]
    result := .tuple [.field, .field]
    isInline := false
    body :=
      letE "words" (.hint .field (.tuple [vE "count", litE 4]) "kzg.io.div") <|
      letE "lead" (subE (vE "count") (.binary .mul (litE 4) (vE "words"))) <|
      matchE (vE "lead")
        [(.literal 0, .tuple [vE "words", litE 0]),
         (.literal 1, .tuple [vE "words", litE 1]),
         (.literal 2, .tuple [vE "words", litE 2]),
         (.literal 3, .tuple [vE "words", litE 3])] }

private def kzgSizedChannelBody (splitName readWordsName readByteName : String) (elemTy : Lower.Ty) : Expr :=
  letE "length" (.hint .field (vE "channel") "kzg.io.length") <|
  seqE (.builtin (.assertEq (assertion "KZG input exceeds 64 MiB"))
    [callE "UInt32::less_than_fields" [vE "length", litE 67108865], litE 1]) <|
  .letValue (.tuple [.bind "words", .bind "lead"]) (callE splitName [vE "length"]) <|
  letE "zero" (callE "UInt8::from_field" [litE 0]) <|
  letE "input"
    (matchE (vE "lead")
      [(.literal 0, .tuple [callE readWordsName [vE "channel", vE "words", litE 0], litE 0]),
       (.literal 1,
        .tuple [listConsE elemTy
          (callE "UInt32::from_bytes"
            [.array [vE "zero", vE "zero", vE "zero", callE readByteName [vE "channel", litE 0]]])
          (callE readWordsName [vE "channel", vE "words", litE 1]), litE 3]),
       (.literal 2,
        .tuple [listConsE elemTy
          (callE "UInt32::from_bytes"
            [.array [vE "zero", vE "zero",
              callE readByteName [vE "channel", litE 0],
              callE readByteName [vE "channel", litE 1]]])
          (callE readWordsName [vE "channel", vE "words", litE 2]), litE 2]),
       (.literal 3,
        .tuple [listConsE elemTy
          (callE "UInt32::from_bytes"
            [.array [vE "zero",
              callE readByteName [vE "channel", litE 0],
              callE readByteName [vE "channel", litE 1],
              callE readByteName [vE "channel", litE 2]]])
          (callE readWordsName [vE "channel", vE "words", litE 3]), litE 1])]) <|
  .tuple [vE "input", vE "length"]

/-- `KzgIO::sized_channel(channel: Field) -> ((Lists::List<UInt32::U32>, Field), Field)`,
matching `MultiStark.Source.kzgIO`'s exact channels (`"kzg.io.length"`, `"kzg.io.div"`,
`"kzg.io.read1"`, `"kzg.io.read4"`), 64 MiB upper bound, and checked `UInt8`/`UInt32` validation. -/
def kzgIoSizedChannelFn : Fn :=
  { name := "sized_channel"
    params := [("channel", .field)]
    result := .tuple [kzgInputTy, .field]
    isInline := false
    body := kzgSizedChannelBody "split4" "read_words" "read_byte" u32Ty }

private def kzgReadWordsStreamBody (selfName : String) (elemTy : Lower.Ty) : Expr :=
  matchE (vE "remaining")
    [(.literal 0, listNilE elemTy),
     (.wildcard,
      letE "word"
        (callE "UInt32::from_fields"
          [.hint (.array .field 4) (.tuple [vE "channel", vE "offset"]) "kzg.io.read4"]) <|
      letE "bs" (callE "UInt32::to_bytes" [vE "word"]) <|
      letE "tail"
        (callE selfName [vE "channel", subE (vE "remaining") (litE 1), addE (vE "offset") (litE 4)]) <|
      listConsE elemTy (.index (vE "bs") 0) <|
      listConsE elemTy (.index (vE "bs") 1) <|
      listConsE elemTy (.index (vE "bs") 2) <|
      listConsE elemTy (.index (vE "bs") 3) (vE "tail"))]

/-- `KzgIO::read_words_stream(channel: Field, remaining: Field, offset: Field) -> Bytes::Stream`:
reads `remaining` 4-byte checked words via `"kzg.io.read4"` directly into a `Bytes::Stream`. -/
def kzgIoReadWordsStreamFn : Fn :=
  { name := "read_words_stream"
    params := [("channel", .field), ("remaining", .field), ("offset", .field)]
    result := byteStreamTy
    isInline := false
    body := kzgReadWordsStreamBody "read_words_stream" u8Ty }

private def kzgReadStreamBody (splitName readWordsStreamName readByteName : String) (elemTy : Lower.Ty) : Expr :=
  letE "length" (.hint .field (vE "channel") "kzg.io.length") <|
  seqE (.builtin (.assertEq (assertion "KZG input exceeds 64 MiB"))
    [callE "UInt32::less_than_fields" [vE "length", litE 67108865], litE 1]) <|
  .letValue (.tuple [.bind "words", .bind "lead"]) (callE splitName [vE "length"]) <|
  matchE (vE "lead")
    [(.literal 0, callE readWordsStreamName [vE "channel", vE "words", litE 0]),
     (.literal 1,
      letE "b0" (callE readByteName [vE "channel", litE 0]) <|
      letE "tail" (callE readWordsStreamName [vE "channel", vE "words", litE 1]) <|
      listConsE elemTy (vE "b0") (vE "tail")),
     (.literal 2,
      letE "b0" (callE readByteName [vE "channel", litE 0]) <|
      letE "b1" (callE readByteName [vE "channel", litE 1]) <|
      letE "tail" (callE readWordsStreamName [vE "channel", vE "words", litE 2]) <|
      listConsE elemTy (vE "b0") (listConsE elemTy (vE "b1") (vE "tail"))),
     (.literal 3,
      letE "b0" (callE readByteName [vE "channel", litE 0]) <|
      letE "b1" (callE readByteName [vE "channel", litE 1]) <|
      letE "b2" (callE readByteName [vE "channel", litE 2]) <|
      letE "tail" (callE readWordsStreamName [vE "channel", vE "words", litE 3]) <|
      listConsE elemTy (vE "b0") (listConsE elemTy (vE "b1") (listConsE elemTy (vE "b2") (vE "tail"))))]

/-- `KzgIO::read_stream(channel: Field) -> Bytes::Stream`: reads a KZG channel directly into a
checked `Bytes::Stream` (`Lists::List<UInt8::U8>`) ready for `Blake3::hash` or pure-Lean decoding. -/
def kzgIoReadStreamFn : Fn :=
  { name := "read_stream"
    params := [("channel", .field)]
    result := byteStreamTy
    isInline := false
    body := kzgReadStreamBody "split4" "read_words_stream" "read_byte" u8Ty }

/-- Formal Aiur module `KzgIO` exporting `read_words`, `read_byte`, `split4`, `sized_channel`,
`read_words_stream`, and `read_stream`. -/
def kzgIOModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "KzgIO"
      body := .definitions {
        program := {
          functions := [
            kzgIoReadWordsFn,
            kzgIoReadByteFn,
            kzgIoSplit4Fn,
            kzgIoSizedChannelFn,
            kzgIoReadWordsStreamFn,
            kzgIoReadStreamFn
          ]
        }
      }
    }] }

/-- Combined Formal Aiur witness-IO modules (`StarkIO` + `KzgIO`). -/
def witnessIOModules : Aiur.Modules.Program Nat :=
  starkIOModule.append kzgIOModule

/-! ### Plainness Proofs for All `StarkIO` / `KzgIO` Ingress Functions -/

section WorldContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- Elaborated body of `StarkIO::read_byte_stream` over `F`. -/
def starkIoReadStreamBodyF : Aiur.Generic.Expr F :=
  (starkIoReadStreamBody "StarkIO::read_byte_stream" .field).map (Nat.cast : Nat → F)

/-- Elaborated body of `StarkIO::read_channel` over `F`. -/
def starkIoChannelBodyF : Aiur.Generic.Expr F :=
  (Aiur.Generic.Expr.letValue (.tuple [.bind "idx", .bind "len"])
    (.hint (.tuple [.field, .field]) (.tuple [vE "channel", litE 0]) "stark.io.info")
    (callE "StarkIO::read_byte_stream" [vE "channel", vE "idx", vE "len"])).map (Nat.cast : Nat → F)

/-- Elaborated body of `KzgIO::read_words` over `F`. -/
def kzgIoReadWordsBodyF : Aiur.Generic.Expr F :=
  (kzgReadWordsBody "KzgIO::read_words" (.array .field 4)).map (Nat.cast : Nat → F)

/-- Elaborated body of `KzgIO::read_byte` over `F`. -/
def kzgIoReadByteBodyF : Aiur.Generic.Expr F :=
  kzgIoReadByteFn.body.map (Nat.cast : Nat → F)

/-- Elaborated body of `KzgIO::split4` over `F`. -/
def kzgIoSplit4BodyF : Aiur.Generic.Expr F :=
  kzgIoSplit4Fn.body.map (Nat.cast : Nat → F)

/-- Elaborated body of `KzgIO::sized_channel` over `F`. -/
def kzgIoSizedChannelBodyF : Aiur.Generic.Expr F :=
  (kzgSizedChannelBody "KzgIO::split4" "KzgIO::read_words" "KzgIO::read_byte"
    (.array .field 4)).map (Nat.cast : Nat → F)

/-- Elaborated body of `KzgIO::read_words_stream` over `F`. -/
def kzgIoReadWordsStreamBodyF : Aiur.Generic.Expr F :=
  (kzgReadWordsStreamBody "KzgIO::read_words_stream" .field).map (Nat.cast : Nat → F)

/-- Elaborated body of `KzgIO::read_stream` over `F`. -/
def kzgIoReadStreamBodyF : Aiur.Generic.Expr F :=
  (kzgReadStreamBody "KzgIO::split4" "KzgIO::read_words_stream" "KzgIO::read_byte"
    .field).map (Nat.cast : Nat → F)

/-- Checked byte-validation contracts required by `StarkIO` (`UInt8::from_field` and
`UInt8::from_fields`). Discharged directly from `Blake3Spec.Blake3LibraryWorld` or
`TypedWorld.U32LibraryContracts` + `UInt8::from_field` table check. -/
structure WitnessByteContracts (world : World F) : Prop where
  u8_from_field : ∀ v h r h',
    EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u8_from_fields : ∀ v1 v2 h r h',
    EvalFn world "UInt8::from_fields" [v1, v2] h r h' →
    r = .tuple [v1, v2] ∧ h' = h ∧
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F)

/-- Checked word-validation contracts required by `KzgIO` (`UInt8::from_field`,
`UInt32::from_fields`, `UInt32::from_bytes`, `UInt32::to_bytes`). -/
structure WitnessWordContracts (world : World F) : Prop where
  u8_from_field : ∀ v h r h',
    EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u32_from_fields : ∀ v h r h',
    EvalFn world "UInt32::from_fields" [v] h r h' →
    h' = h ∧ ∃ w : UInt32, r = wv w
  u32_from_bytes : ∀ v h r h',
    EvalFn world "UInt32::from_bytes" [v] h r h' →
    r = v ∧ h' = h
  u32_to_bytes : ∀ v h r h',
    EvalFn world "UInt32::to_bytes" [v] h r h' →
    r = v ∧ h' = h

/-- World hypothesis for `StarkIO` ingress functions. -/
structure StarkIOWorld (world : World F) : Prop where
  bytes : WitnessByteContracts world
  read_byte_stream :
    WorldHasFn world "StarkIO::read_byte_stream" ["channel", "idx", "len"] starkIoReadStreamBodyF
  read_channel :
    WorldHasFn world "StarkIO::read_channel" ["channel"] starkIoChannelBodyF

/-- World hypothesis for `KzgIO` ingress functions. -/
structure KzgIOWorld (world : World F) : Prop where
  words : WitnessWordContracts world
  read_words :
    WorldHasFn world "KzgIO::read_words" ["channel", "remaining", "offset"] kzgIoReadWordsBodyF
  read_byte :
    WorldHasFn world "KzgIO::read_byte" ["channel", "offset"] kzgIoReadByteBodyF
  split4 :
    WorldHasFn world "KzgIO::split4" ["count"] kzgIoSplit4BodyF
  sized_channel :
    WorldHasFn world "KzgIO::sized_channel" ["channel"] kzgIoSizedChannelBodyF
  read_words_stream :
    WorldHasFn world "KzgIO::read_words_stream" ["channel", "remaining", "offset"] kzgIoReadWordsStreamBodyF
  read_stream :
    WorldHasFn world "KzgIO::read_stream" ["channel"] kzgIoReadStreamBodyF

private def checkFnBody (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

/-- Executable check that `StarkIO::read_byte_stream` and `StarkIO::read_channel` are bound
in `s` with their exact elaborated bodies. -/
def checkStarkIOFunctions (s : Generic.Source F) : Bool :=
  checkFnBody s "StarkIO::read_byte_stream" ["channel", "idx", "len"] starkIoReadStreamBodyF &&
  checkFnBody s "StarkIO::read_channel" ["channel"] starkIoChannelBodyF

/-- Executable check that all 6 `KzgIO` ingress functions are bound in `s` with their exact
elaborated bodies. -/
def checkKzgIOFunctions (s : Generic.Source F) : Bool :=
  checkFnBody s "KzgIO::read_words" ["channel", "remaining", "offset"] kzgIoReadWordsBodyF &&
  checkFnBody s "KzgIO::read_byte" ["channel", "offset"] kzgIoReadByteBodyF &&
  checkFnBody s "KzgIO::split4" ["count"] kzgIoSplit4BodyF &&
  checkFnBody s "KzgIO::sized_channel" ["channel"] kzgIoSizedChannelBodyF &&
  checkFnBody s "KzgIO::read_words_stream" ["channel", "remaining", "offset"] kzgIoReadWordsStreamBodyF &&
  checkFnBody s "KzgIO::read_stream" ["channel"] kzgIoReadStreamBodyF

end WorldContracts

section SoundnessProofs

variable {F : Type} [Field F] [DecidableEq F]

/-- Witness-stream channel protocol (`StarkIO` vs `KzgIO`). -/
inductive WitnessChannelKind where
  | stark
  | kzg
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Qualified `Bytes::Stream` reader function name for a `WitnessChannelKind`. -/
def WitnessChannelKind.readerFn : WitnessChannelKind → String
  | .stark => "StarkIO::read_channel"
  | .kzg => "KzgIO::read_stream"

/-- Fresh local variable name for witness stream `i` inside `witnessWrapperBody`. -/
def witnessVarName (i : Nat) : String :=
  String.ofList ('_' :: 'w' :: Lower.natDigits i)

private def witnessLetChain (idx : Nat) : List (WitnessChannelKind × Nat) → Expr → Expr
  | [], body => body
  | (kind, chId) :: rest, body =>
    letE (witnessVarName idx) (callE kind.readerFn [litE chId])
      (witnessLetChain (idx + 1) rest body)

/-- Body of an NP witness-ingesting wrapper entrypoint: reads each `(kind, channelId)` stream
via its checked `StarkIO` / `KzgIO` reader, then calls `checkFnName(pubParams..., witnesses...)`,
optionally wrapping with `assert_eq!(result, 1)` when `assertOk = true`. -/
def witnessWrapperBody (pubParamNames : List String)
    (channels : List (WitnessChannelKind × Nat))
    (checkFnName : String) (assertOk : Bool := false) : Expr :=
  let wNames := (List.range channels.length).map witnessVarName
  let callInner := callE checkFnName ((pubParamNames ++ wNames).map vE)
  let tail :=
    if assertOk then
      letE "_w_ok" callInner <|
      seqE (.builtin (.assertEq (assertion "witness verifier rejected")) [vE "_w_ok", litE 1])
        (.tuple [])
    else
      callInner
  witnessLetChain 0 channels tail

/-- Construct a complete Formal Aiur `Lower.Fn` witness wrapper entrypoint. -/
def witnessWrapperFn (wrapperName : String) (pubParams : List (String × Lower.Ty))
    (channels : List (WitnessChannelKind × Nat))
    (checkFnName : String) (assertOk : Bool := false) : Fn :=
  { name := wrapperName
    params := pubParams
    result := if assertOk then .tuple [] else .field
    isInline := false
    body := witnessWrapperBody (pubParams.map Prod.fst) channels checkFnName assertOk }

/-- The stream library required by each witness channel in a compiled entry. -/
def ReaderWorld (world : World F) : WitnessChannelKind → Prop
  | .stark => StarkIOWorld world
  | .kzg => KzgIOWorld world

end SoundnessProofs

private def ixvmReadByteE (offset : Nat) : Expr :=
  let idxExpr := if offset == 0 then vE "idx" else addE (vE "idx") (litE offset)
  .hint .field (.tuple [vE "channel", idxExpr]) "ixvm.io.read"

private def ixvmByteVar (i : Nat) : String :=
  "b" ++ String.ofList (Lower.natDigits i)

private def ixvmU8Var (i : Nat) : String :=
  "u" ++ String.ofList (Lower.natDigits i)

private def ixvmHintBytesFrom : Nat → Nat → Expr → Expr
  | _, 0, body => body
  | i, k + 1, body =>
    letE (ixvmByteVar i) (ixvmReadByteE i) (ixvmHintBytesFrom (i + 1) k body)

private def ixvmValidatePairsFrom : Nat → Nat → Expr → Expr
  | _, 0, body => body
  | i, 1, body =>
    .letValue (.tuple [.bind (ixvmU8Var i), .bind "_upad"])
      (callE "UInt8::from_fields" [vE (ixvmByteVar i), litE 0]) body
  | i, k + 2, body =>
    .letValue (.tuple [.bind (ixvmU8Var i), .bind (ixvmU8Var (i + 1))])
      (callE "UInt8::from_fields" [vE (ixvmByteVar i), vE (ixvmByteVar (i + 1))])
      (ixvmValidatePairsFrom (i + 2) k body)

private def ixvmConsChainFrom (elemTy : Lower.Ty) : Nat → Nat → Expr → Expr
  | _, 0, tail => tail
  | i, k + 1, tail =>
    listConsE elemTy (vE (ixvmU8Var i)) (ixvmConsChainFrom elemTy (i + 1) k tail)

private def ixvmReadTailArm (k : Nat) (elemTy : Lower.Ty) : Expr :=
  ixvmHintBytesFrom 0 k <|
  ixvmValidatePairsFrom 0 k <|
  ixvmConsChainFrom elemTy 0 k (listNilE elemTy)

private def ixvmReadTail4Body (elemTy : Lower.Ty) : Expr :=
  matchE (vE "rem")
    [(.literal 1, ixvmReadTailArm 1 elemTy),
     (.literal 2, ixvmReadTailArm 2 elemTy),
     (.wildcard, ixvmReadTailArm 3 elemTy)]

/-- `IxVMIO::read_tail4(channel: Field, idx: Field, rem: Field) -> Bytes::Stream`:
reads a non-empty 1..3-byte tail (`rem ∈ {1, 2, 3}`) via `"ixvm.io.read"` and
`UInt8::from_fields` pair validation, terminating with `Lists::Node::Nil`. -/
def ixvmIoReadTail4Fn : Fn :=
  { name := "read_tail4"
    params := [("channel", .field), ("idx", .field), ("rem", .field)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadTail4Body u8Ty }

private def ixvmReadChunksBody (k : Nat) (selfName : String) (elemTy : Lower.Ty) : Expr :=
  matchE (vE "q")
    [(.literal 0, vE "tail"),
     (.wildcard,
      ixvmHintBytesFrom 0 k <|
      ixvmValidatePairsFrom 0 k <|
      letE "tail"
        (callE selfName [vE "channel", addE (vE "idx") (litE k), subE (vE "q") (litE 1), vE "tail"]) <|
      ixvmConsChainFrom elemTy 0 k (vE "tail"))]

/-- `IxVMIO::read_chunks4(channel: Field, idx: Field, q: Field, tail: Bytes::Stream) -> Bytes::Stream`:
2-arm 4-byte unrolled loop prepending `4 * q` checked bytes onto `tail` (`2` pair lookups/row). -/
def ixvmIoReadChunks4Fn : Fn :=
  { name := "read_chunks4"
    params := [("channel", .field), ("idx", .field), ("q", .field), ("tail", byteStreamTy)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadChunksBody 4 "read_chunks4" u8Ty }

/-- `IxVMIO::read_chunks32(channel: Field, idx: Field, q: Field, tail: Bytes::Stream) -> Bytes::Stream`:
2-arm 32-byte unrolled hot loop prepending `32 * q` checked bytes onto `tail`
(`16` `UInt8::from_fields` pair lookups per 32 bytes, zero `UInt8::from_field` lookups,
only 2 match arms so width stays narrow while halving `IxVMIO` rows vs 16-byte streaming). -/
def ixvmIoReadChunks32Fn : Fn :=
  { name := "read_chunks32"
    params := [("channel", .field), ("idx", .field), ("q", .field), ("tail", byteStreamTy)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadChunksBody 32 "read_chunks32" u8Ty }

private def ixvmReadByteStreamBody (readTail4Name readChunks4Name readChunks32Name : String)
    (elemTy : Lower.Ty) : Expr :=
  letE "wb" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "len"]]) <|
  letE "bits" (callE "UInt8::bit_decomposition" [.index (vE "wb") 0]) <|
  letE "lo2" (addE (.index (vE "bits") 0) (.binary .mul (litE 2) (.index (vE "bits") 1))) <|
  letE "mid3"
    (addE (.index (vE "bits") 2)
      (addE (.binary .mul (litE 2) (.index (vE "bits") 3))
        (.binary .mul (litE 4) (.index (vE "bits") 4)))) <|
  letE "hi3"
    (addE (.index (vE "bits") 5)
      (addE (.binary .mul (litE 2) (.index (vE "bits") 6))
        (.binary .mul (litE 4) (.index (vE "bits") 7)))) <|
  letE "q32"
    (addE (vE "hi3")
      (addE (.binary .mul (litE 8) (callE "UInt8::to_field" [.index (vE "wb") 1]))
        (addE (.binary .mul (litE 2048) (callE "UInt8::to_field" [.index (vE "wb") 2]))
          (.binary .mul (litE 524288) (callE "UInt8::to_field" [.index (vE "wb") 3]))))) <|
  letE "off32" (addE (vE "idx") (.binary .mul (litE 32) (vE "q32"))) <|
  letE "off4" (addE (vE "off32") (.binary .mul (litE 4) (vE "mid3"))) <|
  letE "t0"
    (matchE (vE "lo2")
      [(.literal 0, listNilE elemTy),
       (.wildcard, callE readTail4Name [vE "channel", vE "off4", vE "lo2"])]) <|
  letE "t1"
    (matchE (vE "mid3")
      [(.literal 0, vE "t0"),
       (.wildcard, callE readChunks4Name [vE "channel", vE "off32", vE "mid3", vE "t0"])]) <|
  matchE (vE "q32")
    [(.literal 0, vE "t1"),
     (.wildcard, callE readChunks32Name [vE "channel", vE "idx", vE "q32", vE "t1"])]

/-- `IxVMIO::read_byte_stream(channel: Field, idx: Field, len: Field) -> Bytes::Stream`:
validates `len < 2^32` via `UInt32::from_field`, splits `len = 32 * q32 + 4 * mid3 + lo2`
using `UInt8::bit_decomposition` (zero new fixed lookup tables), and streams checked bytes
at 32 bytes/row through the 2-arm `read_chunks32` loop + tiny `read_chunks4` / `read_tail4`
tail helpers. -/
def ixvmIoReadByteStreamFn : Fn :=
  { name := "read_byte_stream"
    params := [("channel", .field), ("idx", .field), ("len", .field)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadByteStreamBody "read_tail4" "read_chunks4" "read_chunks32" u8Ty }

private def ixvmReadStreamBody (readBytesName : String) : Expr :=
  callE readBytesName [vE "channel", vE "idx", vE "len"]

/-- `IxVMIO::read_stream(channel: Field, idx: Field, len: Field) -> Bytes::Stream`:
inline alias delegating directly to `IxVMIO::read_byte_stream` (which validates `len < 2^32`
and streams `len` checked bytes at 32 bytes/row). -/
def ixvmIoReadStreamFn : Fn :=
  { name := "read_stream"
    params := [("channel", .field), ("idx", .field), ("len", .field)]
    result := byteStreamTy
    isInline := true
    body := ixvmReadStreamBody "read_byte_stream" }

private def ixvmReadClaimBody (readStreamName : String) : Expr :=
  .letValue (.tuple [.bind "idx", .bind "len"])
    (.hint (.tuple [.field, .field])
      (.array [vE "d0", vE "d1", vE "d2", vE "d3", vE "d4", vE "d5", vE "d6", vE "d7"])
      "ixvm.io.claim") <|
  callE readStreamName [litE 0, vE "idx", vE "len"]

/-- `IxVMIO::read_claim(d0..d7: Field) -> Bytes::Stream`: queries `"ixvm.io.claim"`
with `[d0..d7]` and streams checked claim bytes from channel `0`. -/
def ixvmIoReadClaimFn : Fn :=
  { name := "read_claim"
    params := [("d0", .field), ("d1", .field), ("d2", .field), ("d3", .field),
               ("d4", .field), ("d5", .field), ("d6", .field), ("d7", .field)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadClaimBody "read_stream" }

private def ixvmReadInfoBody (readStreamName : String) : Expr :=
  .letValue (.tuple [.bind "idx", .bind "len"])
    (.hint (.tuple [.field, .field]) (.tuple [vE "channel", vE "key"]) "ixvm.io.info") <|
  callE readStreamName [vE "channel", vE "idx", vE "len"]

/-- `IxVMIO::read_info(channel: Field, key: [Field; 32]) -> Bytes::Stream`: queries
`"ixvm.io.info"` with `(channel, key)` and streams checked bytes from `channel`. -/
def ixvmIoReadInfoFn : Fn :=
  { name := "read_info"
    params := [("channel", .field), ("key", .array .field 32)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadInfoBody "read_stream" }

private def ixvmReadTagBody : Expr :=
  letE "tag" (.hint .field (.tuple [vE "channel", vE "key"]) "ixvm.io.tag") <|
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
    (.hint (.array .field 8) (vE "tag") "bytes_le") <|
  seqE (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  seqE (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  seqE (callE "UInt8::from_fields" [vE "b4", vE "b5"]) <|
  seqE (callE "UInt8::from_field" [vE "b6"]) <|
  seqE (.builtin (.assertEq (assertion "ixvm.io.tag exceeds 56 bits")) [vE "b7", litE 0]) <|
  letE "rec"
    (addE (vE "b0") (.binary .mul (litE 256)
      (addE (vE "b1") (.binary .mul (litE 256)
        (addE (vE "b2") (.binary .mul (litE 256)
          (addE (vE "b3") (.binary .mul (litE 256)
            (addE (vE "b4") (.binary .mul (litE 256)
              (addE (vE "b5") (.binary .mul (litE 256) (vE "b6"))))))))))))) <|
  seqE (.builtin (.assertEq (assertion "ixvm.io.tag bytes_le mismatch")) [vE "rec", vE "tag"]) <|
  vE "tag"

/-- `IxVMIO::read_tag(channel: Field, key: [Field; 32]) -> Field`: queries `"ixvm.io.tag"`
and enforces a self-contained `< 2^56` byte-decomposition range check via `"bytes_le"`
and `UInt8::from_fields`/`UInt8::from_field`. -/
def ixvmIoReadTagFn : Fn :=
  { name := "read_tag"
    params := [("channel", .field), ("key", .array .field 32)]
    result := .field
    isInline := false
    body := ixvmReadTagBody }

/-- `IxVMIO::read_tag64(channel: Field, key: [Field; 64]) -> Field`: queries `"ixvm.io.tag"`
with a 64-byte `B2M16` address key (`ixvm.params.tagkey`) and enforces a self-contained
`< 2^56` byte-decomposition range check via `"bytes_le"` and `UInt8::from_fields`/`UInt8::from_field`. -/
def ixvmIoReadTag64Fn : Fn :=
  { name := "read_tag64"
    params := [("channel", .field), ("key", .array .field 64)]
    result := .field
    isInline := false
    body := ixvmReadTagBody }

private def ixvmStreamConsBody (elemTy : Lower.Ty) : Expr :=
  listConsE elemTy (callE "UInt8::from_field" [vE "b"]) (vE "tail")

private def ixvmStreamStepBody (elemTy : Lower.Ty) : Expr :=
  matchE (.load (vE "s"))
    [(.construct (.named "Lists::Node" [elemTy]) "Nil" [],
      .tuple [litE 0, litE 0, vE "s"]),
     (.construct (.named "Lists::Node" [elemTy]) "Cons" [.bind "b", .bind "rest"],
      .tuple [litE 1, callE "UInt8::to_field" [vE "b"], vE "rest"])]

/-- `IxVMIO::stream_nil() -> Bytes::Stream`: allocate an empty `Bytes::Stream`. -/
def ixvmIoStreamNilFn : Fn :=
  { name := "stream_nil"
    params := []
    result := byteStreamTy
    isInline := true
    body := listNilE u8Ty }

/-- `IxVMIO::stream_cons(b: Field, tail: Bytes::Stream) -> Bytes::Stream`: range-check `b`
via `UInt8::from_field` and prepend onto `tail`. -/
def ixvmIoStreamConsFn : Fn :=
  { name := "stream_cons"
    params := [("b", .field), ("tail", byteStreamTy)]
    result := byteStreamTy
    isInline := true
    body := ixvmStreamConsBody u8Ty }

/-- `IxVMIO::stream_step(s: Bytes::Stream) -> (Field, Field, Bytes::Stream)`: single-load
`Bytes::Stream` destructor returning `(0, 0, s)` on `Nil` and `(1, b, rest)` on `Cons`. -/
def ixvmIoStreamStepFn : Fn :=
  { name := "stream_step"
    params := [("s", byteStreamTy)]
    result := .tuple [.field, .field, byteStreamTy]
    isInline := true
    body := ixvmStreamStepBody u8Ty }

private def ixvmStreamCons2Body (elemTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  listConsE elemTy (vE "u0") (listConsE elemTy (vE "u1") (vE "tail"))

private def ixvmStreamCons4Body (elemTy : Lower.Ty) : Expr :=
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "b0", vE "b1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "b2", vE "b3"]) <|
  listConsE elemTy (vE "u0") <|
  listConsE elemTy (vE "u1") <|
  listConsE elemTy (vE "u2") <|
  listConsE elemTy (vE "u3") (vE "tail")

private def ixvmUnpackWord4 (wIdx : Nat) (body : Expr) : Expr :=
  let wName := "d" ++ String.ofList (Lower.natDigits wIdx)
  let bName (j : Nat) := "_kb" ++ String.ofList (Lower.natDigits (4 * wIdx + j))
  .letValue (.array [.bind (bName 0), .bind (bName 1), .bind (bName 2), .bind (bName 3),
                     .wildcard, .wildcard, .wildcard, .wildcard])
    (.hint (.array .field 8) (vE wName) "bytes_le") body

private def ixvmWithKey32 (kBody : Expr → Expr) : Expr :=
  let keyExpr := .array ((List.range 32).map fun i => vE ("_kb" ++ String.ofList (Lower.natDigits i)))
  (List.range 8).foldr ixvmUnpackWord4 (kBody keyExpr)

private def ixvmReadInfoWordsBody (readInfoName : String) : Expr :=
  ixvmWithKey32 fun keyExpr => callE readInfoName [vE "channel", keyExpr]

private def ixvmReadTagWordsBody (readTagName : String) : Expr :=
  ixvmWithKey32 fun keyExpr => callE readTagName [vE "channel", keyExpr]

/-- `IxVMIO::stream_cons2(b0 b1: Field, tail: Bytes::Stream) -> Bytes::Stream`: validates
`(b0, b1)` in a single `UInt8::from_fields` pair lookup and prepends both onto `tail`. -/
def ixvmIoStreamCons2Fn : Fn :=
  { name := "stream_cons2"
    params := [("b0", .field), ("b1", .field), ("tail", byteStreamTy)]
    result := byteStreamTy
    isInline := true
    body := ixvmStreamCons2Body u8Ty }

/-- `IxVMIO::stream_cons4(b0..b3: Field, tail: Bytes::Stream) -> Bytes::Stream`: validates
4 bytes in 2 `UInt8::from_fields` pair lookups and prepends all 4 onto `tail`. -/
def ixvmIoStreamCons4Fn : Fn :=
  { name := "stream_cons4"
    params := [("b0", .field), ("b1", .field), ("b2", .field), ("b3", .field), ("tail", byteStreamTy)]
    result := byteStreamTy
    isInline := true
    body := ixvmStreamCons4Body u8Ty }

/-- `IxVMIO::read_info_words(channel, d0..d7: Field) -> Bytes::Stream`: unpacks 8 LE u32
words into a 32-byte hint key and delegates to `IxVMIO::read_info` (zero byte-list allocation). -/
def ixvmIoReadInfoWordsFn : Fn :=
  { name := "read_info_words"
    params := [("channel", .field), ("d0", .field), ("d1", .field), ("d2", .field), ("d3", .field),
               ("d4", .field), ("d5", .field), ("d6", .field), ("d7", .field)]
    result := byteStreamTy
    isInline := false
    body := ixvmReadInfoWordsBody "read_info" }

/-- `IxVMIO::read_tag_words(channel, d0..d7: Field) -> Field`: unpacks 8 LE u32 words into
a 32-byte hint key and delegates to `IxVMIO::read_tag` (zero byte-list allocation). -/
def ixvmIoReadTagWordsFn : Fn :=
  { name := "read_tag_words"
    params := [("channel", .field), ("d0", .field), ("d1", .field), ("d2", .field), ("d3", .field),
               ("d4", .field), ("d5", .field), ("d6", .field), ("d7", .field)]
    result := .field
    isInline := false
    body := ixvmReadTagWordsBody "read_tag" }

private def ixvmAddrByteVar (i : Nat) : String :=
  "_ab" ++ String.ofList (Lower.natDigits i)

private def ixvmAddrRestVar (i : Nat) : String :=
  "_ar" ++ String.ofList (Lower.natDigits i)

private def ixvmAddressToStreamAux (elemTy : Lower.Ty) : Nat → Expr
  | 0 => listNilE elemTy
  | k + 1 =>
    let idx := 31 - k
    listConsE elemTy (.index (vE "addr") idx) (ixvmAddressToStreamAux elemTy k)

/-- `IxVMIO::address_to_stream(addr: [UInt8::U8; 32]) -> Bytes::Stream`: packs a 32-byte
`UInt8::U8` array (e.g. from `Blake3::digest_bytes`) directly into a `Bytes::Stream`
with zero `UInt8::from_field` lookups. -/
def ixvmIoAddressToStreamFn : Fn :=
  { name := "address_to_stream"
    params := [("addr", .array u8Ty 32)]
    result := byteStreamTy
    isInline := false
    body := ixvmAddressToStreamAux u8Ty 32 }

private def ixvmStreamToAddr32Aux (elemTy : Lower.Ty) : Nat → Expr → Expr
  | 0, cur =>
    .letValue (.construct (.named "Lists::Node" [elemTy]) "Nil" []) (.load cur) <|
    .array ((List.range 32).map fun i => callE "UInt8::to_field" [vE (ixvmAddrByteVar i)])
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (.construct (.named "Lists::Node" [elemTy]) "Cons"
        [.bind (ixvmAddrByteVar idx), .bind (ixvmAddrRestVar idx)]) (.load cur) <|
    ixvmStreamToAddr32Aux elemTy k (vE (ixvmAddrRestVar idx))

/-- `IxVMIO::stream_to_addr32(s: Bytes::Stream) -> [Field; 32]`: unpacks a 32-byte
`Bytes::Stream` directly into `[Field; 32]` via `UInt8::to_field`, checking exact length 32. -/
def ixvmIoStreamToAddr32Fn : Fn :=
  { name := "stream_to_addr32"
    params := [("s", byteStreamTy)]
    result := .array .field 32
    isInline := false
    body := ixvmStreamToAddr32Aux u8Ty 32 (vE "s") }

/-- Formal Aiur module `IxVMIO` exporting all checked `ixvm.io.*` witness readers and
`Bytes::Stream` bridge helpers (`read_tail4`, `read_chunks4`, `read_chunks32`,
`read_byte_stream`, `read_stream`, `read_claim`, `read_info`, `read_info_words`,
`read_tag`, `read_tag_words`, `stream_nil`, `stream_cons`, `stream_cons2`,
`stream_cons4`, `stream_step`, `address_to_stream`, `stream_to_addr32`). -/
def ixvmIOModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "IxVMIO"
      body := .definitions {
        program := {
          functions := [
            ixvmIoReadTail4Fn,
            ixvmIoReadChunks4Fn,
            ixvmIoReadChunks32Fn,
            ixvmIoReadByteStreamFn,
            ixvmIoReadStreamFn,
            ixvmIoReadClaimFn,
            ixvmIoReadInfoFn,
            ixvmIoReadInfoWordsFn,
            ixvmIoReadTagFn,
            ixvmIoReadTag64Fn,
            ixvmIoReadTagWordsFn,
            ixvmIoStreamNilFn,
            ixvmIoStreamConsFn,
            ixvmIoStreamCons2Fn,
            ixvmIoStreamCons4Fn,
            ixvmIoStreamStepFn,
            ixvmIoAddressToStreamFn,
            ixvmIoStreamToAddr32Fn
          ]
        }
      }
    }] }

/-- Exact lowered `Prog` enum descriptor for a monomorphic byte list (`nil | cons(Field, &D<id>)`). -/
structure DataByteListDesc where
  enumName : String
  nilCtor : String
  consCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact lowered `Prog` enum descriptor for an 8-word digest struct (`mk(Field×8)`). -/
structure DigestWordsDesc where
  enumName : String
  mkCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

def streamToDataByteListName (d : DataByteListDesc) : String :=
  "_ixvm_stream_to_" ++ d.enumName

def dataByteListToStreamName (d : DataByteListDesc) : String :=
  "_ixvm_" ++ d.enumName ++ "_to_stream"

def dataByteListToAddr32Name (d : DataByteListDesc) : String :=
  "_ixvm_" ++ d.enumName ++ "_to_addr32"

/-- Body of `Prog::_ixvm_stream_to_<enumName>`: 4-byte unrolled conversion of a
`Bytes::Stream` into `Prog::<enumName>` via `IxVMIO::stream_step` (4× fewer rows). -/
def streamToDataByteListBody (d : DataByteListDesc) : Expr :=
  let mkNil := Expr.construct d.enumName (some []) d.nilCtor []
  let mkCons (b tail : Expr) := Expr.construct d.enumName (some []) d.consCtor [b, .store tail]
  .letValue (.tuple [.bind "h0", .bind "b0", .bind "r1"])
    (callE "IxVMIO::stream_step" [vE "s"]) <|
  matchE (vE "h0")
    [(.literal 0, mkNil),
     (.wildcard,
      .letValue (.tuple [.bind "h1", .bind "b1", .bind "r2"])
        (callE "IxVMIO::stream_step" [vE "r1"]) <|
      matchE (vE "h1")
        [(.literal 0, mkCons (vE "b0") mkNil),
         (.wildcard,
          .letValue (.tuple [.bind "h2", .bind "b2", .bind "r3"])
            (callE "IxVMIO::stream_step" [vE "r2"]) <|
          matchE (vE "h2")
            [(.literal 0, mkCons (vE "b0") (mkCons (vE "b1") mkNil)),
             (.wildcard,
              .letValue (.tuple [.bind "h3", .bind "b3", .bind "r4"])
                (callE "IxVMIO::stream_step" [vE "r3"]) <|
              matchE (vE "h3")
                [(.literal 0, mkCons (vE "b0") (mkCons (vE "b1") (mkCons (vE "b2") mkNil))),
                 (.wildcard,
                  mkCons (vE "b0") (mkCons (vE "b1") (mkCons (vE "b2")
                    (mkCons (vE "b3") (callE (streamToDataByteListName d) [vE "r4"])))))])])])]

def streamToDataByteListFn (d : DataByteListDesc) : Fn :=
  { name := streamToDataByteListName d
    params := [("s", byteStreamTy)]
    result := .named d.enumName []
    isInline := false
    body := streamToDataByteListBody d }

/-- Body of `Prog::_ixvm_<enumName>_to_stream`: 4-byte unrolled conversion of
`Prog::<enumName>` into a checked `Bytes::Stream` using `IxVMIO::stream_cons4` /
`stream_cons2` / `stream_cons` / `stream_nil` (4× fewer rows and 2× fewer lookups). -/
def dataByteListToStreamBody (d : DataByteListDesc) : Expr :=
  let pNil : Pat := .construct (.named d.enumName []) d.nilCtor []
  let pCons (b r : String) : Pat := .construct (.named d.enumName []) d.consCtor [.bind b, .bind r]
  matchE (vE "xs")
    [(pNil, callE "IxVMIO::stream_nil" []),
     (pCons "b0" "r1",
      matchE (.load (vE "r1"))
        [(pNil, callE "IxVMIO::stream_cons" [vE "b0", callE "IxVMIO::stream_nil" []]),
         (pCons "b1" "r2",
          matchE (.load (vE "r2"))
            [(pNil, callE "IxVMIO::stream_cons2" [vE "b0", vE "b1", callE "IxVMIO::stream_nil" []]),
             (pCons "b2" "r3",
              matchE (.load (vE "r3"))
                [(pNil,
                  callE "IxVMIO::stream_cons2" [vE "b0", vE "b1",
                    callE "IxVMIO::stream_cons" [vE "b2", callE "IxVMIO::stream_nil" []]]),
                 (pCons "b3" "r4",
                  callE "IxVMIO::stream_cons4"
                    [vE "b0", vE "b1", vE "b2", vE "b3",
                     callE (dataByteListToStreamName d) [.load (vE "r4")]])])])])]

def dataByteListToStreamFn (d : DataByteListDesc) : Fn :=
  { name := dataByteListToStreamName d
    params := [("xs", .named d.enumName [])]
    result := byteStreamTy
    isInline := false
    body := dataByteListToStreamBody d }

private def addrByteVar (i : Nat) : String :=
  String.ofList ('_' :: 'b' :: Lower.natDigits i)

private def addrRestVar (i : Nat) : String :=
  String.ofList ('_' :: 'r' :: Lower.natDigits i)

private def dataByteListToAddr32BodyAux (d : DataByteListDesc) : Nat → Expr → Expr
  | 0, cur =>
    .letValue (.construct (.named d.enumName []) d.nilCtor []) cur <|
    .array ((List.range 32).map fun i => vE (addrByteVar i))
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (.construct (.named d.enumName []) d.consCtor
        [.bind (addrByteVar idx), .bind (addrRestVar idx)]) cur <|
    dataByteListToAddr32BodyAux d k (.load (vE (addrRestVar idx)))

/-- Body of `Prog::_ixvm_<enumName>_to_addr32`: unpacks a 32-byte `Prog::<enumName>`
into `[Field; 32]`, checking exact length 32. -/
def dataByteListToAddr32Body (d : DataByteListDesc) : Expr :=
  dataByteListToAddr32BodyAux d 32 (vE "xs")

def dataByteListToAddr32Fn (d : DataByteListDesc) : Fn :=
  { name := dataByteListToAddr32Name d
    params := [("xs", .named d.enumName [])]
    result := .array .field 32
    isInline := false
    body := dataByteListToAddr32Body d }

private def fields32ToDataByteListAux (d : DataByteListDesc) (fsVar : String) : Nat → Expr
  | 0 => .construct d.enumName (some []) d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    .construct d.enumName (some []) d.consCtor
      [.index (vE fsVar) idx, .store (fields32ToDataByteListAux d fsVar k)]

/-- Build a 32-element `Prog::<enumName>` byte list from a `[Field; 32]` local `fsVar`. -/
def fields32ToDataByteListExpr (d : DataByteListDesc) (fsVar : String) : Expr :=
  fields32ToDataByteListAux d fsVar 32

/-- Build a `Prog::<enumName>` 8-word digest struct from a `[Field; 8]` local `wsVar`. -/
def fields8ToDigestWordsExpr (d : DigestWordsDesc) (wsVar : String) : Expr :=
  .construct d.enumName (some []) d.mkCtor
    ((List.range 8).map fun i => .index (vE wsVar) i)

def streamToObjByteListName (d : DataByteListDesc) : String :=
  "_ixvm_stream_to_" ++ d.enumName ++ "_obj"

def objByteListToStreamName (d : DataByteListDesc) : String :=
  "_ixvm_" ++ d.enumName ++ "_obj_to_stream"

def objByteListToAddr32Name (d : DataByteListDesc) : String :=
  "_ixvm_" ++ d.enumName ++ "_obj_to_addr32"

def streamToObjByteListBody (d : DataByteListDesc) : Expr :=
  let mkNil := Expr.construct d.enumName (some []) d.nilCtor []
  let mkCons (b tail : Expr) := Expr.construct d.enumName (some []) d.consCtor [Lower.natE b, .store tail]
  .letValue (.tuple [.bind "h0", .bind "b0", .bind "r1"])
    (callE "IxVMIO::stream_step" [vE "s"]) <|
  matchE (vE "h0")
    [(.literal 0, mkNil),
     (.wildcard,
      .letValue (.tuple [.bind "h1", .bind "b1", .bind "r2"])
        (callE "IxVMIO::stream_step" [vE "r1"]) <|
      matchE (vE "h1")
        [(.literal 0, mkCons (vE "b0") mkNil),
         (.wildcard,
          .letValue (.tuple [.bind "h2", .bind "b2", .bind "r3"])
            (callE "IxVMIO::stream_step" [vE "r2"]) <|
          matchE (vE "h2")
            [(.literal 0, mkCons (vE "b0") (mkCons (vE "b1") mkNil)),
             (.wildcard,
              .letValue (.tuple [.bind "h3", .bind "b3", .bind "r4"])
                (callE "IxVMIO::stream_step" [vE "r3"]) <|
              matchE (vE "h3")
                [(.literal 0, mkCons (vE "b0") (mkCons (vE "b1") (mkCons (vE "b2") mkNil))),
                 (.wildcard,
                  mkCons (vE "b0") (mkCons (vE "b1") (mkCons (vE "b2")
                    (mkCons (vE "b3") (callE (streamToObjByteListName d) [vE "r4"])))))])])])]

def streamToObjByteListFn (d : DataByteListDesc) : Fn :=
  { name := streamToObjByteListName d
    params := [("s", byteStreamTy)]
    result := .named d.enumName []
    isInline := false
    body := streamToObjByteListBody d }

def objByteListToStreamBody (d : DataByteListDesc) : Expr :=
  let pNil : Pat := .construct (.named d.enumName []) d.nilCtor []
  let pCons (b r : String) : Pat := .construct (.named d.enumName []) d.consCtor [Lower.pN (.bind b), .bind r]
  matchE (vE "xs")
    [(pNil, callE "IxVMIO::stream_nil" []),
     (pCons "b0" "r1",
      matchE (.load (vE "r1"))
        [(pNil, callE "IxVMIO::stream_cons" [vE "b0", callE "IxVMIO::stream_nil" []]),
         (pCons "b1" "r2",
          matchE (.load (vE "r2"))
            [(pNil, callE "IxVMIO::stream_cons2" [vE "b0", vE "b1", callE "IxVMIO::stream_nil" []]),
             (pCons "b2" "r3",
              matchE (.load (vE "r3"))
                [(pNil,
                  callE "IxVMIO::stream_cons2" [vE "b0", vE "b1",
                    callE "IxVMIO::stream_cons" [vE "b2", callE "IxVMIO::stream_nil" []]]),
                 (pCons "b3" "r4",
                  callE "IxVMIO::stream_cons4"
                    [vE "b0", vE "b1", vE "b2", vE "b3",
                     callE (objByteListToStreamName d) [.load (vE "r4")]])])])])]

def objByteListToStreamFn (d : DataByteListDesc) : Fn :=
  { name := objByteListToStreamName d
    params := [("xs", .named d.enumName [])]
    result := byteStreamTy
    isInline := false
    body := objByteListToStreamBody d }

private def objByteListToAddr32BodyAux (d : DataByteListDesc) : Nat → Expr → Expr
  | 0, cur =>
    .letValue (.construct (.named d.enumName []) d.nilCtor []) cur <|
    .array ((List.range 32).map fun i => vE (addrByteVar i))
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (.construct (.named d.enumName []) d.consCtor
        [Lower.pN (.bind (addrByteVar idx)), .bind (addrRestVar idx)]) cur <|
    objByteListToAddr32BodyAux d k (.load (vE (addrRestVar idx)))

def objByteListToAddr32Body (d : DataByteListDesc) : Expr :=
  objByteListToAddr32BodyAux d 32 (vE "xs")

def objByteListToAddr32Fn (d : DataByteListDesc) : Fn :=
  { name := objByteListToAddr32Name d
    params := [("xs", .named d.enumName [])]
    result := .array .field 32
    isInline := false
    body := objByteListToAddr32Body d }

private def fields32ToObjByteListAux (d : DataByteListDesc) (fsVar : String) : Nat → Expr
  | 0 => .construct d.enumName (some []) d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    .construct d.enumName (some []) d.consCtor
      [Lower.natE (.index (vE fsVar) idx), .store (fields32ToObjByteListAux d fsVar k)]

def fields32ToObjByteListExpr (d : DataByteListDesc) (fsVar : String) : Expr :=
  fields32ToObjByteListAux d fsVar 32

def fields8ToDigestWordsMixedExpr (d : DigestWordsDesc) (fieldIsObj : List Bool) (wsVar : String) : Expr :=
  .construct d.enumName (some []) d.mkCtor
    ((List.range 8).map fun i =>
      let raw := .index (vE wsVar) i
      if fieldIsObj[i]?.getD false then Lower.natE raw else raw)

def streamToObjSpineName (d : DataByteListDesc) : String :=
  "_ixvm_stream_to_obj_" ++ d.enumName

def objSpineToStreamName (d : DataByteListDesc) : String :=
  "_ixvm_obj_" ++ d.enumName ++ "_to_stream"

def streamToTailObjByteListName (d : DataByteListDesc) (headIsObj : Bool) : String :=
  if headIsObj then "_ixvm_stream_to_" ++ d.enumName ++ "_oo"
  else "_ixvm_stream_to_" ++ d.enumName ++ "_fo"

def tailObjByteListToStreamName (d : DataByteListDesc) (headIsObj : Bool) : String :=
  if headIsObj then "_ixvm_" ++ d.enumName ++ "_oo_to_stream"
  else "_ixvm_" ++ d.enumName ++ "_fo_to_stream"

def tailObjByteListToAddr32Name (d : DataByteListDesc) (headIsObj : Bool) : String :=
  if headIsObj then "_ixvm_" ++ d.enumName ++ "_oo_to_addr32"
  else "_ixvm_" ++ d.enumName ++ "_fo_to_addr32"

def streamToObjSpineBody (d : DataByteListDesc) : Expr :=
  .letValue (.tuple [.bind "has", .bind "b", .bind "rest"])
    (callE "IxVMIO::stream_step" [vE "s"]) <|
  matchE (vE "has")
    [(.literal 0, Lower.mk d.nilCtor []),
     (.wildcard,
      Lower.mk d.consCtor
        [.store (Lower.natE (vE "b")), .store (callE (streamToObjSpineName d) [vE "rest"])])]

def streamToObjSpineFn (d : DataByteListDesc) : Fn :=
  { name := streamToObjSpineName d
    params := [("s", byteStreamTy)]
    result := Lower.objTy
    isInline := false
    body := streamToObjSpineBody d }

def objSpineToStreamBody (d : DataByteListDesc) : Expr :=
  matchE (vE "xs")
    [(Lower.pC d.nilCtor [], callE "IxVMIO::stream_nil" []),
     (Lower.pC d.consCtor [.bind "pb", .bind "prest"],
      .letValue (Lower.pN (.bind "b")) (.load (vE "pb")) <|
      callE "IxVMIO::stream_cons"
        [vE "b", callE (objSpineToStreamName d) [.load (vE "prest")]])]

def objSpineToStreamFn (d : DataByteListDesc) : Fn :=
  { name := objSpineToStreamName d
    params := [("xs", Lower.objTy)]
    result := byteStreamTy
    isInline := false
    body := objSpineToStreamBody d }

def streamToTailObjByteListBody (d : DataByteListDesc) (headIsObj : Bool) : Expr :=
  .letValue (.tuple [.bind "has", .bind "b", .bind "rest"])
    (callE "IxVMIO::stream_step" [vE "s"]) <|
  matchE (vE "has")
    [(.literal 0, .construct d.enumName (some []) d.nilCtor []),
     (.wildcard,
      .construct d.enumName (some []) d.consCtor
        [if headIsObj then Lower.natE (vE "b") else vE "b",
         callE (streamToObjSpineName d) [vE "rest"]])]

def streamToTailObjByteListFn (d : DataByteListDesc) (headIsObj : Bool) : Fn :=
  { name := streamToTailObjByteListName d headIsObj
    params := [("s", byteStreamTy)]
    result := .named d.enumName []
    isInline := false
    body := streamToTailObjByteListBody d headIsObj }

def tailObjByteListToStreamBody (d : DataByteListDesc) (headIsObj : Bool) : Expr :=
  matchE (vE "xs")
    [(.construct (.named d.enumName []) d.nilCtor [],
      callE "IxVMIO::stream_nil" []),
     (.construct (.named d.enumName []) d.consCtor
        [if headIsObj then Lower.pN (.bind "b") else .bind "b", .bind "rest"],
      callE "IxVMIO::stream_cons"
        [vE "b", callE (objSpineToStreamName d) [vE "rest"]])]

def tailObjByteListToStreamFn (d : DataByteListDesc) (headIsObj : Bool) : Fn :=
  { name := tailObjByteListToStreamName d headIsObj
    params := [("xs", .named d.enumName [])]
    result := byteStreamTy
    isInline := false
    body := tailObjByteListToStreamBody d headIsObj }

private def addrPtrByteVar (i : Nat) : String :=
  String.ofList ('_' :: 'p' :: 'b' :: Lower.natDigits i)

private def addrPtrRestVar (i : Nat) : String :=
  String.ofList ('_' :: 'p' :: 'r' :: Lower.natDigits i)

private def objSpineToAddr32BodyAux (d : DataByteListDesc) : Nat → Expr → Expr
  | 0, cur =>
    .letValue (Lower.pC d.nilCtor []) cur <|
    .array ((List.range 32).map fun i => vE (addrByteVar i))
  | k + 1, cur =>
    let idx := 31 - k
    .letValue (Lower.pC d.consCtor [.bind (addrPtrByteVar idx), .bind (addrPtrRestVar idx)]) cur <|
    .letValue (Lower.pN (.bind (addrByteVar idx))) (.load (vE (addrPtrByteVar idx))) <|
    objSpineToAddr32BodyAux d k (.load (vE (addrPtrRestVar idx)))

def tailObjByteListToAddr32Body (d : DataByteListDesc) (headIsObj : Bool) : Expr :=
  .letValue (.construct (.named d.enumName []) d.consCtor
      [if headIsObj then Lower.pN (.bind (addrByteVar 0)) else .bind (addrByteVar 0),
       .bind (addrRestVar 0)]) (vE "xs") <|
  objSpineToAddr32BodyAux d 31 (vE (addrRestVar 0))

def tailObjByteListToAddr32Fn (d : DataByteListDesc) (headIsObj : Bool) : Fn :=
  { name := tailObjByteListToAddr32Name d headIsObj
    params := [("xs", .named d.enumName [])]
    result := .array .field 32
    isInline := false
    body := tailObjByteListToAddr32Body d headIsObj }

private def fields32ToObjSpineAux (d : DataByteListDesc) (fsVar : String) : Nat → Expr
  | 0 => Lower.mk d.nilCtor []
  | k + 1 =>
    let idx := 31 - k
    Lower.mk d.consCtor
      [.store (Lower.natE (.index (vE fsVar) idx)),
       .store (fields32ToObjSpineAux d fsVar k)]

def fields32ToTailObjByteListExpr (d : DataByteListDesc) (headIsObj : Bool) (fsVar : String) : Expr :=
  .construct d.enumName (some []) d.consCtor
    [if headIsObj then Lower.natE (.index (vE fsVar) 0) else .index (vE fsVar) 0,
     fields32ToObjSpineAux d fsVar 31]

def objSpineToAddr32Name (d : DataByteListDesc) : String :=
  "_ixvm_obj_" ++ d.enumName ++ "_to_addr32"

def objSpineToAddr32Body (d : DataByteListDesc) : Expr :=
  objSpineToAddr32BodyAux d 32 (vE "xs")

def objSpineToAddr32Fn (d : DataByteListDesc) : Fn :=
  { name := objSpineToAddr32Name d
    params := [("xs", Lower.objTy)]
    result := .array .field 32
    isInline := false
    body := objSpineToAddr32Body d }

def fields32ToObjSpineExpr (d : DataByteListDesc) (fsVar : String) : Expr :=
  fields32ToObjSpineAux d fsVar 32

section IxVMWorldAndSoundness

variable {F : Type} [Field F] [DecidableEq F]

def ixvmIoReadTail4BodyF : Aiur.Generic.Expr F :=
  (ixvmReadTail4Body .field).map (Nat.cast : Nat → F)

def ixvmIoReadChunks4BodyF : Aiur.Generic.Expr F :=
  (ixvmReadChunksBody 4 "IxVMIO::read_chunks4" .field).map (Nat.cast : Nat → F)

def ixvmIoReadChunks32BodyF : Aiur.Generic.Expr F :=
  (ixvmReadChunksBody 32 "IxVMIO::read_chunks32" .field).map (Nat.cast : Nat → F)

def ixvmIoReadByteStreamBodyF : Aiur.Generic.Expr F :=
  (ixvmReadByteStreamBody "IxVMIO::read_tail4" "IxVMIO::read_chunks4"
    "IxVMIO::read_chunks32" .field).map (Nat.cast : Nat → F)

def ixvmIoReadStreamBodyF : Aiur.Generic.Expr F :=
  (ixvmReadStreamBody "IxVMIO::read_byte_stream").map (Nat.cast : Nat → F)

def ixvmIoReadClaimBodyF : Aiur.Generic.Expr F :=
  (ixvmReadClaimBody "IxVMIO::read_stream").map (Nat.cast : Nat → F)

def ixvmIoReadInfoBodyF : Aiur.Generic.Expr F :=
  (ixvmReadInfoBody "IxVMIO::read_stream").map (Nat.cast : Nat → F)

def ixvmIoReadInfoWordsBodyF : Aiur.Generic.Expr F :=
  (ixvmReadInfoWordsBody "IxVMIO::read_info").map (Nat.cast : Nat → F)

def ixvmIoReadTagBodyF : Aiur.Generic.Expr F :=
  ixvmReadTagBody.map (Nat.cast : Nat → F)

def ixvmIoReadTagWordsBodyF : Aiur.Generic.Expr F :=
  (ixvmReadTagWordsBody "IxVMIO::read_tag").map (Nat.cast : Nat → F)

def ixvmIoStreamNilBodyF : Aiur.Generic.Expr F :=
  (listNilE .field).map (Nat.cast : Nat → F)

def ixvmIoStreamConsBodyF : Aiur.Generic.Expr F :=
  (ixvmStreamConsBody .field).map (Nat.cast : Nat → F)

def ixvmIoStreamCons2BodyF : Aiur.Generic.Expr F :=
  (ixvmStreamCons2Body .field).map (Nat.cast : Nat → F)

def ixvmIoStreamCons4BodyF : Aiur.Generic.Expr F :=
  (ixvmStreamCons4Body .field).map (Nat.cast : Nat → F)

def ixvmIoStreamStepBodyF : Aiur.Generic.Expr F :=
  (ixvmStreamStepBody .field).map (Nat.cast : Nat → F)

def ixvmIoAddressToStreamBodyF : Aiur.Generic.Expr F :=
  (ixvmAddressToStreamAux .field 32).map (Nat.cast : Nat → F)

def ixvmIoStreamToAddr32BodyF : Aiur.Generic.Expr F :=
  (ixvmStreamToAddr32Aux .field 32 (vE "s")).map (Nat.cast : Nat → F)

/-- World hypothesis for `IxVMIO` ingress and stream-bridge functions. -/
structure IxVMIOWorld (world : World F) : Prop where
  bytes : WitnessByteContracts world
  u8_to_field : ∀ v h r h',
    EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  read_tail4 :
    WorldHasFn world "IxVMIO::read_tail4" ["channel", "idx", "rem"] ixvmIoReadTail4BodyF
  read_chunks4 :
    WorldHasFn world "IxVMIO::read_chunks4" ["channel", "idx", "q", "tail"] ixvmIoReadChunks4BodyF
  read_chunks32 :
    WorldHasFn world "IxVMIO::read_chunks32" ["channel", "idx", "q", "tail"] ixvmIoReadChunks32BodyF
  read_byte_stream :
    WorldHasFn world "IxVMIO::read_byte_stream" ["channel", "idx", "len"] ixvmIoReadByteStreamBodyF
  read_stream :
    WorldHasFn world "IxVMIO::read_stream" ["channel", "idx", "len"] ixvmIoReadStreamBodyF
  read_claim :
    WorldHasFn world "IxVMIO::read_claim"
      ["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"] ixvmIoReadClaimBodyF
  read_info :
    WorldHasFn world "IxVMIO::read_info" ["channel", "key"] ixvmIoReadInfoBodyF
  read_info_words :
    WorldHasFn world "IxVMIO::read_info_words"
      ["channel", "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"] ixvmIoReadInfoWordsBodyF
  read_tag :
    WorldHasFn world "IxVMIO::read_tag" ["channel", "key"] ixvmIoReadTagBodyF
  read_tag64 :
    WorldHasFn world "IxVMIO::read_tag64" ["channel", "key"] ixvmIoReadTagBodyF
  read_tag_words :
    WorldHasFn world "IxVMIO::read_tag_words"
      ["channel", "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"] ixvmIoReadTagWordsBodyF
  stream_nil :
    WorldHasFn world "IxVMIO::stream_nil" [] ixvmIoStreamNilBodyF
  stream_cons :
    WorldHasFn world "IxVMIO::stream_cons" ["b", "tail"] ixvmIoStreamConsBodyF
  stream_cons2 :
    WorldHasFn world "IxVMIO::stream_cons2" ["b0", "b1", "tail"] ixvmIoStreamCons2BodyF
  stream_cons4 :
    WorldHasFn world "IxVMIO::stream_cons4" ["b0", "b1", "b2", "b3", "tail"] ixvmIoStreamCons4BodyF
  stream_step :
    WorldHasFn world "IxVMIO::stream_step" ["s"] ixvmIoStreamStepBodyF
  address_to_stream :
    WorldHasFn world "IxVMIO::address_to_stream" ["addr"] ixvmIoAddressToStreamBodyF
  stream_to_addr32 :
    WorldHasFn world "IxVMIO::stream_to_addr32" ["s"] ixvmIoStreamToAddr32BodyF

/-- Executable check that all 18 `IxVMIO` functions are bound in `s` with their exact
elaborated bodies. -/
def checkIxvmIOFunctions (s : Generic.Source F) : Bool :=
  checkFnBody s "IxVMIO::read_tail4" ["channel", "idx", "rem"] ixvmIoReadTail4BodyF &&
  checkFnBody s "IxVMIO::read_chunks4" ["channel", "idx", "q", "tail"] ixvmIoReadChunks4BodyF &&
  checkFnBody s "IxVMIO::read_chunks32" ["channel", "idx", "q", "tail"] ixvmIoReadChunks32BodyF &&
  checkFnBody s "IxVMIO::read_byte_stream" ["channel", "idx", "len"] ixvmIoReadByteStreamBodyF &&
  checkFnBody s "IxVMIO::read_stream" ["channel", "idx", "len"] ixvmIoReadStreamBodyF &&
  checkFnBody s "IxVMIO::read_claim"
    ["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"] ixvmIoReadClaimBodyF &&
  checkFnBody s "IxVMIO::read_info" ["channel", "key"] ixvmIoReadInfoBodyF &&
  checkFnBody s "IxVMIO::read_info_words"
    ["channel", "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"] ixvmIoReadInfoWordsBodyF &&
  checkFnBody s "IxVMIO::read_tag" ["channel", "key"] ixvmIoReadTagBodyF &&
  checkFnBody s "IxVMIO::read_tag64" ["channel", "key"] ixvmIoReadTagBodyF &&
  checkFnBody s "IxVMIO::read_tag_words"
    ["channel", "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"] ixvmIoReadTagWordsBodyF &&
  checkFnBody s "IxVMIO::stream_nil" [] ixvmIoStreamNilBodyF &&
  checkFnBody s "IxVMIO::stream_cons" ["b", "tail"] ixvmIoStreamConsBodyF &&
  checkFnBody s "IxVMIO::stream_cons2" ["b0", "b1", "tail"] ixvmIoStreamCons2BodyF &&
  checkFnBody s "IxVMIO::stream_cons4" ["b0", "b1", "b2", "b3", "tail"] ixvmIoStreamCons4BodyF &&
  checkFnBody s "IxVMIO::stream_step" ["s"] ixvmIoStreamStepBodyF &&
  checkFnBody s "IxVMIO::address_to_stream" ["addr"] ixvmIoAddressToStreamBodyF &&
  checkFnBody s "IxVMIO::stream_to_addr32" ["s"] ixvmIoStreamToAddr32BodyF

end IxVMWorldAndSoundness

/-- Self-contained Goldilocks elaboration smoke check for `ixvmIOModule` (including 16-byte
`read_chunks32`, `read_chunks4`, `read_tail4`, `read_byte_stream`, `address_to_stream`,
and `stream_to_addr32`) and `checkIxvmIOFunctions`. -/
def smokeCheckIxvmIOElab : String :=
  let smokeEntryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "IxvmIOSmoke"
        body := .definitions { program := {
          functions := [{
            name := "roundtrip"
            params := [("ch", .field), ("idx", .field), ("len", .field)]
            result := .array .field 32
            isInline := false
            body := callE "IxVMIO::stream_to_addr32"
              [callE "IxVMIO::read_stream" [vE "ch", vE "idx", vE "len"]]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    ((((Aiur.Library.U8.templates.append Aiur.Library.U32.declarations).append
        Aiur.Library.List.declarations).append
        Aiur.Library.Bytes.declarations).append ixvmIOModule).append smokeEntryMod |>.toField _
  match Aiur.Modules.prepare prog ["IxvmIOSmoke::roundtrip"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    if checkIxvmIOFunctions prep.environment.source then "ok"
    else "fail: checkIxvmIOFunctions"

end IxCC.AiurBackend.WitnessIO
