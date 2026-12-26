import IxCCAiur.CompressionIntrinsicsDefs
import IxCCAiur.BigNatLower
import IxCCAiur.ParamsEntryDefs
import IxCCAiur.StructuredEntry
import IxCC.Src.AutoHints

namespace IxCC.AiurBackend.RecursiveEntry

open Aiur
open Lower (Fn qualified funName vE callE)
open WitnessIO (DigestWordsDesc DataByteListDesc)

private def publicParams : List (String × Lower.Ty) :=
  [("system_digest", .array .field 8), ("claims_digest", .array .field 8)]

/-- Production channel 0 contains the proof, 1 the key, and 2 the claims.
The typed Lean root receives the key, claims, then proof. -/
def channels : List (WitnessIO.WitnessChannelKind × Nat) := [(.stark, 1), (.stark, 2), (.stark, 0)]

structure Layout where
  digest : DigestWordsDesc
  wordTypes : List Lower.Ty
  bytes : DataByteListDesc
  byteIsLimbs : Bool
  deriving Repr, BEq

private def describeType (p : Generic.Program Nat) (ty : Lower.Ty) : String :=
  match ty with
  | .named name [] => s!"{name}: {reprStr ((p.enums.find? (·.name == name)).map (·.constructors))}"
  | _ => reprStr ty

/-- Select the actual exported FIR function and check its lowered calling convention. -/
def inspectFields (program : Generic.Program Nat) (id : Fir.FunId) (streamCount : Nat) :
    Except String (Layout × Lower.Ty × Lower.Ty) := do
  let some target := program.functions.find? (·.name == funName id)
    | throw "recursive entry function missing"
  let (_, sys) :: (_, claims) :: (_, keyBytes) :: rest := target.params
    | throw "entry requires two digests followed by its byte streams"
  unless rest.length + 1 == streamCount && sys == claims &&
      rest.all (fun param => param.2 == keyBytes) &&
      target.result == .field && target.typeParams.isEmpty do
    throw s!"incompatible recursive entry signature: {repr target.params} -> {repr target.result}"
  let .named digestName [] := sys | throw s!"expected a digest record; received {repr sys}"
  let some ed := program.enums.find? (·.name == digestName) | throw "digest enum missing"
  let [ctor] := ed.constructors | throw "digest record must have a single constructor"
  unless ed.typeParams.isEmpty && ctor.fields.length == 8 &&
      ctor.fields.all (fun ty => ty == .field || ty == BigNatLower.limbsTy || ty == Lower.objTy) do
    throw s!"expected eight field, boxed-natural or limb words; received {describeType program sys}"
  let .named listName [] := keyBytes | throw s!"expected a byte list; received {repr keyBytes}"
  let some listDecl := program.enums.find? (·.name == listName) | throw "byte list enum missing"
  let some nil := listDecl.constructors.find? (·.fields.isEmpty) | throw "missing empty byte list"
  let some cons := listDecl.constructors.find? (!·.fields.isEmpty) | throw "missing byte cons"
  let [head, tail] := cons.fields | throw "byte cons must have a head and a tail"
  unless listDecl.typeParams.isEmpty && listDecl.constructors.length == 2 do
    throw s!"expected a monomorphic two-constructor byte list; received {describeType program keyBytes}"
  pure (⟨⟨digestName, ctor.name⟩, ctor.fields, ⟨listName, nil.name, cons.name⟩,
    head == BigNatLower.limbsTy⟩, head, tail)

def inspectLayout (program : Generic.Program Nat) (id : Fir.FunId) (streamCount : Nat) :
    Except String (Layout × Lower.Ty) := do
  let (d, head, tail) ← inspectFields program id streamCount
  unless tail == .ptr (.named d.bytes.enumName []) do
    throw s!"recursive byte-list tail must point to {d.bytes.enumName}; received {repr tail}"
  pure (d, head)

def layoutFor (program : Generic.Program Nat) (id : Fir.FunId) (streamCount : Nat) : Except String Layout := do
  let (d, head) ← inspectLayout program id streamCount
  unless head == .field || head == BigNatLower.limbsTy do
    throw s!"expected byte list with a field or limb head; received {describeType program (.named d.bytes.enumName [])}"
  pure d

def layout (program : Generic.Program Nat) (id : Fir.FunId) : Except String Layout :=
  layoutFor program id 3

/-- Wide natural-number lowering can propagate from arithmetic into the byte-list constructor.
The witness reader still provides a checked byte on every nonempty step. -/
def byteConverter (d : Layout) : Fn :=
  let base := WitnessIO.streamToDataByteListFn d.bytes
  if !d.byteIsLimbs then base else
    let nil := Aiur.Generic.Expr.construct d.bytes.enumName (some []) d.bytes.nilCtor []
    let cons := Aiur.Generic.Expr.construct d.bytes.enumName (some []) d.bytes.consCtor
      [callE "KernelPrim::klimbs_of_field" [vE "byte"], .store (callE base.name [vE "rest"])]
    let body := Aiur.Generic.Expr.letValue (.tuple [.bind "has_head", .bind "byte", .bind "rest"])
      (callE "IxVMIO::stream_step" [vE "s"])
      (Lower.matchE (vE "has_head") [(.literal 0, nil), (.wildcard, cons)])
    { base with body }

def checkedWord (ty : Lower.Ty) (input : Lower.Expr) : Lower.Expr :=
  let word := callE ParamsEntry.checkU32Name [input]
  if ty == BigNatLower.limbsTy then callE "KernelPrim::klimbs_of_field" [word] else word

/-- A generic object stores a public word in its bounded natural-number constructor. -/
def recordWord (ty : Lower.Ty) (input : Lower.Expr) : Lower.Expr :=
  let word := checkedWord ty input
  if ty == Lower.objTy then Lower.natE word else word

def checkedDigest (d : Layout) (name : String) : Lower.Expr :=
  .construct d.digest.enumName (some []) d.digest.mkCtor <| d.wordTypes.mapIdx fun n ty =>
    recordWord ty (.index (vE name) n)

def bridge (d : Layout) (id : Fir.FunId) : Fn :=
  let convert (x : String) := callE (WitnessIO.streamToDataByteListName d.bytes) [vE x]
  { name := "_recursive_inputs"
    params := publicParams ++ ["key", "claims", "proof"].map (·, WitnessIO.byteStreamTy)
    result := .field
    body := callE (funName id) [
      checkedDigest d "system_digest",
      checkedDigest d "claims_digest",
      convert "key", convert "claims", convert "proof"] }

private def readCheckedChannel (var : String) (ch : Nat) (next : Lower.Expr) : Lower.Expr :=
  .letValue (.tuple [.bind (var ++ "_idx"), .bind (var ++ "_len")])
    (.hint (.tuple [.field, .field]) (.tuple [Lower.litE ch, Lower.litE 0]) "stark.io.info") <|
  Lower.letE (var ++ "_clen") (callE ParamsEntry.checkU32Name [vE (var ++ "_len")]) <|
  Lower.letE var (callE "StarkIO::read_byte_stream"
    [Lower.litE ch, vE (var ++ "_idx"), vE (var ++ "_clen")]) next

/-- A successful call checks each witness stream length fits in 32 bits before reading it
through `StarkIO::read_byte_stream`, and requires the selected Lean verifier to return one. -/
def wrapper (i : Nat) : Fn :=
  { name := Lower.entryName i
    params := publicParams
    result := .tuple []
    isInline := false
    body :=
      readCheckedChannel "w0" 1 <|
      readCheckedChannel "w1" 2 <|
      readCheckedChannel "w2" 0 <|
      Lower.letE "ok"
        (callE (qualified "_recursive_inputs")
          [vE "system_digest", vE "claims_digest", vE "w0", vE "w1", vE "w2"]) <|
      Lower.seqE
        (.builtin (.assertEq (Lower.assertion "witness wrapper assertion failed"))
          [vE "ok", Lower.litE 1])
        (.tuple []) }

def install (p : Generic.Program Nat) (target : Fn) : Except String (Generic.Program Nat) :=
  match p.functions.find? (·.name == target.name) with
  | none => .ok { p with functions := p.functions ++ [target] }
  | some f => if f == target then .ok p else .error s!"recursive entry name collision: {target.name}"

/-- Add only adapters with checked layouts. An existing adapter of the same name must have
the identical body. The wrapper returns unit after asserting acceptance. -/
def attach (p : Generic.Program Nat) (source : Fir.Program) (exportIndex : Nat) :
    Except String (Generic.Program Nat) := do
  let some id := source.exports[exportIndex]? | throw "recursive verifier export missing"
  let d ← layout p id
  let p ← install p ParamsEntry.checkU32Fn
  let p ← install p (byteConverter d)
  let p ← install p (bridge d id)
  install p (wrapper exportIndex)

/-- The synthetic caller constrains inference to the Lean constructors used for this ABI.
It only supplies shape information and never appears in the compiled program. -/
def seedForNames (names : Std.HashMap String Ixon.Address) (src : Src.Program) (p : Fir.Program)
    (root : Fir.FunId) (streamCount : Nat) : Option Fir.Fun := do
  let lookupCtor (name : String) (arity : Nat) : Option Fir.CtorInfo := do
    let address ← names[name]?
    let cid ← src.lookup address
    let ci ← Fir.CtorInfo.ofKey p.ctors (.src cid)
    if ci.arity == arity then some ci else none
  let digest ← lookupCtor "StarkWire.Digest32Words.mk" 8
  let nil ← lookupCtor "StarkWire.ByteList.nil" 0
  let cons ← lookupCtor "StarkWire.ByteList.cons" 2
  let target ← p.fun? root
  guard (streamCount > 0 && target.params.length == 2 + streamCount)
  let .const rootCid _ := target.key | none
  let .src digestCtor := digest.key | none
  let .src nilCtor := nil.key | none
  let .src consCtor := cons.key | none
  let some (.ctor _ _ digestType ..) := src.decl? digestCtor | none
  let some (.ctor _ _ listType ..) := src.decl? nilCtor | none
  let some (.ctor _ _ tailType ..) := src.decl? consCtor | none
  guard (listType == tailType)
  let natType ← src.known.nat
  let decl ← src.decl? rootCid
  guard (StructuredEntry.matchesSignature natType
    (digestType :: digestType :: List.replicate streamCount listType) decl.type)
  let body : Fir.Code :=
    .bind 1 (.ctor nil []) <|
    .bind 2 (.ctor cons [.lit (.nat 255), .var 1]) <|
    .bind 3 (.ctor digest (List.replicate 8 StructuredEntry.u32FieldSeed)) <|
    .tcall root (.var 3 :: .var 3 :: List.replicate streamCount (.var 2))
  pure { key := .const 0 [], params := [(0, .tobj)], vars := 4, body }

def seedFor (env : Ixon.V3.Env) (src : Src.Program) (p : Fir.Program) (root : Fir.FunId)
    (streamCount : Nat) : Option Fir.Fun := do
  let names ← (Src.AutoHints.extractNamedMap env).toOption
  seedForNames names src p root streamCount

def inferWithNames (names : Std.HashMap String Ixon.Address) (src : Src.Program) (p : Fir.Program)
    (root : Fir.FunId) : Except String (Fir.Shape.ShapeCert × String) := do
  let some caller := seedForNames names src p root 3
    | throw "recursive entry requires the two StarkWire digests and three StarkWire byte streams"
  StructuredEntry.inferWithSeed src p caller

def infer (env : Ixon.V3.Env) (src : Src.Program) (p : Fir.Program) (root : Fir.FunId) :
    Except String (Fir.Shape.ShapeCert × String) :=
  match (Src.AutoHints.extractNamedMap env).toOption with
  | some names => inferWithNames names src p root
  | none => throw "recursive entry requires the two StarkWire digests and three StarkWire byte streams"

end IxCC.AiurBackend.RecursiveEntry
