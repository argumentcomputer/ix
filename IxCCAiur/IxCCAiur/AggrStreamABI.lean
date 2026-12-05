import IxCCAiur.RecursiveEntry

/-! # Aggregation step ABIs for the production keyed STARK advice channels -/

namespace IxCC.AiurBackend.AggrStreamABI

open Aiur
open Lower (Fn Expr qualified funName litE vE callE letE seqE assertion)

private def publicParams : List (String × Lower.Ty) :=
  [("allowed_digest", .array .field 8), ("out_claim_digest", .array .field 8)]

inductive Entry where
  | envelope
  | rangeLeaf
  | wrapIxvm
  | wrapAggregate
  deriving BEq, DecidableEq, Repr, Inhabited

def Entry.publicName : Entry → String
  | .envelope => "MultiStark::ix_aggr"
  | .rangeLeaf => "MultiStark::ix_aggr_range_leaf"
  | .wrapIxvm => "MultiStark::ix_aggr_wrap_ixvm"
  | .wrapAggregate => "MultiStark::ix_aggr_wrap_aggregate"

/-- Reserved entry names distinguish a full dispatcher from each specialized step. -/
def Entry.aliasAllowed (entry : Entry) (name : String) : Bool :=
  [Entry.envelope, .rangeLeaf, .wrapIxvm, .wrapAggregate].all fun other =>
    name != other.publicName || other == entry

#guard !Entry.wrapIxvm.aliasAllowed Entry.wrapAggregate.publicName
#guard !Entry.rangeLeaf.aliasAllowed Entry.envelope.publicName
#guard Entry.envelope.aliasAllowed "MultiStark::ix_aggr"

private def Entry.rootName : Entry → String
  | .envelope => "AggrEnvelope.verify"
  | .rangeLeaf => "AggrStreamEntry.verifyRangeLeaf"
  | .wrapIxvm => "AggrWrapEntry.verifyWrapIxvm"
  | .wrapAggregate => "AggrWrapEntry.verifyWrapAggregate"

def Entry.bridgeName : Entry → String
  | .envelope => "_aggregation_envelope_input"
  | .rangeLeaf => "_aggregation_range_inputs"
  | .wrapIxvm => "_aggregation_wrap_ixvm_inputs"
  | .wrapAggregate => "_aggregation_wrap_aggregate_inputs"

private def childSlots (key : Nat) : List (String × Nat × Nat) :=
  [("allowed", 3, 0), ("shape", 6, 0), ("key", 1, key), ("claims", 2, 0), ("proof", 0, 0)]

/-- Shape 10 uses both proof-channel keys. Child wraps select the verifying key
by child kind and use claim and proof slot zero. -/
def Entry.slots : Entry → List (String × Nat × Nat)
  | .envelope => [("envelope", 0, 0)]
  | .rangeLeaf => [("allowed", 3, 0), ("shape", 6, 0), ("key", 1, 0), ("output", 2, 2),
      ("preamble", 0, 0), ("shards", 0, 1)]
  | .wrapIxvm => childSlots 0
  | .wrapAggregate => childSlots 1

private def Entry.rejected : Entry → String
  | .envelope => "aggregation step rejected"
  | .rangeLeaf => "aggregation range leaf rejected"
  | .wrapIxvm => "aggregation IxVM child wrap rejected"
  | .wrapAggregate => "aggregation child wrap rejected"

def readSlot : Fn :=
  { name := "_aggregation_read_slot"
    params := [("channel", .field), ("key", .field)]
    result := WitnessIO.byteStreamTy
    body := .letValue (.tuple [.bind "offset", .bind "length"])
      (.hint (.tuple [.field, .field]) (.tuple [vE "channel", vE "key"]) "stark.io.info")
      (callE "StarkIO::read_byte_stream" [vE "channel", vE "offset", vE "length"]) }

structure Layout where
  core : RecursiveEntry.Layout
  boxedBytes : Bool
  boxedTail : Bool

/-- Widened byte heads use the ordinary `Obj.N(Field)` constructor. Its shape is
checked before the adapter can box a byte returned by the reader. -/
def layoutFor (program : Generic.Program Nat) (root : Fir.FunId) (count : Nat) : Except String Layout := do
  let (d, head, tail) ← RecursiveEntry.inspectFields program root count
  let boxedHead := head == Lower.objTy
  let boxedTail := tail == Lower.objTy
  unless tail == .ptr (.named d.bytes.enumName []) || boxedTail do
    throw s!"unsupported aggregation byte-list tail {repr tail}"
  unless boxedHead || head == .field || (head == BigNatLower.limbsTy && !boxedTail) do
    throw s!"unsupported aggregation byte-list head {repr head}"
  if boxedHead || boxedTail || d.wordTypes.contains Lower.objTy then
    let some obj := program.enums.find? (·.name == Lower.objName) | throw "missing Obj for boxed input"
    let ctor (name : String) (fields : List Lower.Ty) :=
      obj.constructors.any (fun c => c.name == name && c.fields == fields)
    unless obj.typeParams.isEmpty && ctor "N" [.field] do
      throw "boxed aggregation values require Obj.N(Field)"
    if boxedTail then
      unless ctor d.bytes.nilCtor [] && ctor d.bytes.consCtor [Lower.ptrObjTy, Lower.ptrObjTy] do
        throw s!"boxed list tail requires Obj.{d.bytes.nilCtor}() and Obj.{d.bytes.consCtor}(&Obj, &Obj)"
  pure ⟨d, boxedHead, boxedTail⟩

def byteConverter (d : Layout) : Fn :=
  if d.boxedTail then WitnessIO.streamToTailObjByteListFn d.core.bytes d.boxedBytes
  else if d.boxedBytes then WitnessIO.streamToObjByteListFn d.core.bytes
  else RecursiveEntry.byteConverter d.core

def bridge (entry : Entry) (d : Layout) (root : Fir.FunId) : Fn :=
  let convert (slot : String × Nat × Nat) :=
    callE (byteConverter d).name [vE slot.1]
  { name := entry.bridgeName
    params := publicParams ++ entry.slots.map (fun s => (s.1, WitnessIO.byteStreamTy))
    result := .field
    body := callE (funName root)
      ([RecursiveEntry.checkedDigest d.core "allowed_digest", RecursiveEntry.checkedDigest d.core "out_claim_digest"]
        ++ entry.slots.map convert) }

def wrapper (entry : Entry) (i : Nat) : Fn :=
  let call := callE (qualified entry.bridgeName)
    ((publicParams.map Prod.fst ++ entry.slots.map Prod.fst).map vE)
  let done := letE "accepted" call
    (seqE (.builtin (.assertEq (assertion entry.rejected)) [vE "accepted", litE 1])
      (.tuple []))
  { name := Lower.entryName i
    params := publicParams
    result := .tuple []
    body := entry.slots.foldr (fun (name, ch, key) body =>
      letE name (callE (qualified readSlot.name) [litE ch, litE key]) body) done }

/-- These are precisely the functions checked in the prepared source World. -/
def functions (entry : Entry) (d : Layout) (root : Fir.FunId) (i : Nat) : List Fn :=
  let spine := if d.boxedTail then [WitnessIO.streamToObjSpineFn d.core.bytes] else []
  spine ++ [ParamsEntry.checkU32Fn, byteConverter d, readSlot, bridge entry d root, wrapper entry i]

def attach (entry : Entry) (p : Generic.Program Nat) (source : Fir.Program) (i : Nat) :
    Except String (Generic.Program Nat) := do
  let some root := source.exports[i]? | throw "aggregation step export missing"
  let d ← layoutFor p root entry.slots.length
  (functions entry d root i).foldlM RecursiveEntry.install p

def inferWithNames (entry : Entry) (names : Std.HashMap String Ixon.Address) (src : Src.Program)
    (p : Fir.Program) (root : Fir.FunId) : Except String (Fir.Shape.ShapeCert × String) := do
  let expected? := names[entry.rootName]?.bind src.lookup
  let actual? := do
    let target ← p.fun? root
    let .const cid _ := target.key | none
    pure cid
  unless expected?.isSome && actual? == expected? do
    throw s!"aggregation entry {entry.publicName} requires the source root {entry.rootName}"
  let some seed := RecursiveEntry.seedForNames names src p root entry.slots.length
    | throw s!"aggregation step requires two digests followed by {entry.slots.length} byte streams"
  StructuredEntry.inferWithSeed src p seed

def infer (entry : Entry) (env : Ixon.V3.Env) (src : Src.Program) (p : Fir.Program) (root : Fir.FunId) :
    Except String (Fir.Shape.ShapeCert × String) := do
  let names ← Src.AutoHints.extractNamedMap env
  inferWithNames entry names src p root

end IxCC.AiurBackend.AggrStreamABI
