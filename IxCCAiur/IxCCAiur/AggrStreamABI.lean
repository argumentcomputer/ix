import IxCCAiur.RecursiveEntry
import IxCCAiur.DirectByteRead

/-! # Aggregation step ABIs for the production keyed STARK advice channels -/

namespace IxCC.AiurBackend.AggrStreamABI

open Aiur
open Lower (Fn Expr qualified funName litE vE callE letE seqE assertion)

private def publicParams : List (String × Lower.Ty) :=
  [("allowed_digest", .array .field 8), ("out_claim_digest", .array .field 8)]

/-- Pair merges are indexed by the kinds of their two children (`false` for an IxVM child,
`true` for an aggregation child); flat merges are shapes `2..5`, structural merges `6..9`. -/
inductive Entry where
  | envelope
  | envelopeSplit
  | rangeLeaf
  | wrapIxvm
  | wrapAggregate
  | pairFlat (leftAggr rightAggr : Bool)
  | pairTree (leftAggr rightAggr : Bool)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Child kind as used by the key channel: `0` for IxVM, `1` for aggregation. -/
def kindOf (aggr : Bool) : Nat := if aggr then 1 else 0

private def kindTag (aggr : Bool) : String := if aggr then "aggr" else "ixvm"

private def kindName (aggr : Bool) : String := if aggr then "Aggr" else "Ixvm"

/-- Shape tag fixed by each specialized entry (`AggrPairEntry.pairFlatShape` / `pairTreeShape`
for pair merges); the envelope dispatches on the shape it reads. -/
def Entry.shape? : Entry → Option Nat
  | .envelope => none
  | .envelopeSplit => none
  | .rangeLeaf => some 10
  | .wrapIxvm => some 0
  | .wrapAggregate => some 1
  | .pairFlat l r => some (2 + 2 * kindOf l + kindOf r)
  | .pairTree l r => some (6 + 2 * kindOf l + kindOf r)

/-- Every entry; the eight pair merges cover shapes `2..9`. -/
def Entry.all : List Entry :=
  [.envelope, .envelopeSplit, .rangeLeaf, .wrapIxvm, .wrapAggregate] ++
    ([false, true].flatMap fun l => [false, true].map fun r => Entry.pairFlat l r) ++
    ([false, true].flatMap fun l => [false, true].map fun r => Entry.pairTree l r)

def Entry.publicName : Entry → String
  | .envelope => "MultiStark::ix_aggr"
  | .envelopeSplit => "MultiStark::ix_aggr"
  | .rangeLeaf => "MultiStark::ix_aggr_range_leaf"
  | .wrapIxvm => "MultiStark::ix_aggr_wrap_ixvm"
  | .wrapAggregate => "MultiStark::ix_aggr_wrap_aggregate"
  | .pairFlat l r => s!"MultiStark::ix_aggr_pair_flat_{kindTag l}_{kindTag r}"
  | .pairTree l r => s!"MultiStark::ix_aggr_pair_tree_{kindTag l}_{kindTag r}"

/-- Reserved entry names distinguish a full dispatcher from each specialized step. -/
def Entry.aliasAllowed (entry : Entry) (name : String) : Bool :=
  Entry.all.all fun other =>
    name != other.publicName || other.publicName == entry.publicName

#guard !Entry.wrapIxvm.aliasAllowed Entry.wrapAggregate.publicName
#guard !Entry.rangeLeaf.aliasAllowed Entry.envelope.publicName
#guard Entry.envelope.aliasAllowed "MultiStark::ix_aggr"
#guard Entry.envelopeSplit.aliasAllowed "MultiStark::ix_aggr"
#guard !(Entry.pairFlat false true).aliasAllowed (Entry.pairFlat true false).publicName
#guard !(Entry.pairTree true true).aliasAllowed (Entry.pairFlat true true).publicName
#guard (Entry.pairTree false true).aliasAllowed "MultiStark::ix_aggr_pair_tree_ixvm_aggr"
#guard Entry.all.length == 13
#guard (Entry.all.map Entry.publicName).eraseDups.length == 12
#guard (Entry.all.filterMap fun e => match e with
    | .pairFlat .. | .pairTree .. => e.shape? | _ => none) == [2, 3, 4, 5, 6, 7, 8, 9]

private def Entry.rootName : Entry → String
  | .envelope => "AggrEnvelope.verify"
  | .envelopeSplit => "AggrSplit.verify"
  | .rangeLeaf => "AggrStreamEntry.verifyRangeLeaf"
  | .wrapIxvm => "AggrWrapEntry.verifyWrapIxvm"
  | .wrapAggregate => "AggrWrapEntry.verifyWrapAggregate"
  | .pairFlat l r => s!"AggrPairEntry.verifyPairFlat{kindName l}{kindName r}"
  | .pairTree l r => s!"AggrPairEntry.verifyPairTree{kindName l}{kindName r}"

#guard (Entry.pairFlat false false).rootName == "AggrPairEntry.verifyPairFlatIxvmIxvm"
#guard (Entry.pairTree true false).rootName == "AggrPairEntry.verifyPairTreeAggrIxvm"

def Entry.bridgeName : Entry → String
  | .envelope => "_aggregation_envelope_input"
  | .envelopeSplit => "_aggregation_envelope_split_input"
  | .rangeLeaf => "_aggregation_range_inputs"
  | .wrapIxvm => "_aggregation_wrap_ixvm_inputs"
  | .wrapAggregate => "_aggregation_wrap_aggregate_inputs"
  | .pairFlat l r => s!"_aggregation_pair_flat_{kindTag l}_{kindTag r}_inputs"
  | .pairTree l r => s!"_aggregation_pair_tree_{kindTag l}_{kindTag r}_inputs"

private def childSlots (key : Nat) : List (String × Nat × Nat) :=
  [("allowed", 3, 0), ("shape", 6, 0), ("key", 1, key), ("claims", 2, 0), ("proof", 0, 0)]

/-- Slots shared by both pair forms, in the argument order of `AggrPairEntry.verifyPair*`:
the allowed blob, the shape hint, each child's key (selected by kind), claims and proof
(selected by child index), both children's claim preimages, and the output claim (key `2`). -/
private def pairHead (l r : Bool) : List (String × Nat × Nat) :=
  [("allowed", 3, 0), ("shape", 6, 0),
   ("key0", 1, kindOf l), ("claims0", 2, 0), ("proof0", 0, 0),
   ("key1", 1, kindOf r), ("claims1", 2, 1), ("proof1", 0, 1),
   ("pre0", 4, 0), ("pre1", 4, 1), ("output", 2, 2)]

/-- Assumption and axiom trees on the tree channel (left, right, output). -/
private def pairAsmAx : List (String × Nat × Nat) :=
  [("asm_left", 5, 3), ("asm_right", 5, 4), ("asm_out", 5, 5),
   ("ax_left", 5, 6), ("ax_right", 5, 7), ("ax_out", 5, 8)]

/-- Shape 10 uses both proof-channel keys. Child wraps select the verifying key
by child kind and use claim and proof slot zero. Pair merges read both children: flat merges
add the three subject trees, structural merges the counted path table on channel 6, key 1. -/
def Entry.slots : Entry → List (String × Nat × Nat)
  | .envelope => [("envelope", 0, 0)]
  | .envelopeSplit => [("envelope", 0, 0), ("vk0", 0, 1), ("claims0", 0, 2), ("proof0", 0, 3),
      ("vk1", 0, 4), ("claims1", 0, 5), ("proof1", 0, 6)]
  | .rangeLeaf => [("allowed", 3, 0), ("shape", 6, 0), ("key", 1, 0), ("output", 2, 2),
      ("preamble", 0, 0), ("shards", 0, 1)]
  | .wrapIxvm => childSlots 0
  | .wrapAggregate => childSlots 1
  | .pairFlat l r => pairHead l r ++
      [("subj_left", 5, 0), ("subj_right", 5, 1), ("subj_out", 5, 2)] ++ pairAsmAx
  | .pairTree l r => pairHead l r ++ pairAsmAx ++ [("paths", 6, 1)]

#guard (Entry.pairFlat false false).slots.length == 20
#guard (Entry.pairTree false false).slots.length == 18
-- Slot names are distinct, and so are the (channel, key) pairs of two children of distinct kinds.
#guard Entry.all.all fun e => (e.slots.map Prod.fst).eraseDups.length == e.slots.length
#guard Entry.all.all fun e => match e with
  | .pairFlat l r | .pairTree l r =>
    (e.slots.map Prod.snd).eraseDups.length + (if l == r then 1 else 0) == e.slots.length
  | _ => true

def Entry.rejected : Entry → String
  | .envelope => "aggregation step rejected"
  | .envelopeSplit => "aggregation split step rejected"
  | .rangeLeaf => "aggregation range leaf rejected"
  | .wrapIxvm => "aggregation IxVM child wrap rejected"
  | .wrapAggregate => "aggregation child wrap rejected"
  | .pairFlat .. => "aggregation flat pair merge rejected"
  | .pairTree .. => "aggregation structural pair merge rejected"

def readSlot : Fn :=
  { name := "_aggregation_read_slot"
    params := [("channel", .field), ("key", .field)]
    result := WitnessIO.byteStreamTy
    body := .letValue (.tuple [.bind "offset", .bind "length"])
      (.hint (.tuple [.field, .field]) (.tuple [vE "channel", vE "key"]) "stark.io.info")
      (letE "checked_len" (callE ParamsEntry.checkU32Name [vE "length"])
        (callE "StarkIO::read_byte_stream" [vE "channel", vE "offset", vE "checked_len"])) }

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

/-! ### Direct slot reads

`readSlot` returns a `Bytes::Stream` that `byteConverter` then copies into the program's byte list,
so every private byte is consed twice. For the plain layout the readers of `DirectByteRead` read
each slot straight into the program's byte list. -/

open DirectByteRead (readBytesFn readBlocksFn readSlotBytes readSlotBytesName)

def bridgeDirect (entry : Entry) (d : Layout) (root : Fir.FunId) : Fn :=
  { name := entry.bridgeName
    params := publicParams ++ entry.slots.map (fun s => (s.1, .named d.core.bytes.enumName []))
    result := .field
    body := callE (funName root)
      ([RecursiveEntry.checkedDigest d.core "allowed_digest", RecursiveEntry.checkedDigest d.core "out_claim_digest"]
        ++ entry.slots.map (fun s => vE s.1)) }

def wrapperDirect (entry : Entry) (i : Nat) : Fn :=
  let call := callE (qualified entry.bridgeName)
    ((publicParams.map Prod.fst ++ entry.slots.map Prod.fst).map vE)
  let done := letE "accepted" call
    (seqE (.builtin (.assertEq (assertion entry.rejected)) [vE "accepted", litE 1])
      (.tuple []))
  { name := Lower.entryName i
    params := publicParams
    result := .tuple []
    body := entry.slots.foldr (fun (name, ch, key) body =>
      letE name (callE (qualified readSlotBytesName) [litE ch, litE key]) body) done }

/-- The functions `attachDirect` installs: the direct readers when the byte list is an unboxed
`ByteList`, otherwise the same functions as `attach`. -/
def functionsDirect (entry : Entry) (d : Layout) (root : Fir.FunId) (i : Nat) : List Fn :=
  if d.boxedBytes || d.boxedTail || d.core.byteIsLimbs then functions entry d root i
  else
    [ParamsEntry.checkU32Fn, readBytesFn d.core.bytes, readBlocksFn d.core.bytes,
      readSlotBytes d.core.bytes, bridgeDirect entry d root, wrapperDirect entry i]

/-- `attach` with direct slot reads when the layout is plain, else `attach`. -/
def attachDirect (entry : Entry) (p : Generic.Program Nat) (source : Fir.Program) (i : Nat) :
    Except String (Generic.Program Nat) := do
  let some root := source.exports[i]? | throw "aggregation step export missing"
  let d ← layoutFor p root entry.slots.length
  (functionsDirect entry d root i).foldlM RecursiveEntry.install p

/-- Widening round for aggregation shape inference (see `inferWithNames`). -/
def aggregationWidenAfter : Nat := 64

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
  -- The aggregation closures are deep enough that Goldilocks bounds are still settling after the
  -- default widening round; widened to `2^64` they turn the extension arithmetic into BigNat.
  let (cert, diag) ← StructuredEntry.inferWithSeed src p seed (widenAfter := aggregationWidenAfter)
  pure (cert, diag ++ EntryBounds.diagSuffix
    (EntryBounds.report names src p cert EntryBounds.starkWireSeeded))

def infer (entry : Entry) (env : Ixon.V3.Env) (src : Src.Program) (p : Fir.Program) (root : Fir.FunId) :
    Except String (Fir.Shape.ShapeCert × String) := do
  let names ← Src.AutoHints.extractNamedMap env
  inferWithNames entry names src p root

end IxCC.AiurBackend.AggrStreamABI
