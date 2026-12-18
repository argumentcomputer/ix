import IxCCAiur.RecursiveEntry
import IxCCAiur.DirectByteRead
import IxCCAiur.DirectByteRead8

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
  | envelopeSplitFixed
  | envelopeSplitFixed8
  | rangeLeaf
  | wrapIxvm
  | wrapAggregate
  | pairFlat (leftAggr rightAggr : Bool)
  | pairTree (leftAggr rightAggr : Bool)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- True iff the entry takes a leading `FixedKeyBox` parameter before the two public digests. -/
def Entry.hasFixedKeyBox : Entry → Bool
  | .envelopeSplitFixed | .envelopeSplitFixed8 => true
  | _ => false

/-- True iff the entry reads `proof0` and `proof1` as packed `StarkWire.Bytes8` streams. -/
def Entry.hasStream8 : Entry → Bool
  | .envelopeSplitFixed8 => true
  | _ => false

/-- Child kind as used by the key channel: `0` for IxVM, `1` for aggregation. -/
def kindOf (aggr : Bool) : Nat := if aggr then 1 else 0

private def kindTag (aggr : Bool) : String := if aggr then "aggr" else "ixvm"

private def kindName (aggr : Bool) : String := if aggr then "Aggr" else "Ixvm"

/-- Shape tag fixed by each specialized entry (`AggrPairEntry.pairFlatShape` / `pairTreeShape`
for pair merges); the envelope dispatches on the shape it reads. -/
def Entry.shape? : Entry → Option Nat
  | .envelope => none
  | .envelopeSplit => none
  | .envelopeSplitFixed => none
  | .envelopeSplitFixed8 => none
  | .rangeLeaf => some 10
  | .wrapIxvm => some 0
  | .wrapAggregate => some 1
  | .pairFlat l r => some (2 + 2 * kindOf l + kindOf r)
  | .pairTree l r => some (6 + 2 * kindOf l + kindOf r)

/-- Every entry; the eight pair merges cover shapes `2..9`. -/
def Entry.all : List Entry :=
  [.envelope, .envelopeSplit, .envelopeSplitFixed, .envelopeSplitFixed8, .rangeLeaf, .wrapIxvm, .wrapAggregate] ++
    ([false, true].flatMap fun l => [false, true].map fun r => Entry.pairFlat l r) ++
    ([false, true].flatMap fun l => [false, true].map fun r => Entry.pairTree l r)

def Entry.publicName : Entry → String
  | .envelope => "MultiStark::ix_aggr"
  | .envelopeSplit => "MultiStark::ix_aggr"
  | .envelopeSplitFixed => "MultiStark::ix_aggr"
  | .envelopeSplitFixed8 => "MultiStark::ix_aggr"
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
#guard Entry.envelopeSplitFixed.aliasAllowed "MultiStark::ix_aggr"
#guard !(Entry.pairFlat false true).aliasAllowed (Entry.pairFlat true false).publicName
#guard !(Entry.pairTree true true).aliasAllowed (Entry.pairFlat true true).publicName
#guard (Entry.pairTree false true).aliasAllowed "MultiStark::ix_aggr_pair_tree_ixvm_aggr"
#guard Entry.all.length == 15
#guard (Entry.all.map Entry.publicName).eraseDups.length == 12
#guard (Entry.all.filterMap fun e => match e with
    | .pairFlat .. | .pairTree .. => e.shape? | _ => none) == [2, 3, 4, 5, 6, 7, 8, 9]

private def Entry.rootName : Entry → String
  | .envelope => "AggrEnvelope.verify"
  | .envelopeSplit => "AggrSplit.verify"
  | .envelopeSplitFixed => "AggrSplitFixed.verify"
  | .envelopeSplitFixed8 => "AggrSplitFixed8.verify"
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
  | .envelopeSplitFixed => "_aggregation_envelope_split_fixed_input"
  | .envelopeSplitFixed8 => "_aggregation_envelope_split_fixed8_input"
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
  | .envelopeSplitFixed | .envelopeSplitFixed8 => [("envelope", 0, 0), ("vk0", 0, 1), ("claims0", 0, 2), ("proof0", 0, 3),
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
  | .envelopeSplitFixed => "aggregation split fixed step rejected"
  | .envelopeSplitFixed8 => "aggregation split fixed8 step rejected"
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

/-! ### Fixed-`IxVM`-VK split envelope entry (`FixedKeyBox` leading argument) -/

/-- Lowered `FixedKeyBox` enum layout inspected on a fixed-key aggregation root. -/
structure FixedKeyBoxDesc where
  enumName : String
  nilCtor : String
  isPtr : Bool
  deriving Repr, BEq, DecidableEq

/-- Construct the empty `FixedKeyBox.nil` (pointer-boxed when `isPtr = true`) once at entry. -/
def fixedNilExpr (fk : FixedKeyBoxDesc) : Lower.Expr :=
  let e := Aiur.Generic.Expr.construct fk.enumName (some []) fk.nilCtor []
  if fk.isPtr then .store e else e

/-- Inspect a fixed-key aggregation root `(fk : FixedKeyBox, a c : Digest32Words, s0..s{count-1} : ByteList) -> Field`. -/
def layoutForFixed (program : Generic.Program Nat) (root : Fir.FunId) (count : Nat) :
    Except String (FixedKeyBoxDesc × Layout) := do
  let some target := program.functions.find? (·.name == funName root)
    | throw "fixed aggregation entry function missing"
  let (_, fkTy) :: (_, sys) :: (_, claims) :: (_, keyBytes) :: rest := target.params
    | throw "fixed aggregation entry requires FixedKeyBox, two digests, and its byte streams"
  unless rest.length + 1 == count && sys == claims &&
      rest.all (fun param => param.2 == keyBytes) &&
      target.result == .field && target.typeParams.isEmpty do
    throw s!"incompatible fixed aggregation entry signature: {repr target.params} -> {repr target.result}"
  let (fkEnum, fkIsPtr) ← match fkTy with
    | .ptr (.named nm []) => pure (nm, true)
    | .named nm [] => pure (nm, false)
    | _ => throw s!"expected a FixedKeyBox enum or pointer; received {repr fkTy}"
  let some fkDecl := program.enums.find? (·.name == fkEnum)
    | throw s!"FixedKeyBox enum {fkEnum} missing"
  let some fkNil := fkDecl.constructors.find? (·.fields.isEmpty)
    | throw s!"FixedKeyBox enum {fkEnum} missing nullary nil constructor"
  unless fkDecl.typeParams.isEmpty do
    throw s!"FixedKeyBox enum {fkEnum} must be monomorphic"
  let .named digestName [] := sys | throw s!"expected a digest record; received {repr sys}"
  let some ed := program.enums.find? (·.name == digestName) | throw "digest enum missing"
  let [ctor] := ed.constructors | throw "digest record must have a single constructor"
  unless ed.typeParams.isEmpty && ctor.fields.length == 8 &&
      ctor.fields.all (fun ty => ty == .field || ty == BigNatLower.limbsTy || ty == Lower.objTy) do
    throw s!"expected eight field, boxed-natural or limb words for digest; received {repr sys}"
  let .named listName [] := keyBytes | throw s!"expected a byte list; received {repr keyBytes}"
  let some listDecl := program.enums.find? (·.name == listName) | throw "byte list enum missing"
  let some nil := listDecl.constructors.find? (·.fields.isEmpty) | throw "missing empty byte list"
  let some cons := listDecl.constructors.find? (!·.fields.isEmpty) | throw "missing byte cons"
  let [head, tail] := cons.fields | throw "byte cons must have a head and a tail"
  unless listDecl.typeParams.isEmpty && listDecl.constructors.length == 2 do
    throw s!"expected a monomorphic two-constructor byte list; received {repr keyBytes}"
  let core : RecursiveEntry.Layout :=
    ⟨⟨digestName, ctor.name⟩, ctor.fields, ⟨listName, nil.name, cons.name⟩,
      head == BigNatLower.limbsTy⟩
  let boxedHead := head == Lower.objTy
  let boxedTail := tail == Lower.objTy
  unless tail == .ptr (.named core.bytes.enumName []) || boxedTail do
    throw s!"unsupported aggregation byte-list tail {repr tail}"
  unless boxedHead || head == .field || (head == BigNatLower.limbsTy && !boxedTail) do
    throw s!"unsupported aggregation byte-list head {repr head}"
  if boxedHead || boxedTail || core.wordTypes.contains Lower.objTy then
    let some obj := program.enums.find? (·.name == Lower.objName) | throw "missing Obj for boxed input"
    let hasCtor (name : String) (fields : List Lower.Ty) :=
      obj.constructors.any (fun c => c.name == name && c.fields == fields)
    unless obj.typeParams.isEmpty && hasCtor "N" [.field] do
      throw "boxed aggregation values require Obj.N(Field)"
    if boxedTail then
      unless hasCtor core.bytes.nilCtor [] && hasCtor core.bytes.consCtor [Lower.ptrObjTy, Lower.ptrObjTy] do
        throw s!"boxed list tail requires Obj.{core.bytes.nilCtor}() and Obj.{core.bytes.consCtor}(&Obj, &Obj)"
  pure (⟨fkEnum, fkNil.name, fkIsPtr⟩, ⟨core, boxedHead, boxedTail⟩)

def bridgeFixed (entry : Entry) (fk : FixedKeyBoxDesc) (d : Layout) (root : Fir.FunId) : Fn :=
  let convert (slot : String × Nat × Nat) :=
    callE (byteConverter d).name [vE slot.1]
  { name := entry.bridgeName
    params := publicParams ++ entry.slots.map (fun s => (s.1, WitnessIO.byteStreamTy))
    result := .field
    body := callE (funName root)
      ([fixedNilExpr fk,
        RecursiveEntry.checkedDigest d.core "allowed_digest",
        RecursiveEntry.checkedDigest d.core "out_claim_digest"]
        ++ entry.slots.map convert) }

def functionsFixed (entry : Entry) (fk : FixedKeyBoxDesc) (d : Layout) (root : Fir.FunId)
    (i : Nat) : List Fn :=
  let spine := if d.boxedTail then [WitnessIO.streamToObjSpineFn d.core.bytes] else []
  spine ++ [ParamsEntry.checkU32Fn, byteConverter d, readSlot, bridgeFixed entry fk d root, wrapper entry i]

def bridgeDirectFixed (entry : Entry) (fk : FixedKeyBoxDesc) (d : Layout) (root : Fir.FunId) : Fn :=
  { name := entry.bridgeName
    params := publicParams ++ entry.slots.map (fun s => (s.1, .named d.core.bytes.enumName []))
    result := .field
    body := callE (funName root)
      ([fixedNilExpr fk,
        RecursiveEntry.checkedDigest d.core "allowed_digest",
        RecursiveEntry.checkedDigest d.core "out_claim_digest"]
        ++ entry.slots.map (fun s => vE s.1)) }

def functionsDirectFixed (entry : Entry) (fk : FixedKeyBoxDesc) (d : Layout) (root : Fir.FunId)
    (i : Nat) : List Fn :=
  if d.boxedBytes || d.boxedTail || d.core.byteIsLimbs then functionsFixed entry fk d root i
  else
    [ParamsEntry.checkU32Fn, readBytesFn d.core.bytes, readBlocksFn d.core.bytes,
      readSlotBytes d.core.bytes, bridgeDirectFixed entry fk d root, wrapperDirect entry i]

def attachDirectFixed (entry : Entry) (p : Generic.Program Nat) (source : Fir.Program) (i : Nat) :
    Except String (Generic.Program Nat) := do
  let some root := source.exports[i]? | throw "fixed aggregation step export missing"
  let (fk, d) ← layoutForFixed p root entry.slots.length
  (functionsDirectFixed entry fk d root i).foldlM RecursiveEntry.install p

open DirectByteRead8 (DataBytes8Desc readBytes8Fn readBlocks8Fn readSlotBytes8 readSlotBytes8Name)

/-- True iff the slot name carries a packed `Bytes8` proof stream. -/
def isProofSlot (name : String) : Bool := name == "proof0" || name == "proof1"

/-- Inspect a fixed-key aggregation root whose `proof0`/`proof1` slots have type `StarkWire.Bytes8`. -/
def layoutForFixed8 (program : Generic.Program Nat) (root : Fir.FunId) :
    Except String (FixedKeyBoxDesc × Layout × DataBytes8Desc × Bool) := do
  let some target := program.functions.find? (·.name == funName root)
    | throw "fixed8 aggregation entry function missing"
  let [(_, fkTy), (_, sys), (_, claims), (_, envTy), (_, k0Ty), (_, c0Ty), (_, p0Ty),
       (_, k1Ty), (_, c1Ty), (_, p1Ty)] := target.params
    | throw s!"fixed8 aggregation entry requires 10 params, got {target.params.length}"
  unless sys == claims && k0Ty == envTy && c0Ty == envTy && k1Ty == envTy && c1Ty == envTy &&
      p1Ty == p0Ty && target.result == .field && target.typeParams.isEmpty do
    throw s!"incompatible fixed8 aggregation entry signature: {repr target.params} -> {repr target.result}"
  let (fkEnum, fkIsPtr) ← match fkTy with
    | .ptr (.named nm []) => pure (nm, true)
    | .named nm [] => pure (nm, false)
    | _ => throw s!"expected a FixedKeyBox enum or pointer; received {repr fkTy}"
  let some fkDecl := program.enums.find? (·.name == fkEnum)
    | throw s!"FixedKeyBox enum {fkEnum} missing"
  let some fkNil := fkDecl.constructors.find? (·.fields.isEmpty)
    | throw s!"FixedKeyBox enum {fkEnum} missing nullary nil constructor"
  unless fkDecl.typeParams.isEmpty do
    throw s!"FixedKeyBox enum {fkEnum} must be monomorphic"
  let .named digestName [] := sys | throw s!"expected a digest record; received {repr sys}"
  let some ed := program.enums.find? (·.name == digestName) | throw "digest enum missing"
  let [ctor] := ed.constructors | throw "digest record must have a single constructor"
  unless ed.typeParams.isEmpty && ctor.fields.length == 8 &&
      ctor.fields.all (fun ty => ty == .field || ty == BigNatLower.limbsTy || ty == Lower.objTy) do
    throw s!"expected eight field, boxed-natural or limb words for digest; received {repr sys}"
  let .named listName [] := envTy | throw s!"expected a byte list; received {repr envTy}"
  let some listDecl := program.enums.find? (·.name == listName) | throw "byte list enum missing"
  let some nil := listDecl.constructors.find? (·.fields.isEmpty) | throw "missing empty byte list"
  let some cons := listDecl.constructors.find? (!·.fields.isEmpty) | throw "missing byte cons"
  let [head, tail] := cons.fields | throw "byte cons must have a head and a tail"
  unless listDecl.typeParams.isEmpty && listDecl.constructors.length == 2 do
    throw s!"expected a monomorphic two-constructor byte list; received {repr envTy}"
  let (b8Name, b8IsPtr) ← match p0Ty with
    | .ptr (.named nm []) => pure (nm, true)
    | .named nm [] => pure (nm, false)
    | _ => throw s!"expected a Bytes8 enum or pointer; received {repr p0Ty}"
  let some b8Decl := program.enums.find? (·.name == b8Name) | throw s!"Bytes8 enum {b8Name} missing"
  let some b8Nil := b8Decl.constructors.find? (·.fields.isEmpty) | throw "missing Bytes8.nil"
  let some b8Cons8 := b8Decl.constructors.find? (·.fields.length == 9) | throw "missing Bytes8.cons8"
  let some b8Cons1 := b8Decl.constructors.find? (·.fields.length == 2) | throw "missing Bytes8.cons1"
  let b8Ptr : Lower.Ty := .ptr (.named b8Name [])
  unless b8Decl.typeParams.isEmpty && b8Decl.constructors.length == 3 &&
      b8Cons8.fields == (List.replicate 8 .field ++ [b8Ptr]) &&
      b8Cons1.fields == [.field, b8Ptr] do
    throw s!"unsupported Bytes8 layout for {b8Name}: {repr b8Decl.constructors}"
  let core : RecursiveEntry.Layout :=
    ⟨⟨digestName, ctor.name⟩, ctor.fields, ⟨listName, nil.name, cons.name⟩,
      head == BigNatLower.limbsTy⟩
  pure (⟨fkEnum, fkNil.name, fkIsPtr⟩, ⟨core, head == Lower.objTy, tail == Lower.objTy⟩,
    ⟨b8Name, b8Nil.name, b8Cons8.name, b8Cons1.name⟩, b8IsPtr)

def bridgeDirectFixed8 (entry : Entry) (fk : FixedKeyBoxDesc) (d : Layout) (b8 : DataBytes8Desc)
    (b8IsPtr : Bool) (root : Fir.FunId) : Fn :=
  { name := entry.bridgeName
    params := publicParams ++ entry.slots.map (fun s =>
      (s.1, .named (if isProofSlot s.1 then b8.enumName else d.core.bytes.enumName) []))
    result := .field
    body := callE (funName root)
      ([fixedNilExpr fk,
        RecursiveEntry.checkedDigest d.core "allowed_digest",
        RecursiveEntry.checkedDigest d.core "out_claim_digest"]
        ++ entry.slots.map (fun s =>
          if isProofSlot s.1 && b8IsPtr then .store (vE s.1) else vE s.1)) }

def wrapperDirect8 (entry : Entry) (i : Nat) : Fn :=
  let call := callE (qualified entry.bridgeName)
    ((publicParams.map Prod.fst ++ entry.slots.map Prod.fst).map vE)
  let done := letE "accepted" call
    (seqE (.builtin (.assertEq (assertion entry.rejected)) [vE "accepted", litE 1])
      (.tuple []))
  { name := Lower.entryName i
    params := publicParams
    result := .tuple []
    body := entry.slots.foldr (fun (name, ch, key) body =>
      let reader := if isProofSlot name then readSlotBytes8Name else readSlotBytesName
      letE name (callE (qualified reader) [litE ch, litE key]) body) done }

def functionsDirectFixed8 (entry : Entry) (fk : FixedKeyBoxDesc) (d : Layout) (b8 : DataBytes8Desc)
    (b8IsPtr : Bool) (root : Fir.FunId) (i : Nat) : List Fn :=
  [ParamsEntry.checkU32Fn, readBytesFn d.core.bytes, readBlocksFn d.core.bytes,
    readSlotBytes d.core.bytes, readBytes8Fn b8, readBlocks8Fn b8, readSlotBytes8 b8,
    bridgeDirectFixed8 entry fk d b8 b8IsPtr root, wrapperDirect8 entry i]

/-- Dispatch `attachDirect` vs `attachDirectFixed` vs `attachDirectFixed8`. -/
def attachDirectEntry (entry : Entry) (p : Generic.Program Nat) (source : Fir.Program) (i : Nat) :
    Except String (Generic.Program Nat) := do
  if entry.hasStream8 then
    let some root := source.exports[i]? | throw "fixed8 aggregation step export missing"
    let (fk, d, b8, b8IsPtr) ← layoutForFixed8 p root
    (functionsDirectFixed8 entry fk d b8 b8IsPtr root i).foldlM RecursiveEntry.install p
  else if entry.hasFixedKeyBox then attachDirectFixed entry p source i
  else attachDirect entry p source i

/-- Resolve the expected direct entry adapter functions for `entry` against `program`. -/
def directEntryFunctionsFor (entry : Entry) (program : Generic.Program Nat)
    (root : Fir.FunId) (i : Nat) : Except String (List Fn) := do
  if entry.hasStream8 then
    let (fk, d, b8, b8IsPtr) ← layoutForFixed8 program root
    pure (functionsDirectFixed8 entry fk d b8 b8IsPtr root i)
  else if entry.hasFixedKeyBox then
    let (fk, d) ← layoutForFixed program root entry.slots.length
    pure (functionsDirectFixed entry fk d root i)
  else
    let d ← layoutFor program root entry.slots.length
    pure (functionsDirect entry d root i)

/-- Synthetic shape-inference seed for fixed-key aggregation entries: constructs both
`FixedKeyBox.nil` and `FixedKeyBox.box (FixedKeyData.mk ...) nil` so `FixedKeyBox` is
pointer-boxed (`dataIsPtr = true`) and all `FixedKeyData` constructors appear in `cert.datas`. -/
def seedForFixedNames (names : Std.HashMap String Ixon.Address) (src : Src.Program)
    (p : Fir.Program) (root : Fir.FunId) (streamCount : Nat) : Option Fir.Fun := do
  let lookupCtor (name : String) (arity : Nat) : Option Fir.CtorInfo := do
    let address ← names[name]?
    let cid ← src.lookup address
    let ci ← Fir.CtorInfo.ofKey p.ctors (.src cid)
    if ci.arity == arity then some ci else none
  let ctorType (ci : Fir.CtorInfo) : Option Src.CId := do
    let .src cid := ci.key | none
    let some (.ctor _ _ ind ..) := src.decl? cid | none
    pure ind
  let fkNil ← lookupCtor "FixedIxvmPure.FixedKeyBox.nil" 0
  let fkBox ← lookupCtor "FixedIxvmPure.FixedKeyBox.box" 2
  let fkData ← lookupCtor "FixedIxvmPure.FixedKeyData.mk" 9
  let lkRow ← lookupCtor "FixedIxvmPure.FixedLookupRow.mk" 3
  let lkNil ← lookupCtor "FixedIxvmPure.FixedLookupList.nil" 0
  let lkCons ← lookupCtor "FixedIxvmPure.FixedLookupList.cons" 2
  let circRow ← lookupCtor "FixedIxvmPure.FixedCircuitRow.mk" 13
  let circNil ← lookupCtor "FixedIxvmPure.FixedCircuitList.nil" 0
  let circCons ← lookupCtor "FixedIxvmPure.FixedCircuitList.cons" 2
  let natNil ← lookupCtor "StarkWire.NatList.nil" 0
  let nodeNil ← lookupCtor "StarkWire.SysNodeList.nil" 0
  let u64Nil ← lookupCtor "StarkWire.U64List.nil" 0
  let digest ← lookupCtor "StarkWire.Digest32Words.mk" 8
  let nil ← lookupCtor "StarkWire.ByteList.nil" 0
  let cons ← lookupCtor "StarkWire.ByteList.cons" 2
  let target ← p.fun? root
  guard (streamCount > 0 && target.params.length == 3 + streamCount)
  let .const rootCid _ := target.key | none
  let fkBoxType ← ctorType fkNil
  let fkBoxType2 ← ctorType fkBox
  let digestType ← ctorType digest
  let listType ← ctorType nil
  let tailType ← ctorType cons
  guard (fkBoxType == fkBoxType2 && listType == tailType)
  let natType ← src.known.nat
  let decl ← src.decl? rootCid
  guard (StructuredEntry.matchesSignature natType
    (fkBoxType :: digestType :: digestType :: List.replicate streamCount listType) decl.type)
  let u32 := StructuredEntry.u32FieldSeed
  let body : Fir.Code :=
    .bind 1 (.ctor nil []) <|
    .bind 2 (.ctor cons [.lit (.nat 255), .var 1]) <|
    .bind 3 (.ctor digest (List.replicate 8 u32)) <|
    .bind 4 (.ctor natNil []) <|
    .bind 5 (.ctor nodeNil []) <|
    .bind 6 (.ctor u64Nil []) <|
    .bind 7 (.ctor lkRow [u32, u32, u32]) <|
    .bind 8 (.ctor lkNil []) <|
    .bind 9 (.ctor lkCons [.var 7, .var 8]) <|
    .bind 10 (.ctor circRow (List.replicate 13 u32)) <|
    .bind 11 (.ctor circNil []) <|
    .bind 12 (.ctor circCons [.var 10, .var 11]) <|
    .bind 13 (.ctor fkData [.var 4, .var 5, .var 4, .var 9, .var 12, .var 6, .var 6, .var 4, .var 4]) <|
    .bind 14 (.ctor fkNil []) <|
    .bind 15 (.ctor fkBox [.var 13, .var 14]) <|
    .tcall root (.var 15 :: .var 3 :: .var 3 :: List.replicate streamCount (.var 2))
  pure { key := .const 0 [], params := [(0, .tobj)], vars := 16, body }

/-- Synthetic shape-inference seed for fixed-key aggregation entries with packed `Bytes8` proof
slots (`proof0`, `proof1`). Seeds all `Bytes8` byte fields at `255` (`< 256`). -/
def seedForFixed8Names (names : Std.HashMap String Ixon.Address) (src : Src.Program)
    (p : Fir.Program) (root : Fir.FunId) : Option Fir.Fun := do
  let lookupCtor (name : String) (arity : Nat) : Option Fir.CtorInfo := do
    let address ← names[name]?
    let cid ← src.lookup address
    let ci ← Fir.CtorInfo.ofKey p.ctors (.src cid)
    if ci.arity == arity then some ci else none
  let ctorType (ci : Fir.CtorInfo) : Option Src.CId := do
    let .src cid := ci.key | none
    let some (.ctor _ _ ind ..) := src.decl? cid | none
    pure ind
  let fkNil ← lookupCtor "FixedIxvmPure.FixedKeyBox.nil" 0
  let fkBox ← lookupCtor "FixedIxvmPure.FixedKeyBox.box" 2
  let fkData ← lookupCtor "FixedIxvmPure.FixedKeyData.mk" 9
  let lkRow ← lookupCtor "FixedIxvmPure.FixedLookupRow.mk" 3
  let lkNil ← lookupCtor "FixedIxvmPure.FixedLookupList.nil" 0
  let lkCons ← lookupCtor "FixedIxvmPure.FixedLookupList.cons" 2
  let circRow ← lookupCtor "FixedIxvmPure.FixedCircuitRow.mk" 13
  let circNil ← lookupCtor "FixedIxvmPure.FixedCircuitList.nil" 0
  let circCons ← lookupCtor "FixedIxvmPure.FixedCircuitList.cons" 2
  let natNil ← lookupCtor "StarkWire.NatList.nil" 0
  let nodeNil ← lookupCtor "StarkWire.SysNodeList.nil" 0
  let u64Nil ← lookupCtor "StarkWire.U64List.nil" 0
  let digest ← lookupCtor "StarkWire.Digest32Words.mk" 8
  let nil ← lookupCtor "StarkWire.ByteList.nil" 0
  let cons ← lookupCtor "StarkWire.ByteList.cons" 2
  let b8Nil ← lookupCtor "StarkWire.Bytes8.nil" 0
  let b8Cons8 ← lookupCtor "StarkWire.Bytes8.cons8" 9
  let b8Cons1 ← lookupCtor "StarkWire.Bytes8.cons1" 2
  let target ← p.fun? root
  guard (target.params.length == 10)
  let .const rootCid _ := target.key | none
  let fkBoxType ← ctorType fkNil
  let fkBoxType2 ← ctorType fkBox
  let digestType ← ctorType digest
  let listType ← ctorType nil
  let tailType ← ctorType cons
  let b8Type ← ctorType b8Nil
  let b8Type8 ← ctorType b8Cons8
  let b8Type1 ← ctorType b8Cons1
  guard (fkBoxType == fkBoxType2 && listType == tailType && b8Type == b8Type8 && b8Type == b8Type1)
  let natType ← src.known.nat
  let decl ← src.decl? rootCid
  guard (StructuredEntry.matchesSignature natType
    [fkBoxType, digestType, digestType, listType, listType, listType, b8Type, listType, listType, b8Type]
    decl.type)
  let u32 := StructuredEntry.u32FieldSeed
  let ff : Fir.Arg := .lit (.nat 255)
  let body : Fir.Code :=
    .bind 1 (.ctor nil []) <|
    .bind 2 (.ctor cons [ff, .var 1]) <|
    .bind 3 (.ctor digest (List.replicate 8 u32)) <|
    .bind 4 (.ctor natNil []) <|
    .bind 5 (.ctor nodeNil []) <|
    .bind 6 (.ctor u64Nil []) <|
    .bind 7 (.ctor lkRow [u32, u32, u32]) <|
    .bind 8 (.ctor lkNil []) <|
    .bind 9 (.ctor lkCons [.var 7, .var 8]) <|
    .bind 10 (.ctor circRow (List.replicate 13 u32)) <|
    .bind 11 (.ctor circNil []) <|
    .bind 12 (.ctor circCons [.var 10, .var 11]) <|
    .bind 13 (.ctor fkData [.var 4, .var 5, .var 4, .var 9, .var 12, .var 6, .var 6, .var 4, .var 4]) <|
    .bind 14 (.ctor fkNil []) <|
    .bind 15 (.ctor fkBox [.var 13, .var 14]) <|
    .bind 16 (.ctor b8Nil []) <|
    .bind 17 (.ctor b8Cons1 [ff, .var 16]) <|
    .bind 18 (.ctor b8Cons8 [ff, ff, ff, ff, ff, ff, ff, ff, .var 17]) <|
    .tcall root [.var 15, .var 3, .var 3, .var 2, .var 2, .var 2, .var 18, .var 2, .var 2, .var 18]
  pure { key := .const 0 [], params := [(0, .tobj)], vars := 19, body }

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
  let seed ←
    if entry.hasStream8 then
      match seedForFixed8Names names src p root with
      | some s => pure s
      | none =>
        throw "fixed8 aggregation step requires FixedKeyBox, two digests, 5 ByteLists, and 2 Bytes8 proof streams"
    else if entry.hasFixedKeyBox then
      match seedForFixedNames names src p root entry.slots.length with
      | some s => pure s
      | none =>
        throw s!"fixed aggregation step requires FixedKeyBox, two digests, and {entry.slots.length} byte streams"
    else
      match RecursiveEntry.seedForNames names src p root entry.slots.length with
      | some s => pure s
      | none =>
        throw s!"aggregation step requires two digests followed by {entry.slots.length} byte streams"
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
