import Ix.Cert.Aggr.V7PairDispatchSource
import Ix.Cert.Aggr.V7Pair
import Ix.Cert.Aggr.V7ChildChain

/-! Recover a binary join at the public v7 entry. Inverting the actual dispatcher
links the one-byte channel-6 shape to the left and right kinds, the called
controller and its ordered subtrace. The heap and index checks bind the public
program identity to the arguments of that invocation. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind)
open IxVM.Refinement (packDigest digestValue)

def pairShape (structural : Bool) (left right : ChildKind) : Nat :=
  if structural then _root_.Aggr.structuralShapeCode left right else
    _root_.Aggr.shapeCode (left, some right)

theorem pairShape_range (mode : Bool) (l r : ChildKind) :
    2 ≤ pairShape mode l r ∧ pairShape mode l r ≤ 9 := by
  cases mode <;> cases l <;> cases r <;> decide

/-- The entry proof below checks this list against every dispatcher arm.
A non-pair arm cannot pass by containing a pair call deeper in its trace. -/
private def controller (name : String) : Bool :=
  ["AggregationV7::aggr_wrap", "AggregationV7::aggr_pair", "AggregationV7::aggr_pair_structural",
   "AggregationV7::aggr_range_leaf", "AggregationV7::aggr_range_join", "AggregationV7::aggr_range_root",
   "AggregationV7::aggr_discharge_binding", "AggregationV7::aggr_cross_binding",
   "AggregationV7::aggr_catalog_join", "AggregationV7::aggr_dynamic_link",
   "AggregationV7::aggr_discharge_eval", "AggregationV7::aggr_quad_v7",
   "AggregationV7::aggr_quad_structural_v7"].contains name

private def pairKeys (k : WrapKeys) (h : Heap F) : List Val → Bool
  | [_, _, vm, self, vi, ai, _, _] =>
    vi == natV k.vmIdx.val && ai == natV k.aggrIdx.val &&
    pointsToKey h vm k.vmKey && pointsToKey h self k.selfKey
  | _ => false

/-- This observation check selects binary joins. The actual entry proof
supplies the controller kind and both of its digest arguments. -/
def pairIdentity (k : WrapKeys) (calls : Calls) : Bool :=
  calls.any (fun c => controller c.name) &&
  calls.all fun c =>
    if controller c.name then pairNames.contains c.name && pairKeys k c.heap c.args else true

private theorem atController {k : WrapKeys} {s : Checked} {calls cs : Calls}
    {h h' : Heap F} {r : Val} {name : String} {args : List Val}
    (ok : pairIdentity k calls = true) (_run : ObsFn (W s) name args h r h' cs)
    (known : controller name = true) (sub : (⟨name, args, h⟩ :: cs).Sublist calls) :
    pairNames.contains name = true ∧ pairKeys k h args = true ∧ cs.Sublist calls := by
  simp only [pairIdentity, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 _ (sub.subset List.mem_cons_self)
  simp only [known, ↓reduceIte, Bool.and_eq_true] at test
  exact ⟨test.1, test.2, (List.Sublist.cons _ (List.Sublist.refl _)).trans sub⟩

/-- Actual channel 6 read and decoded one-byte shape at the heap passed
to the selected controller. -/
def ShapeRead (s : Checked) (code : Nat) (h : Heap F) : Prop :=
  ∃ idx input rest start mid cs ds,
    ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, .field 1] start input mid cs ∧
    ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [natV code, rest]) h ds ∧
    loadValue h rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" [])

def PairDispatchRun (s : Checked) (k : WrapKeys) (statement : ByteArray) (h' : Heap F)
    (calls : Calls) (mode : Bool) (l r : ChildKind) : Prop :=
  ∃ vm self h cs,
    ShapeRead s (pairShape mode l r) h ∧
    loadValue h vm = .ok (keyCell k.vmKey) ∧ loadValue h self = .ok (keyCell k.selfKey) ∧
    cs.Sublist calls ∧
    ObsFn (W s) (pairName mode)
      [natV l.code, natV r.code, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs

private theorem dispatchRun (mode : Bool) (l r : ChildKind)
    {s : Checked} {k : WrapKeys} {statement : ByteArray} {h' : Heap F} {calls : Calls}
    {len idx input rest shape vm self vi ai : Val} {start mid finish h : Heap F} {a b c cs : Calls}
    (length : len = .field 1)
    (read : ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, len] start input mid a)
    (shapeRead : ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [shape, rest]) finish b)
    (last : loadValue finish rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" []))
    (cast : ObsFn (W s) "UInt8::to_field" [shape] finish (natV (pairShape mode l r)) h c)
    (inv : ObsFn (W s) (pairName mode) [natV l.code, natV r.code, vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs)
    (keys : pairKeys k h [natV l.code, natV r.code, vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] = true)
    (sub : cs.Sublist calls) : PairDispatchRun s k statement h' calls mode l r := by
  obtain ⟨eq, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  simp only [pairKeys, Bool.and_eq_true, beq_iff_eq] at keys
  obtain ⟨⟨⟨rfl, rfl⟩, hv⟩, ha⟩ := keys
  subst len
  rw [← eq] at shapeRead
  exact ⟨vm, self, _, cs, ⟨_, _, _, _, _, _, _, read, shapeRead, last⟩,
    pointsToKey_ok hv, pointsToKey_ok ha, sub, inv⟩

/-- Recover exactly one of the eight host shape codes. No node kind or
shape is supplied as an assumption. All other entry arms are excluded by
the controller check on the entry trace. -/
theorem pairDispatch {s : Checked} {k : WrapKeys} {statement : ByteArray}
    {h : Heap F} {calls : Calls}
    (checked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : pairIdentity k calls = true) :
    ∃ mode l r, PairDispatchRun s k statement h calls mode l r := by
  cases PairDispatchObs.«MultiStark::ix_aggr_v7».obs checked entry
  all_goals
    rename_i len read get last cast inv trace
    have selected := atController identity inv (by rfl) (by
      rw [trace]
      repeat first
        | exact List.Sublist.refl _
        | apply List.Sublist.cons
        | apply List.Sublist.trans _ (List.sublist_append_right _ _))
  case n2 => exact ⟨_, _, _, dispatchRun false .ixvm .ixvm len read get last cast inv selected.2.1 selected.2.2⟩
  case n3 => exact ⟨_, _, _, dispatchRun false .ixvm .aggr len read get last cast inv selected.2.1 selected.2.2⟩
  case n4 => exact ⟨_, _, _, dispatchRun false .aggr .ixvm len read get last cast inv selected.2.1 selected.2.2⟩
  case n5 => exact ⟨_, _, _, dispatchRun false .aggr .aggr len read get last cast inv selected.2.1 selected.2.2⟩
  case n6 => exact ⟨_, _, _, dispatchRun true .ixvm .ixvm len read get last cast inv selected.2.1 selected.2.2⟩
  case n7 => exact ⟨_, _, _, dispatchRun true .ixvm .aggr len read get last cast inv selected.2.1 selected.2.2⟩
  case n8 => exact ⟨_, _, _, dispatchRun true .aggr .ixvm len read get last cast inv selected.2.1 selected.2.2⟩
  case n9 => exact ⟨_, _, _, dispatchRun true .aggr .aggr len read get last cast inv selected.2.1 selected.2.2⟩
  all_goals exact Bool.noConfusion (show false = true from selected.1)

end Ix.Cert.Aggr.V7Child
