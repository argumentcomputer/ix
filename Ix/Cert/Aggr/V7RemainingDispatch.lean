import Ix.Cert.Aggr.V7PairDispatch
import Batteries.Tactic.OpenPrivate

/-! # Public v7 range, dynamic link and evaluation dispatch

The range leaf receives three arguments. The other four controllers
receive both entry indices and the allowed digest as well. Their subtraces
have different uses. A range leaf reads a preamble and a proof slice, a
join reads two ranges and a range root reads one range and a preamble.
Dynamic linking reads an external proof with an optional bridge. Evaluation
discharge selects both child kinds from further advice. The results here
recover the invoked controller, arguments, heaps and ordered subtrace.
Interpreting each controller's reads requires a separate body proof.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest digestValue)
open private controller from Ix.Cert.Aggr.V7PairDispatch

inductive RemainingShape where
  | rangeLeaf
  | rangeJoin
  | rangeRoot
  | dynamicLink
  | dischargeEval
  deriving BEq, DecidableEq

namespace RemainingShape

def code : RemainingShape → Nat
  | .rangeLeaf => _root_.Aggr.rangeLeafShape
  | .rangeJoin => _root_.Aggr.rangeJoinShape
  | .rangeRoot => _root_.Aggr.rangeRootShape
  | .dynamicLink => _root_.Aggr.dynamicLinkShapeCode
  | .dischargeEval => _root_.Aggr.dischargeEvalShapeCode

def name : RemainingShape → String
  | .rangeLeaf => "AggregationV7::aggr_range_leaf"
  | .rangeJoin => "AggregationV7::aggr_range_join"
  | .rangeRoot => "AggregationV7::aggr_range_root"
  | .dynamicLink => "AggregationV7::aggr_dynamic_link"
  | .dischargeEval => "AggregationV7::aggr_discharge_eval"

/-- Arguments in the order used by `MultiStark::ix_aggr_v7`. Shape 10
does not pass either entry index or the allowed digest to its callee. -/
def args (shape : RemainingShape) (k : WrapKeys) (statement : ByteArray)
    (vm self : Val) : List Val :=
  let out := digestValue (packDigest (Address.b2m16 statement))
  match shape with
  | .rangeLeaf => [vm, self, out]
  | .rangeJoin | .rangeRoot | .dynamicLink | .dischargeEval =>
    [vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
      digestValue (packDigest (Address.b2m16 k.allowed)), out]

private def ofName (n : String) : Option RemainingShape :=
  [rangeLeaf, rangeJoin, rangeRoot, dynamicLink, dischargeEval].find? fun tag => tag.name == n

private theorem ofName_name (shape : RemainingShape) : ofName shape.name = some shape := by
  cases shape <;> rfl

end RemainingShape

private def selectRemaining (k : WrapKeys) (statement : ByteArray)
    (name : String) (h : Heap F) (args : List Val) : Option RemainingShape :=
  match RemainingShape.ofName name, args with
  | some tag, vm :: self :: tail =>
    if (vm :: self :: tail) == tag.args k statement vm self &&
        pointsToKey h vm k.vmKey && pointsToKey h self k.selfKey then some tag else none
  | _, _ => none

/-- Inspect the whole entry trace. Reject nested, competing and repeated
controllers, wrong arities, different public inputs and wrong key cells. -/
def remainingSelection (k : WrapKeys) (statement : ByteArray) (calls : Calls) : Option RemainingShape :=
  match calls.filter (fun c => controller c.name) with
  | [c] => selectRemaining k statement c.name c.heap c.args
  | _ => none

def remainingIdentity (k : WrapKeys) (statement : ByteArray) (calls : Calls) : Bool :=
  (remainingSelection k statement calls).isSome

private theorem atSelected {k : WrapKeys} {s : Checked} {statement : ByteArray}
    {calls cs : Calls} {h h' : Heap F} {r : Val} {name : String} {args : List Val}
    {tag : RemainingShape} (ok : remainingSelection k statement calls = some tag)
    (_run : ObsFn (W s) name args h r h' cs) (known : controller name = true)
    (sub : (⟨name, args, h⟩ :: cs).Sublist calls) :
    selectRemaining k statement name h args = some tag ∧ cs.Sublist calls := by
  have mem : (⟨name, args, h⟩ : Call F) ∈ calls.filter (fun c => controller c.name) :=
    List.mem_filter.mpr ⟨sub.subset List.mem_cons_self, known⟩
  unfold remainingSelection at ok
  split at ok
  · rename_i c selected
    rw [selected, List.mem_singleton] at mem
    subst c
    exact ⟨ok, (List.Sublist.cons _ (List.Sublist.refl _)).trans sub⟩
  · contradiction

/-- The actual public shape read ends at the heap in which both key
pointers are resolved. Its controller returns the final entry heap. -/
def RemainingDispatchRun (s : Checked) (k : WrapKeys) (statement : ByteArray)
    (h' : Heap F) (calls : Calls) (shape : RemainingShape) : Prop :=
  ∃ vm self h cs,
    ShapeRead s shape.code h ∧
    loadValue h vm = .ok (keyCell k.vmKey) ∧ loadValue h self = .ok (keyCell k.selfKey) ∧
    cs.Sublist calls ∧
    ObsFn (W s) shape.name (shape.args k statement vm self) h (.tuple []) h' cs

private theorem arm (actual : RemainingShape)
    {s : Checked} {k : WrapKeys} {statement : ByteArray} {h' : Heap F} {calls : Calls}
    {tag : RemainingShape} {len idx input rest shape vm self : Val} {tail : List Val}
    {start mid finish h : Heap F} {a b c cs : Calls}
    (length : len = .field 1)
    (read : ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, len] start input mid a)
    (shapeRead : ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [shape, rest]) finish b)
    (last : loadValue finish rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" []))
    (cast : ObsFn (W s) "UInt8::to_field" [shape] finish (natV actual.code) h c)
    (inv : ObsFn (W s) actual.name (vm :: self :: tail) h (.tuple []) h' cs)
    (selected : selectRemaining k statement actual.name h (vm :: self :: tail) = some tag)
    (sub : cs.Sublist calls) : RemainingDispatchRun s k statement h' calls tag := by
  obtain ⟨eq, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  subst len
  rw [← eq] at shapeRead
  simp only [selectRemaining, RemainingShape.ofName_name] at selected
  split at selected
  · rename_i valid
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨⟨args, hv⟩, ha⟩ := valid
    obtain rfl := Option.some.inj selected
    rw [args] at inv
    exact ⟨vm, self, _, cs, ⟨_, _, _, _, _, _, _, read, shapeRead, last⟩,
      pointsToKey_ok hv, pointsToKey_ok ha, sub, inv⟩
  · contradiction

/-- Each successful selection identifies the arm invoked by the checked
entry, including the precise one-byte channel-6 shape and argument list. -/
theorem remainingDispatch_of_selected {s : Checked} {k : WrapKeys} {statement : ByteArray}
    {h : Heap F} {calls : Calls} {tag : RemainingShape}
    (checked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (selected : remainingSelection k statement calls = some tag) :
    RemainingDispatchRun s k statement h calls tag := by
  cases PairDispatchObs.«MultiStark::ix_aggr_v7».obs checked entry
  all_goals
    rename_i len read get last cast inv trace
    have choice := atSelected selected inv (by rfl) (by
      rw [trace]
      repeat first
        | exact List.Sublist.refl _
        | apply List.Sublist.cons
        | apply List.Sublist.trans _ (List.sublist_append_right _ _))
  case n10 => exact arm .rangeLeaf len read get last cast inv choice.1 choice.2
  case n11 => exact arm .rangeJoin len read get last cast inv choice.1 choice.2
  case n12 => exact arm .rangeRoot len read get last cast inv choice.1 choice.2
  case n17 => exact arm .dynamicLink len read get last cast inv choice.1 choice.2
  case n18 => exact arm .dischargeEval len read get last cast inv choice.1 choice.2
  all_goals
    have impossible : none = some tag := choice.1
    cases impossible

/-- A caller can recover the selected controller without choosing a tag. -/
theorem remainingDispatch {s : Checked} {k : WrapKeys} {statement : ByteArray}
    {h : Heap F} {calls : Calls}
    (checked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : remainingIdentity k statement calls = true) :
    ∃ tag, RemainingDispatchRun s k statement h calls tag := by
  obtain ⟨tag, selected⟩ := Option.isSome_iff_exists.mp identity
  exact ⟨tag, remainingDispatch_of_selected checked entry selected⟩

/-- info: 'Ix.Cert.Aggr.V7Child.remainingDispatch_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainingDispatch_of_selected

/-- info: 'Ix.Cert.Aggr.V7Child.remainingDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainingDispatch

namespace RemainingDispatchTests

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n
private def out := "output".toUTF8
private def three := [ptr 0, ptr 1, digestValue (packDigest (Address.b2m16 out))]
private def six := [ptr 0, ptr 1, natV 7, natV 11, digestValue (packDigest (Address.b2m16 keys.allowed)),
  digestValue (packDigest (Address.b2m16 out))]
private def sample (n : String) (args : List Val) : Call F :=
  ⟨n, args, [keyCell keys.vmKey, keyCell keys.selfKey]⟩
private def leaf := sample "AggregationV7::aggr_range_leaf" three
private def join := sample "AggregationV7::aggr_range_join" six
private def root := sample "AggregationV7::aggr_range_root" six
private def link := sample "AggregationV7::aggr_dynamic_link" six
private def discharge := sample "AggregationV7::aggr_discharge_eval" six
private def other := sample "AggregationV7::aggr_catalog_join" six
private def ordinary := sample "AggregationV7::aggr_read_byte" []
private def observed (events : Calls) := remainingSelection keys out events
private def code (c : Call F) := (observed [ordinary, c]).map RemainingShape.code

#guard code leaf == some 10
#guard code join == some 11
#guard code root == some 12
#guard code link == some 17
#guard code discharge == some 18
#guard (observed []).isNone
#guard (observed [ordinary]).isNone
#guard (observed [other]).isNone
#guard (observed [other, join]).isNone
#guard (observed [link, other]).isNone
#guard (observed [discharge, link]).isNone
#guard (observed [leaf, leaf]).isNone
#guard (observed [{ leaf with args := six }]).isNone
#guard (observed [{ join with args := three }]).isNone
#guard (observed [{ root with args := six.set 2 (natV 8) }]).isNone
#guard (observed [{ discharge with args := six.set 3 (natV 7) }]).isNone
#guard (observed [{ link with args := six.set 4 (natV 1) }]).isNone
#guard (observed [{ leaf with heap := leaf.heap.reverse }]).isNone
#guard (observed [{ join with heap := join.heap.take 1 }]).isNone
#guard !remainingIdentity keys "different".toUTF8 [leaf]
#guard !remainingIdentity keys "different".toUTF8 [link]

end RemainingDispatchTests
end Ix.Cert.Aggr.V7Child
