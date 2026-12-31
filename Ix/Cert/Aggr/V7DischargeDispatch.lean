import Ix.Cert.Aggr.V7PairDispatch
import Batteries.Tactic.OpenPrivate

/-! # Binding discharge at the public v7 entry

Shape 13 takes an IxVM child in slot zero. Shape 14 takes an aggregate
child there. Both select the same discharge controller. Recover its
arguments and ordered subtrace from the checked dispatcher, leaving
the slot reads and the binding transition to the controller proof.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind dischargeShapeCode)
open IxVM.Refinement (packDigest digestValue)
open private controller from Ix.Cert.Aggr.V7PairDispatch

private def dischargeKeys (k : WrapKeys) (h : Heap F) : List Val → Bool
  | [kind, vm, self, vi, ai, allowed, _] =>
    (kind == natV 0 || kind == natV 1) &&
    vi == natV k.vmIdx.val && ai == natV k.aggrIdx.val &&
    allowed == digestValue (packDigest (Address.b2m16 k.allowed)) &&
    pointsToKey h vm k.vmKey && pointsToKey h self k.selfKey
  | _ => false

/-- Select a single controller in the full entry observation. A discharge
inside a different controller cannot satisfy this check. The public entry
supplies the output digest and the mapping from shape to child kind. -/
def dischargeIdentity (k : WrapKeys) (calls : Calls) : Bool :=
  match calls.filter (fun c => controller c.name) with
  | [c] => c.name == "AggregationV7::aggr_discharge_binding" && dischargeKeys k c.heap c.args
  | _ => false

private theorem atDischarge {k : WrapKeys} {s : Checked} {calls cs : Calls}
    {h h' : Heap F} {r : Val} {name : String} {args : List Val}
    (ok : dischargeIdentity k calls = true) (_run : ObsFn (W s) name args h r h' cs)
    (known : controller name = true) (sub : (⟨name, args, h⟩ :: cs).Sublist calls) :
    (name == "AggregationV7::aggr_discharge_binding") = true ∧
    dischargeKeys k h args = true ∧ cs.Sublist calls := by
  have mem : (⟨name, args, h⟩ : Call F) ∈ calls.filter (fun c => controller c.name) :=
    List.mem_filter.mpr ⟨sub.subset List.mem_cons_self, known⟩
  unfold dischargeIdentity at ok
  split at ok
  · rename_i c selected
    rw [selected, List.mem_singleton] at mem
    subst c
    obtain ⟨tag, keys⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨tag, keys, (List.Sublist.cons _ (List.Sublist.refl _)).trans sub⟩
  · contradiction

/-- The last shape read and the controller call start from the same
decoded arguments. The callee returns the entry's actual final heap. -/
def DischargeDispatchRun (s : Checked) (k : WrapKeys) (statement : ByteArray)
    (h' : Heap F) (calls : Calls) (kind : ChildKind) : Prop :=
  ∃ vm self h cs,
    ShapeRead s (dischargeShapeCode kind) h ∧
    loadValue h vm = .ok (keyCell k.vmKey) ∧ loadValue h self = .ok (keyCell k.selfKey) ∧
    cs.Sublist calls ∧
    ObsFn (W s) "AggregationV7::aggr_discharge_binding"
      [natV kind.code, vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs

private theorem selectedDischarge (kind : ChildKind)
    {s : Checked} {k : WrapKeys} {statement : ByteArray} {h' : Heap F} {calls : Calls}
    {len idx input rest shape vm self vi ai : Val} {start mid finish h : Heap F} {a b c cs : Calls}
    (length : len = .field 1)
    (read : ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, len] start input mid a)
    (shapeRead : ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [shape, rest]) finish b)
    (last : loadValue finish rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" []))
    (cast : ObsFn (W s) "UInt8::to_field" [shape] finish (natV (dischargeShapeCode kind)) h c)
    (inv : ObsFn (W s) "AggregationV7::aggr_discharge_binding" [natV kind.code, vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs)
    (keys : dischargeKeys k h [natV kind.code, vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] = true)
    (sub : cs.Sublist calls) : DischargeDispatchRun s k statement h' calls kind := by
  obtain ⟨eq, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  simp only [dischargeKeys, Bool.and_eq_true, beq_iff_eq] at keys
  obtain ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, _⟩, hv⟩, ha⟩ := keys
  subst len
  rw [← eq] at shapeRead
  exact ⟨vm, self, _, cs, ⟨_, _, _, _, _, _, _, read, shapeRead, last⟩,
    pointsToKey_ok hv, pointsToKey_ok ha, sub, inv⟩

/-- Recover the channel-6 byte `13 + kind.code` from the installed entry
and the matching invocation of its binding-discharge controller. -/
theorem dischargeDispatch {s : Checked} {k : WrapKeys} {statement : ByteArray}
    {h : Heap F} {calls : Calls}
    (checked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : dischargeIdentity k calls = true) :
    ∃ kind, DischargeDispatchRun s k statement h calls kind := by
  cases PairDispatchObs.«MultiStark::ix_aggr_v7».obs checked entry
  all_goals
    rename_i len read get last cast inv trace
    have selected := atDischarge identity inv (by rfl) (by
      rw [trace]
      repeat first
        | exact List.Sublist.refl _
        | apply List.Sublist.cons
        | apply List.Sublist.trans _ (List.sublist_append_right _ _))
  case n13 => exact ⟨.ixvm, selectedDischarge .ixvm len read get last cast inv selected.2.1 selected.2.2⟩
  case n14 => exact ⟨.aggr, selectedDischarge .aggr len read get last cast inv selected.2.1 selected.2.2⟩
  all_goals exact Bool.noConfusion (show false = true from selected.1)

/-- info: 'Ix.Cert.Aggr.V7Child.dischargeDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dischargeDispatch

/- Controls for the selector only. These calls use the same address
layout as the heap produced by the public entry. -/
namespace DischargeDispatchTests

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n
private def sample (kind : ChildKind) : Call F :=
  ⟨"AggregationV7::aggr_discharge_binding",
    [natV kind.code, ptr 0, ptr 1, natV 7, natV 11,
      digestValue (packDigest (Address.b2m16 keys.allowed)),
      digestValue (packDigest (Address.b2m16 "output".toUTF8))],
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩

private def leaf := sample .ixvm
private def recursive := sample .aggr
private def other : Call F := { recursive with name := "AggregationV7::aggr_discharge_eval" }
private def ordinary : Call F := { leaf with name := "AggregationV7::aggr_read_byte" }

#guard dischargeShapeCode .ixvm == 13 && dischargeIdentity keys [ordinary, leaf]
#guard dischargeShapeCode .aggr == 14 && dischargeIdentity keys [recursive, ordinary]
#guard !dischargeIdentity keys []
#guard !dischargeIdentity keys [ordinary]
#guard !dischargeIdentity keys [other, recursive]
#guard !dischargeIdentity keys [leaf, other]
#guard !dischargeIdentity keys [leaf, recursive]
#guard !dischargeIdentity keys [{ leaf with heap := leaf.heap.reverse }]
#guard !dischargeIdentity keys [{ leaf with args := leaf.args.set 0 (natV 2) }]
#guard !dischargeIdentity keys [{ leaf with args := leaf.args.set 3 (natV 11) }]
#guard !dischargeIdentity keys [{ recursive with args := recursive.args.set 4 (natV 7) }]
#guard !dischargeIdentity keys [{ recursive with args := recursive.args.set 5 (natV 0) }]
#guard !dischargeIdentity keys [{ recursive with args := recursive.args.drop 1 }]

end DischargeDispatchTests

end Ix.Cert.Aggr.V7Child
