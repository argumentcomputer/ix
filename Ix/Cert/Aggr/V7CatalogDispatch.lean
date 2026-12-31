import Ix.Cert.Aggr.V7PairDispatch
import Batteries.Tactic.OpenPrivate

/-! # Public dispatch of v7 cross-binding and catalog joins

Both controllers take two aggregate children. The public entry selects
the operation through one shape byte. Recover the selected call with its
initial heap, ordered subtrace, key addresses and public digest arguments.
The controller body supplies the meaning of the two child reads.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest digestValue)
open private controller from Ix.Cert.Aggr.V7PairDispatch

def catalogName (catalog : Bool) : String :=
  if catalog then "AggregationV7::aggr_catalog_join" else "AggregationV7::aggr_cross_binding"

def catalogShape (catalog : Bool) : Nat :=
  if catalog then _root_.Aggr.catalogShapeCode else _root_.Aggr.crossBindingShapeCode

private def catalogKeys (k : WrapKeys) (h : Heap F) : List Val → Bool
  | [vm, self, vi, ai, allowed, _] =>
    vi == natV k.vmIdx.val && ai == natV k.aggrIdx.val &&
    allowed == digestValue (packDigest (Address.b2m16 k.allowed)) &&
    pointsToKey h vm k.vmKey && pointsToKey h self k.selfKey
  | _ => false

private def catalogController (name : String) : Bool :=
  name == catalogName false || name == catalogName true

/-- Require a single recognized controller. This also rejects a matching
call nested in the other join, even when both have the same arguments. -/
def catalogIdentity (k : WrapKeys) (calls : Calls) : Bool :=
  match calls.filter (fun c => controller c.name) with
  | [c] => catalogController c.name && catalogKeys k c.heap c.args
  | _ => false

private theorem selectedController {k : WrapKeys} {s : Checked} {calls cs : Calls}
    {h h' : Heap F} {r : Val} {name : String} {args : List Val}
    (ok : catalogIdentity k calls = true) (_run : ObsFn (W s) name args h r h' cs)
    (known : controller name = true) (sub : (⟨name, args, h⟩ :: cs).Sublist calls) :
    catalogController name = true ∧ catalogKeys k h args = true ∧ cs.Sublist calls := by
  have mem : (⟨name, args, h⟩ : Call F) ∈ calls.filter (fun c => controller c.name) :=
    List.mem_filter.mpr ⟨sub.subset List.mem_cons_self, known⟩
  unfold catalogIdentity at ok
  split at ok
  · rename_i c selected
    rw [selected, List.mem_singleton] at mem
    subst c
    obtain ⟨tag, keys⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨tag, keys, (List.Sublist.cons _ (List.Sublist.refl _)).trans sub⟩
  · contradiction

/-- The shape read ends at the heap passed to this call. The call
returns the entry's final heap and its subtrace keeps the call order. -/
def CatalogDispatchRun (s : Checked) (k : WrapKeys) (statement : ByteArray)
    (h' : Heap F) (calls : Calls) (catalog : Bool) : Prop :=
  ∃ vm self h cs,
    ShapeRead s (catalogShape catalog) h ∧
    loadValue h vm = .ok (keyCell k.vmKey) ∧ loadValue h self = .ok (keyCell k.selfKey) ∧
    cs.Sublist calls ∧
    ObsFn (W s) (catalogName catalog)
      [vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs

private theorem selectedJoin (catalog : Bool)
    {s : Checked} {k : WrapKeys} {statement : ByteArray} {h' : Heap F} {calls : Calls}
    {len idx input rest shape vm self vi ai : Val} {start mid finish h : Heap F} {a b c cs : Calls}
    (length : len = .field 1)
    (read : ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, len] start input mid a)
    (shapeRead : ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [shape, rest]) finish b)
    (last : loadValue finish rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" []))
    (cast : ObsFn (W s) "UInt8::to_field" [shape] finish (natV (catalogShape catalog)) h c)
    (inv : ObsFn (W s) (catalogName catalog) [vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs)
    (keys : catalogKeys k h [vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] = true)
    (sub : cs.Sublist calls) : CatalogDispatchRun s k statement h' calls catalog := by
  obtain ⟨eq, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  simp only [catalogKeys, Bool.and_eq_true, beq_iff_eq] at keys
  obtain ⟨⟨⟨⟨rfl, rfl⟩, _⟩, hv⟩, ha⟩ := keys
  subst len
  rw [← eq] at shapeRead
  exact ⟨vm, self, _, cs, ⟨_, _, _, _, _, _, _, read, shapeRead, last⟩,
    pointsToKey_ok hv, pointsToKey_ok ha, sub, inv⟩

/-- Invert the installed dispatcher once for both joins. The chosen
shape and the invoked function agree without an assumed mode. -/
theorem catalogDispatch {s : Checked} {k : WrapKeys} {statement : ByteArray}
    {h : Heap F} {calls : Calls}
    (checked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : catalogIdentity k calls = true) :
    ∃ catalog, CatalogDispatchRun s k statement h calls catalog := by
  cases PairDispatchObs.«MultiStark::ix_aggr_v7».obs checked entry
  all_goals
    rename_i len read get last cast inv trace
    have selected := selectedController identity inv (by rfl) (by
      rw [trace]
      repeat first
        | exact List.Sublist.refl _
        | apply List.Sublist.cons
        | apply List.Sublist.trans _ (List.sublist_append_right _ _))
  case n15 => exact ⟨false, selectedJoin false len read get last cast inv selected.2.1 selected.2.2⟩
  case n16 => exact ⟨true, selectedJoin true len read get last cast inv selected.2.1 selected.2.2⟩
  all_goals exact Bool.noConfusion (show false = true from selected.1)

/-- info: 'Ix.Cert.Aggr.V7Child.catalogDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catalogDispatch

/- Selectors on synthetic invocation records. The observation premise
of the theorem above is still required for the actual entry run. -/
namespace CatalogDispatchTests

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i
private def sample (mode : Bool) : Call F :=
  ⟨catalogName mode, [ptr 0, ptr 1, natV 7, natV 11,
    digestValue (packDigest (Address.b2m16 keys.allowed)),
    digestValue (packDigest (Address.b2m16 "output".toUTF8))],
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩

private def cross := sample false
private def join := sample true
private def other : Call F := { cross with name := "AggregationV7::aggr_quad_v7" }
private def ordinary : Call F := { join with name := "AggregationV7::aggr_read_byte" }

#guard catalogShape false == 15 && catalogIdentity keys [ordinary, cross]
#guard catalogShape true == 16 && catalogIdentity keys [join, ordinary]
#guard !catalogIdentity keys []
#guard !catalogIdentity keys [ordinary]
#guard !catalogIdentity keys [cross, join]
#guard !catalogIdentity keys [join, cross]
#guard !catalogIdentity keys [other, join]
#guard !catalogIdentity keys [cross, other]
#guard !catalogIdentity keys [other]
#guard !catalogIdentity keys [{ cross with heap := cross.heap.reverse }]
#guard !catalogIdentity keys [{ join with heap := join.heap.take 1 }]
#guard !catalogIdentity keys [{ join with args := join.args.set 0 (ptr 1) }]
#guard !catalogIdentity keys [{ cross with args := cross.args.set 2 (natV 11) }]
#guard !catalogIdentity keys [{ join with args := join.args.set 3 (natV 7) }]
#guard !catalogIdentity keys [{ join with args := join.args.set 4 (natV 0) }]
#guard !catalogIdentity keys [{ cross with args := cross.args.take 5 }]

end CatalogDispatchTests

end Ix.Cert.Aggr.V7Child
