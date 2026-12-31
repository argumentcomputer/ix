import Ix.Cert.Aggr.V7PairDispatch
import Ix.Cert.Aggr.V7QuadEntry
import Batteries.Tactic.OpenPrivate

/-! Recover the actual quad controller, its key-address cells and the
ordered subtrace from the observed v7 public entry. Both the flat and
structural branches are checked against the same dispatcher as pairs. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest digestValue)
open private controller from Ix.Cert.Aggr.V7PairDispatch

def quadShape (structural : Bool) : Nat := if structural then 20 else 19

private def quadKeys (k : WrapKeys) (h : Heap F) : List Val → Bool
  | [vm, self, vi, ai, _, _] =>
    vi == natV k.vmIdx.val && ai == natV k.aggrIdx.val &&
    pointsToKey h vm k.vmKey && pointsToKey h self k.selfKey
  | _ => false

/-- This observation check selects quad joins. The actual entry proof
supplies the controller kind and both of its digest arguments. -/
def quadIdentity (k : WrapKeys) (calls : Calls) : Bool :=
  calls.any (fun c => controller c.name) &&
  calls.all fun c =>
    if controller c.name then quadNames.contains c.name && quadKeys k c.heap c.args else true

private theorem atQuadController {k : WrapKeys} {s : Checked} {calls cs : Calls}
    {h h' : Heap F} {r : Val} {name : String} {args : List Val}
    (ok : quadIdentity k calls = true) (_run : ObsFn (W s) name args h r h' cs)
    (known : controller name = true) (sub : (⟨name, args, h⟩ :: cs).Sublist calls) :
    quadNames.contains name = true ∧ quadKeys k h args = true ∧ cs.Sublist calls := by
  simp only [quadIdentity, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 _ (sub.subset List.mem_cons_self)
  simp only [known, ↓reduceIte, Bool.and_eq_true] at test
  exact ⟨test.1, test.2, (List.Sublist.cons _ (List.Sublist.refl _)).trans sub⟩

def QuadDispatchRun (s : Checked) (k : WrapKeys) (statement : ByteArray) (h' : Heap F)
    (calls : Calls) (mode : Bool) : Prop :=
  ∃ vm self h cs,
    ShapeRead s (quadShape mode) h ∧
    loadValue h vm = .ok (keyCell k.vmKey) ∧ loadValue h self = .ok (keyCell k.selfKey) ∧
    cs.Sublist calls ∧
    ObsFn (W s) (quadName mode)
      [vm, self, natV k.vmIdx.val, natV k.aggrIdx.val,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs

private theorem quadRun (mode : Bool)
    {s : Checked} {k : WrapKeys} {statement : ByteArray} {h' : Heap F} {calls : Calls}
    {len idx input rest shape vm self vi ai : Val} {start mid finish h : Heap F} {a b c cs : Calls}
    (length : len = .field 1)
    (read : ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, len] start input mid a)
    (shapeRead : ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [shape, rest]) finish b)
    (last : loadValue finish rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" []))
    (cast : ObsFn (W s) "UInt8::to_field" [shape] finish (natV (quadShape mode)) h c)
    (inv : ObsFn (W s) (quadName mode) [vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] h (.tuple []) h' cs)
    (keys : quadKeys k h [vm, self, vi, ai,
        digestValue (packDigest (Address.b2m16 k.allowed)),
        digestValue (packDigest (Address.b2m16 statement))] = true)
    (sub : cs.Sublist calls) : QuadDispatchRun s k statement h' calls mode := by
  obtain ⟨eq, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  simp only [quadKeys, Bool.and_eq_true, beq_iff_eq] at keys
  obtain ⟨⟨⟨rfl, rfl⟩, hv⟩, ha⟩ := keys
  subst len
  rw [← eq] at shapeRead
  exact ⟨vm, self, _, cs, ⟨_, _, _, _, _, _, _, read, shapeRead, last⟩,
    pointsToKey_ok hv, pointsToKey_ok ha, sub, inv⟩

/-- Only a top-level shape 19 or 20 can supply the selected quad. Its
shape byte and the controller that actually ran are recovered together. -/
theorem quadDispatch {s : Checked} {k : WrapKeys} {statement : ByteArray}
    {h : Heap F} {calls : Calls}
    (checked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : quadIdentity k calls = true) :
    ∃ mode, QuadDispatchRun s k statement h calls mode := by
  cases PairDispatchObs.«MultiStark::ix_aggr_v7».obs checked entry
  all_goals
    rename_i len read get last cast inv trace
    have selected := atQuadController identity inv (by rfl) (by
      rw [trace]
      repeat first
        | exact List.Sublist.refl _
        | apply List.Sublist.cons
        | apply List.Sublist.trans _ (List.sublist_append_right _ _))
  case n19 => exact ⟨false, quadRun false len read get last cast inv selected.2.1 selected.2.2⟩
  case n20 => exact ⟨true, quadRun true len read get last cast inv selected.2.1 selected.2.2⟩
  all_goals exact Bool.noConfusion (show false = true from selected.1)

end Ix.Cert.Aggr.V7Child
