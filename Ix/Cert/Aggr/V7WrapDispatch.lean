import Ix.Cert.Aggr.V7PairDispatch
import Batteries.Tactic.OpenPrivate

/-! Identify the actual shape-0 or shape-1 wrap at the v7 public entry.
A matching call nested under another controller cannot select a wrap. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest digestValue)
open private controller from Ix.Cert.Aggr.V7PairDispatch
open private matchedCall bodyInWrap from Ix.Cert.Aggr.V7ChildChain

/-- Check every controller in the supplied observation, including the
one selected directly by the public dispatcher. -/
def wrapIdentity (k : WrapKeys) (kind : F) (statement : ByteArray) (calls : Calls) : Bool :=
  calls.any (fun c => controller c.name) &&
  calls.all fun c =>
    if controller c.name then matchesWrap k kind statement c else true

private theorem atWrapController {s : Checked} {k : WrapKeys} {kind : F} {statement : ByteArray}
    {calls cs : Calls} {h h' : Heap F} {r : Val} {name : String} {args : List Val}
    (ok : wrapIdentity k kind statement calls = true)
    (_run : ObsFn (W s) name args h r h' cs)
    (known : controller name = true) (sub : (⟨name, args, h⟩ :: cs).Sublist calls) :
    (name == "AggregationV7::aggr_wrap") = true ∧
    matchesWrap k kind statement ⟨name, args, h⟩ = true ∧ cs.Sublist calls := by
  simp only [wrapIdentity, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 _ (sub.subset List.mem_cons_self)
  simp only [known, ↓reduceIte] at test
  refine ⟨?_, test, (List.Sublist.cons _ (List.Sublist.refl _)).trans sub⟩
  simp only [matchesWrap, Bool.and_eq_true] at test
  exact test.1

private theorem dispatchWrapRun (code : Nat) {s : Checked} {k : WrapKeys} {kind : F}
    {child statement : ByteArray} {calls cs : Calls}
    {len idx input rest shape : Val} {start mid finish h h' : Heap F} {a b c : Calls}
    {tail : List Val}
    (length : len = .field 1)
    (read : ObsFn (W s) "StarkIO::read_byte_stream" [.field 6, idx, len] start input mid a)
    (shapeRead : ObsFn (W s) "AggregationV7::aggr_read_byte" [input] mid (.tuple [shape, rest]) finish b)
    (last : loadValue finish rest = .ok (.construct PairDispatchObs.Names.«Lists::Node<Field>» "Nil" []))
    (cast : ObsFn (W s) "UInt8::to_field" [shape] finish (natV code) h c)
    (inv : ObsFn (W s) "AggregationV7::aggr_wrap" (natV code :: tail) h (.tuple []) h' cs)
    (checked : matchesWrap k kind statement ⟨"AggregationV7::aggr_wrap", natV code :: tail, h⟩ = true)
    (sub : cs.Sublist calls) (wire : carriesBody calls child = true) :
    (kind = (code : F) ∧ ∃ atWrap, ShapeRead s code atWrap) ∧ ObservedWrap s k kind child statement := by
  obtain ⟨eq, rfl, _⟩ := Obs.«UInt8::to_field».obs cast
  subst len
  rw [← eq] at shapeRead
  obtain ⟨v, a, _, args, hv, ha⟩ := matchedCall checked
  change natV code :: tail = wrapArgs kind v a k.vmIdx.val k.aggrIdx.val
    (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 statement)) at args
  have tag : kind = (code : F) := (Value.field.inj (List.cons.inj args).1).symm
  rw [args] at inv
  have body := bodyInWrap (k := k) wire inv (fun _ mem => sub.subset mem)
  exact ⟨⟨tag, _, _, _, _, _, _, _, _, read, shapeRead, last⟩,
    _, h', v, a, _, cs, hv, ha, body, inv⟩

/-- The selected public entry branch yields the same kind as the observed
channel-6 shape and the exact wrapper invocation, including the decoder
row check on that invocation's own ordered subtrace. -/
theorem wrapDispatch {s : Checked} {k : WrapKeys} {kind : F} {child statement : ByteArray}
    {h : Heap F} {calls : Calls}
    (dispatchChecked : checkFns s.src PairDispatch.program = true)
    (entry : ObsFn (W s) _root_.MultiStark.aggregateV7Entry
      [digestValue (packDigest (Address.b2m16 k.allowed)),
       digestValue (packDigest (Address.b2m16 statement))] [] (.tuple []) h calls)
    (identity : wrapIdentity k kind statement calls = true)
    (wire : carriesBody calls child = true) :
    ((kind = 0 ∧ ∃ mid, ShapeRead s 0 mid) ∨ (kind = 1 ∧ ∃ mid, ShapeRead s 1 mid)) ∧
    ObservedWrap s k kind child statement := by
  cases PairDispatchObs.«MultiStark::ix_aggr_v7».obs dispatchChecked entry
  all_goals
    rename_i len read get last cast inv trace
    have selected := atWrapController identity inv (by rfl) (by
      rw [trace]
      repeat first
        | exact List.Sublist.refl _
        | apply List.Sublist.cons
        | apply List.Sublist.trans _ (List.sublist_append_right _ _))
  case n0 =>
    obtain ⟨⟨tag, seen⟩, wrap⟩ :=
      dispatchWrapRun 0 len read get last cast inv selected.2.1 selected.2.2 wire
    exact ⟨Or.inl ⟨by simpa using tag, seen⟩, wrap⟩
  case n1 =>
    obtain ⟨⟨tag, seen⟩, wrap⟩ :=
      dispatchWrapRun 1 len read get last cast inv selected.2.1 selected.2.2 wire
    exact ⟨Or.inr ⟨by simpa using tag, seen⟩, wrap⟩
  all_goals exact Bool.noConfusion (show false = true from selected.1)

/-- info: 'Ix.Cert.Aggr.V7Child.wrapDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrapDispatch

end Ix.Cert.Aggr.V7Child
