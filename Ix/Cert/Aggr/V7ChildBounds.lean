import Ix.Cert.Aggr.V7Child
import IxVM_A_Refinement.Core.RomBound
import Aiur.Optimized.ObservedROM

/-! The ROM bound gives the generic child-row length proof even without
separately verified public inputs. Keep the VM-A memory proof independent
of the compiled VM's verification path. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)
open IxVM.Consistency (Bounded)
open Obs

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

private theorem loadNode {ctor : String} {args : List Val}
    (ld : loadValue h v = .ok (.construct wordNode ctor args)) :
    ∃ addr, v = .ptr (.enum wordNode) addr ∧ h[addr]? = some (.construct wordNode ctor args) := by
  cases v with
  | ptr t a =>
    cases ha : h[a]? with
    | none => simp [loadValue, ha, throw] at ld
    | some val =>
      by_cases ht : val.type = t
      · simp [loadValue, ha, ht, pure, Except.pure, bind, Except.bind] at ld
        subst val
        subst t
        exact ⟨a, by simp [Value.type], ha⟩
      · simp [loadValue, ha, ht, throw, bind, Except.bind] at ld
  | _ => cases ld

theorem Row.linked (rep : Row h xs v) :
    RepLinkedList wordNode "Nil" "Cons" (fun _ x w => w = wordV x) h xs v := by
  induction rep with
  | nil ld =>
    obtain ⟨_, rfl, cell⟩ := loadNode ld
    exact .nil cell
  | cons ld _ ih =>
    obtain ⟨_, rfl, cell⟩ := loadNode ld
    exact .cons cell rfl ih

private theorem shortRow {tail : Calls} (rep : Row h xs v)
    (bd : Bounded (⟨"AggregationV7::aggr_claim_field", [v, .field 0], h⟩ :: tail)) :
    xs.length < _root_.MultiStark.modulus :=
  lt_trans (IxVM.Refinement.RomBound.bounded_length_lt bd
    (c := ⟨"AggregationV7::aggr_claim_field", [v, .field 0], h⟩)
    List.mem_cons_self (p := v) List.mem_cons_self rep.linked) (by decide)

/-- Recover the boundedness used in `checkedChild` from the standard observed circuit
consumer output, also for the wrapper subtrace of a larger observation. -/
theorem bounded_of_trace {entries : List String} {src : Source F}
    {sp : Specialized src entries} (compiled : Optimized.GenericArtifact sp)
    {rom : WidthROM F} (valid : rom.Valid) (cap : rom.entries.length ≤ 2^39)
    {calls : Calls} (carried : CallsInROM (compiled.traceROM rom) calls)
    (sub : ∀ c ∈ cs, c ∈ calls) : Bounded cs := by
  obtain ⟨addrs, small, cover⟩ := compiled.traceROM_addresses rom
  exact ⟨_, WireROM.decode_valid (rom.toWireROM_valid valid _ _),
    ⟨addrs, small.trans cap, cover⟩, fun c mem => carried c (sub c mem)⟩

theorem checkedChild {kind : F} {verifyIdx aggrIdx : Nat} {allowed : Digest16}
    (rep : Row h xs v) (bd : Bounded cs)
    (ob : ObsFn (W s) "AggregationV7::aggr_checked_child_digest"
      [.field kind, v, natV verifyIdx, natV aggrIdx, digestValue allowed] h r h' cs) :
    h' = h ∧ ∃ out : Digest16, r = digestValue out ∧ (∀ i, (out i).val < 2^32) ∧
      ChildClaim kind verifyIdx aggrIdx allowed out xs := by
  apply checkedChildOfLength rep _ ob
  rcases «AggregationV7::aggr_checked_child_digest».obs ob with
      ⟨_, _, _, _, _, _, _, _, _, _, chan, hc, hk, len, hl, entry, he, read, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, chan, hc, _, hk, len, hl, entry, he,
        readAllowed, compare, read, rfl⟩
  · exact shortRow rep bd
  · exact shortRow rep bd

theorem wrap {kind : F} {vmVk selfVk : Val} {verifyIdx aggrIdx : Nat} {allowed out : Digest16}
    (bd : Bounded cs) (wire : carriesRow cs xs = true)
    (ob : ObsFn (W s) "AggregationV7::aggr_wrap"
      (wrapArgs kind vmVk selfVk verifyIdx aggrIdx allowed out) h r h' cs) :
    r = .tuple [] ∧ ChildClaim kind verifyIdx aggrIdx allowed out xs ∧
    (∀ i, (out i).val < 2^32) ∧
    ∃ rows claim, ChildVerification s kind vmVk selfVk h rows h' ∧
      SoleRow h' rows claim ∧ Row h' xs claim ∧
      (⟨decoder, [.field kind, claim, natV verifyIdx, natV aggrIdx, digestValue allowed], h'⟩ :
        Call F) ∈ cs := by
  unfold wrapArgs at ob
  obtain ⟨_, _, _, _, child, compare, wrapCalls⟩ := «AggregationV7::aggr_wrap».obs ob
  obtain ⟨rows, claim, afterBatch, reads, verify, single, checked, called, sub⟩ :=
    observedChild child
  have mem : (⟨decoder, [.field kind, claim, natV verifyIdx, natV aggrIdx, digestValue allowed],
      afterBatch⟩ : Call F) ∈ cs := by simp [wrapCalls, called]
  have bounded : Bounded reads := by
    apply IxVM.Refinement.RomBound.bounded_mono bd
    intro c hc
    simp [wrapCalls, sub c hc]
  have rep := rowOfCalls wire mem
  obtain ⟨rfl, result, rfl, u32, shape⟩ := checkedChild rep bounded checked
  obtain ⟨rfl, rfl, rfl⟩ := assertDigest compare
  exact ⟨rfl, shape, u32, rows, claim, verify, single, rep, mem⟩

end Ix.Cert.Aggr.V7Child
