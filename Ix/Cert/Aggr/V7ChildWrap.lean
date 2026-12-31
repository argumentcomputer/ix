import Ix.Cert.Aggr.V7ChildChecked

/-! # The observed v7 wrapper and the exact child pointer

The heap check reads only the canonical data it is asked to identify, stopping
at the claimed number of words and requiring an actual Nil. It does not run
another child verifier. A successful wrapper observation identifies the child
call, its returned claims pointer and the single row read from it.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)
open Obs

def checkRow (h : Heap F) : List F → Val → Bool
  | [], v =>
    match loadValue h v with
    | .ok (.construct n tag []) => n == wordNode && tag == "Nil"
    | _ => false
  | x :: xs, v =>
    match loadValue h v with
    | .ok (.construct n tag [w, rest]) =>
      n == wordNode && tag == "Cons" && w == wordV x && checkRow h xs rest
    | _ => false

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

theorem checkRow_iff : checkRow h xs v = true ↔ Row h xs v := by
  constructor
  · induction xs generalizing v with
    | nil =>
      rw [checkRow]
      split
      · rename_i ld
        simp only [Bool.and_eq_true, beq_iff_eq]
        rintro ⟨rfl, rfl⟩
        exact .nil ld
      · simp
    | cons x xs ih =>
      rw [checkRow]
      split
      · rename_i ld
        simp only [Bool.and_eq_true, beq_iff_eq]
        rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, ok⟩
        exact .cons ld (ih ok)
      · simp
  · intro rep
    induction rep with
    | nil ld => simp [checkRow, ld]
    | cons ld _ ih => simp [checkRow, ld, ih]

def decoder := "AggregationV7::aggr_checked_child_digest"

/-- The observed wrapper contains a checked child call. At every such call the
actual pointer reads exactly the selected row of Goldilocks words. -/
def carriesRow (cs : Calls) (xs : List F) : Bool :=
  cs.any (fun c => c.name == decoder) &&
  cs.all fun c =>
    if c.name == decoder then
      match c.args with
      | _ :: claim :: _ => checkRow c.heap xs claim
      | _ => false
    else true

theorem rowOfCalls {kind : Val} {args : List Val} (ok : carriesRow cs xs = true)
    (mem : (⟨decoder, kind :: v :: args, h⟩ : Call F) ∈ cs) : Row h xs v := by
  simp only [carriesRow, Bool.and_eq_true] at ok
  have hr := List.all_eq_true.mp ok.2 _ mem
  exact checkRow_iff.mp (by simpa using hr)

/-- The child verifier returned a list with exactly one row, which was the input
to the child digest decoder. -/
def SoleRow (h : Heap F) (rows claim : Val) : Prop :=
  ∃ tail, loadValue h rows =
      .ok (.construct Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Cons" [claim, tail]) ∧
    loadValue h tail = .ok (.construct Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" [])

theorem onlyClaim {rows : Val}
    (ob : ObsFn (W s) "AggregationV7::aggr_only_claim" [rows] h v h' cs) :
    h' = h ∧ SoleRow h rows v := by
  obtain ⟨_, tail, head, last, rfl, rfl, _⟩ := «AggregationV7::aggr_only_claim».obs ob
  exact ⟨rfl, tail, head, last⟩

def wrapArgs (kind : F) (vmVk selfVk : Val) (verifyIdx aggrIdx : Nat)
    (allowed out : Digest16) : List Val :=
  [.field kind, vmVk, selfVk, natV verifyIdx, natV aggrIdx, digestValue allowed, digestValue out]

/-- The child proof is read through either the generic v7 loader or the fixed
IxVM verifier. The fixed path is restricted to kind zero. -/
def ChildVerification (s : Checked) (kind : F) (vmVk selfVk : Val)
    (h : Heap F) (rows : Val) (h' : Heap F) (slot : F := 0) : Prop :=
  (∃ sys mid sysCalls verifyCalls,
    ObsFn (W s) "AggregationV7::aggr_load_sys_v7" [.field kind, vmVk, selfVk]
      h sys mid sysCalls ∧
    ObsFn (W s) "AggregationV7::aggr_verify_child_v7" [sys, .field slot]
      mid rows h' verifyCalls) ∨
  (checkFns s.src Fixed.program = true ∧ kind = 0 ∧
    ∃ verifyCalls, ObsFn (W s) "AggregationV7::aggr_verify_child_fixed" [vmVk, .field slot]
      h rows h' verifyCalls)

/-- The actual batch check returned one on the very rows decoded from channel 2.
The fixed branch also ran the key-digest assertion. -/
theorem ChildVerification.batch {kind slot : F} {vmVk selfVk rows : Val}
    (verified : ChildVerification s kind vmVk selfVk h rows h' slot) :
    ∃ cidx clen input start mid decoded rest readCalls decodeCalls idx len batchCalls,
      ObsFn (W s) "StarkIO::read_byte_stream" [.field 2, cidx, clen] start input mid readCalls ∧
      ObsFn (W s) "BatchVerifierV7::read_claims" [input] mid (.tuple [rows, rest])
        decoded decodeCalls ∧
      loadValue decoded rest = .ok (.construct Names.«Lists::Node<Field>» "Nil" []) ∧
      ((∃ sys sysCalls, ObsFn (W s) "AggregationV7::aggr_load_sys_v7"
        [.field kind, vmVk, selfVk] h sys start sysCalls ∧
        ObsFn (W s) "BatchVerifierV7::verify_batch_at_v7" [sys, idx, len, rows]
          decoded (.field 1) h' batchCalls) ∨
       (kind = 0 ∧ (∃ value keyCalls, ObsFn (W s) "FixedIxvmKeyV7::assert_vk_digest" [vmVk]
          h value start keyCalls) ∧
        ObsFn (W s) "FixedIxvmKeyV7::verify_batch_at_fixed" [idx, len, rows]
          decoded (.field 1) h' batchCalls)) := by
  rcases verified with ⟨sys, start, sysCalls, _, load, verify⟩ | ⟨branch, kindEq, _, verify⟩
  · obtain ⟨_, idx, len, _, i, n, bytes, mid, readCalls, decoded, decodeCalls, _, rest,
      _, _, batchCalls, _, _, _, _, read, parse, last, batch, rfl, rfl, rfl, _⟩ :=
      «AggregationV7::aggr_verify_child_v7».obs verify
    exact ⟨i, n, bytes, start, mid, decoded, rest, readCalls, decodeCalls, idx, len, batchCalls,
      read, parse, last, Or.inl ⟨sys, sysCalls, load, batch⟩⟩
  · obtain ⟨value, start, keyCalls, _, idx, len, _, i, n, bytes, mid, readCalls, decoded,
      decodeCalls, _, rest, _, _, batchCalls, key, _, _, _, _, read, parse, last,
      batch, rfl, rfl, rfl, _⟩ := FixedObs.«AggregationV7::aggr_verify_child_fixed».obs branch verify
    exact ⟨i, n, bytes, start, mid, decoded, rest, readCalls, decodeCalls, idx, len, batchCalls,
      read, parse, last, Or.inr ⟨kindEq, ⟨value, keyCalls, key⟩, batch⟩⟩

theorem observedChild {kind slot : F} {vmVk selfVk verifyIdx aggrIdx allowed : Val}
    (child : ObsFn (W s) dispatch [.field kind, .field slot, vmVk, selfVk, verifyIdx, aggrIdx, allowed]
      h r h' cs) :
    ∃ rows claim mid reads,
      ChildVerification s kind vmVk selfVk h rows mid slot ∧ SoleRow mid rows claim ∧
      ObsFn (W s) decoder [.field kind, claim, verifyIdx, aggrIdx, allowed] mid r h' reads ∧
      (⟨decoder, [.field kind, claim, verifyIdx, aggrIdx, allowed], mid⟩ : Call F) ∈ cs ∧
      ∀ c ∈ reads, c ∈ cs := by
  unfold dispatch at child
  rcases variants s with branch | branch
  · obtain ⟨sys, mid, sysCalls, claim, afterOnly, _, rows, afterBatch, verifyCalls, reads,
      load, verify, one, checked, callsEq⟩ :=
      DynamicObs.«AggregationV7::aggr_child_check_env_digest».obs branch child
    obtain ⟨heapEq, single⟩ := onlyClaim one
    subst afterOnly
    refine ⟨rows, claim, afterBatch, reads, Or.inl ⟨sys, mid, sysCalls, verifyCalls, load, verify⟩,
      single, checked, ?_, ?_⟩
    · simp [decoder, callsEq]
    · intro c hc; simp [callsEq, hc]
  · obtain ⟨claim, afterOnly, _, reads, segment, checked, callsEq⟩ :=
      FixedObs.«AggregationV7::aggr_child_check_env_digest».obs branch child
    rcases segment with ⟨_, rows, mid, verifyCalls, hk, verify, one, _⟩ |
      ⟨sys, start, sysCalls, _, rows, mid, verifyCalls, _, load, verify, one, _⟩
    · obtain ⟨heapEq, single⟩ := onlyClaim one
      subst afterOnly
      refine ⟨rows, claim, mid, reads, Or.inr ⟨branch, Value.field.inj hk, verifyCalls, verify⟩,
        single, checked, ?_, ?_⟩
      · simp [decoder, callsEq]
      · intro c hc; simp [callsEq, hc]
    · obtain ⟨heapEq, single⟩ := onlyClaim one
      subst afterOnly
      refine ⟨rows, claim, mid, reads, Or.inl ⟨sys, start, sysCalls, verifyCalls, load, verify⟩,
        single, checked, ?_, ?_⟩
      · simp [decoder, callsEq]
      · intro c hc; simp [callsEq, hc]

/-- Both production wrap paths call the child verifier at key zero and compare its
single row with the full-width public inputs. The row identity is checked at the
observed heap. No child-verifier soundness assertion is used. -/
theorem wrapOfLength {kind : F} {vmVk selfVk : Val} {verifyIdx aggrIdx : Nat} {allowed out : Digest16}
    (bound : xs.length < _root_.MultiStark.modulus) (wire : carriesRow cs xs = true)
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
  obtain ⟨rows, claim, afterBatch, _, verify, single, checked, called, _⟩ :=
    observedChild child
  have mem : (⟨decoder, [.field kind, claim, natV verifyIdx, natV aggrIdx, digestValue allowed],
      afterBatch⟩ : Call F) ∈ cs := by simp [wrapCalls, called]
  have rep := rowOfCalls wire mem
  obtain ⟨rfl, result, rfl, u32, shape⟩ := checkedChildOfLength rep bound checked
  obtain ⟨rfl, rfl, rfl⟩ := assertDigest compare
  exact ⟨rfl, shape, u32, rows, claim, verify, single, rep, mem⟩

end Ix.Cert.Aggr.V7Child
