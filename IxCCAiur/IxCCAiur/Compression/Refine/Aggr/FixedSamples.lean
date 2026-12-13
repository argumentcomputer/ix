import IxCCAiur.Compression.Refine.Aggr.Decode
import IxCCAiur.Compression.Refine.Lenient.SampleBound

/-! # Replay the fixed verifier's rejection sampling

The trace records the two challenger stream pointers and the heap at
each field draw. Replaying the strict sampler on those bytes suffices for
all extension draws whose calls occur in this trace. The converse witness
isolates an actual sequence of at least 64 rejections when the semantic
bound fails. A malformed trace can also fail the executable check.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedSamples

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open CompressWrapPure Refine.Lenient
open Refine.Transcript (ChRep ch_sample_field_refines)
open WireBridge (ofBytes)

/-- Reconstruct the challenger before a field draw. -/
def state (c : Call F) : Option ChallengerState := do
  let [ip, op] := c.args | none
  let input ← streamBytes c.heap ip
  let output ← streamBytes c.heap op
  return ⟨ofBytes input, ofBytes output⟩

def checkCall (c : Call F) : Bool :=
  if c.name == "Transcript::ch_sample_field" then
    match state c with
    | some st => (chSampleGl st).ok == 1
    | none => false
  else true

/-- Replay every field draw, including recursive draws, against the recorded heap. -/
def check (cs : List (Call F)) : Bool := cs.all checkCall

theorem state_of_rep {st : ChallengerState} {h : Heap F} {ip op : SourceValue F}
    (rep : ChRep h st ip op) :
    state ⟨"Transcript::ch_sample_field", [ip, op], h⟩ = some st := by
  obtain ⟨⟨i, hi, si⟩, ⟨o, ho, so⟩, _⟩ := rep
  simp [state, streamBytes_of_stream si, streamBytes_of_stream so, ← hi, ← ho]

variable {cs : List (Call F)}

private theorem of_fields
    (good : ∀ {st : ChallengerState} {ip op r : SourceValue F} {h t : Heap F}
      {trace : List (Call F)},
      (⟨"Transcript::ch_sample_field", [ip, op], h⟩ : Call F) ∈ cs →
      (∀ c ∈ trace, c ∈ cs) → ChRep h st ip op → ObsFn W "Transcript::ch_sample_field" [ip, op] h r t trace →
      (chSampleGl st).ok = 1) : SampleBound 64 cs := by
  apply sampleBound_of_strict
  intro st ip op r h t trace sub rep obs
  obtain ⟨m0, cs0, c0, i0, o0, m1, cs1, c1, i1, o1, m2, cs2, c2, i2, o2, e0, e1, e2, _, _,
    calls⟩ := MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obs obs
  subst trace
  have k0 := good (sub _ (by simp)) (fun c hc => sub c (by simp [hc])) rep e0
  obtain ⟨_, _, _, _, eq0, rep0⟩ := ch_sample_field_refines rep k0 e0.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq0
  obtain ⟨rfl, rfl, rfl⟩ := eq0
  have k1 := good (sub _ (by simp)) (fun c hc => sub c (by simp [hc])) rep0 e1
  obtain ⟨_, _, _, _, eq1, rep1⟩ := ch_sample_field_refines rep0 k1 e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq1
  obtain ⟨rfl, rfl, rfl⟩ := eq1
  have k2 := good (sub _ (by simp)) (fun c hc => sub c (by simp [hc])) rep1 e2
  rw [← chSampleExtF_64, chSampleExtF_of_ok (k := 64) (st := st) k0 k1 k2]

theorem bound (ok : check cs = true) : SampleBound 64 cs := by
  apply of_fields
  intro st ip op r h t trace mem _ rep _
  have passed := List.all_eq_true.mp ok _ mem
  simpa only [checkCall, beq_self_eq_true, ↓reduceIte, state_of_rep rep, beq_iff_eq] using passed

/-- The failed semantic bound identifies a represented field draw in the trace.
Its first accepting word occurs after at least 64 rejected words. -/
theorem failure (failed : ¬ SampleBound 64 cs) :
    ∃ (c : Call F) (st : ChallengerState) (k : Nat),
      c ∈ cs ∧ SampleCall st c ∧ state c = some st ∧ checkCall c = false ∧
      64 ≤ k ∧ (∀ j, j < k → Rejects (drawn st j)) ∧ ¬ Rejects (drawn st k) ∧
      (∀ j, j ≤ k → ∃ c ∈ cs, SampleCall (drawn st j) c) := by
  by_contra none
  apply failed
  apply of_fields
  intro st ip op r h t trace mem sub rep obs
  by_contra rejected
  obtain ⟨k, rejects, accepts, calls, _⟩ := ch_sample_field_run trace.length le_rfl rep obs
  have late : 64 ≤ k := by
    by_contra! small
    have ok := chSampleGlF_accepts rejects accepts
    apply rejected
    rw [← chSampleGlF_64, chSampleGlF_mono (show k + 1 ≤ 64 by omega) (by omega : (chSampleGlF (k + 1) st).ok ≠ 0)]
    exact ok
  apply none
  refine ⟨_, st, k, mem, ⟨rfl, ip, op, rfl, rep⟩, state_of_rep rep, ?_, late, rejects, accepts, ?_⟩
  · simp [checkCall, state_of_rep rep, rejected]
  · intro j hj
    by_cases z : j = 0
    · subst j
      exact ⟨_, mem, rfl, ip, op, rfl, rep⟩
    obtain ⟨c, m, r⟩ := calls j (by omega) hj
    exact ⟨c, sub c m, r⟩

/-- info: 'Refine.Aggr.FixedSamples.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound

/-- info: 'Refine.Aggr.FixedSamples.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms failure

end Refine.Aggr.FixedSamples
