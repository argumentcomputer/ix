import IxCCAiur.Compression.Refine.Aggr.FixedSamples
import IxCCAiur.Compression.Refine.Lenient.Certi
import IxCCAiur.Compression.WireBridge.StrictGap
import IxCCAiur.Compression.WireBridge.SampleGadget

/-! # Explicit ROM coverage of traced field draws

The probability statement concerns the joint event of a covered trace
and failed sampling. It does not assert that a concrete BLAKE3 execution
is covered by a random log, or condition the oracle distribution on any
hash agreement. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedSamples

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure CompressWrapSpec Refine.Lenient
open WireBridge (gadgetState ofBytes)
open WireBridge.StrictGap
open Cryptix.CertiFRI.P3 (Digest)
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.HonestRunOracle (tq tq_injective)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open private two_le_countAllNonCan_of_two_entries from IxCCAiur.Compression.WireBridge.StrictGap

/-- Coverage needs the concrete v6 transcript digest for every represented
empty-output field call. The bound allows up to 56 already buffered words.
Fresh BLAKE3 responses are 32 bytes, or four words. -/
def Covered (l : Log ByteAns) (cs : List (Call F)) : Prop :=
  ∀ {st : ChallengerState} {c : Call F}, c ∈ cs → SampleCall st c →
    byteListLen st.output ≤ 8 * 56 ∧
      (st.output = .nil → ∃ d : Digest,
        l.dlookup (tq (gadgetState st).input) = some d ∧
        Cryptix.CertiFRI.P3.blake3Transcript .v6Batch (gadgetState st).input = d.toBytes)

private theorem read_len (bs : ByteList) :
    byteListLen (readU8 bs).rest ≤ byteListLen bs - 1 := by
  cases bs with
  | nil => simp [readU8, byteListLen]
  | cons b t =>
    rw [readU8]
    split <;> simp [byteListLen]

private theorem pop_len (bs : ByteList) :
    byteListLen (pop8Bytes bs).state.output ≤ byteListLen bs - 8 := by
  unfold pop8Bytes
  dsimp only
  repeat' first | apply le_trans (read_len _) | apply Nat.sub_le_sub_right
  omega

private theorem rev_len (bs acc : ByteList) :
    byteListLen (byteListRevOnto bs acc) = byteListLen bs + byteListLen acc := by
  induction bs generalizing acc with
  | nil => simp [byteListRevOnto, byteListLen]
  | cons x xs ih => rw [byteListRevOnto, ih, byteListLen, byteListLen]; omega

private theorem drain : ∀ (n : Nat) (st : ChallengerState), byteListLen st.output ≤ 8 * n →
    ∃ j ≤ n, (drawn st j).output = .nil
  | 0, st, len => by
    refine ⟨0, le_rfl, ?_⟩
    cases e : st.output <;> simp [drawn, e]
    simp [e, byteListLen] at len
  | n+1, st, len => by
    cases e : st.output with
    | nil => exact ⟨0, Nat.zero_le _, e⟩
    | cons b t =>
      have next : byteListLen (chSample8 st).state.output ≤ 8 * n := by
        simp only [chSample8, e]
        exact le_trans (pop_len _) (by rw [e] at len; omega)
      obtain ⟨j, hj, emp⟩ := drain n _ next
      exact ⟨j+1, by omega, emp⟩


private theorem stateRel {st : ChallengerState} {c : Call F}
    (call : SampleCall st c) (emp : st.output = .nil) :
    ChallengerRel st (gadgetState st) := by
  obtain ⟨_, _, _, _, ⟨i, hi, _⟩, _, small⟩ := call
  refine ⟨?_, ?_, by omega, ?_, rfl, rfl, rfl⟩
  · rw [hi]
    exact Refine.Transcript.validBytes_ofBytes i
  · rw [emp]
    trivial
  · rw [emp]
    rfl

private theorem same {s t : ChallengerState} {c d : Call F}
    (cs : SampleCall s c) (ct : SampleCall t d) (es : s.output = .nil) (et : t.output = .nil)
    (eq : tq (gadgetState s).input = tq (gadgetState t).input) : s = t := by
  have bytes := congrArg (fun b : ByteArray => ofBytes b.data.toList) (tq_injective eq)
  simp only [WireBridge.gadgetState_input] at bytes
  rw [Refine.Transcript.ofBytes_toUInt8List _ (stateRel cs es).validInput,
      Refine.Transcript.ofBytes_toUInt8List _ (stateRel ct et).validInput] at bytes
  cases s
  cases t
  congr
  exact es.trans et.symm

private theorem rejected_digest {l : Log ByteAns} {cs : List (Call F)}
    (cover : Covered l cs) {st : ChallengerState} {c : Call F}
    (mem : c ∈ cs) (call : SampleCall st c) (emp : st.output = .nil)
    (rejects : ∀ j, j < 4 → Rejects (drawn st j)) :
    ∃ d : Digest, l.dlookup (tq (gadgetState st).input) = some d ∧ allFourNonCanonical d := by
  obtain ⟨d, hit, eq⟩ := (cover mem call).2 emp
  refine ⟨d, hit, ?_⟩
  by_contra accepts
  have some := sampleBaseWith_4_isSome_of_not_allFourNonCanonical
    (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) (s := gadgetState st)
    rfl (by simp [gadgetState, emp, byteListToUInt8List]) eq accepts
  obtain ⟨⟨a, t⟩, ht⟩ := Option.isSome_iff_exists.mp some
  have ok := chSampleGlF_of_sampleBaseWith 4 (stateRel call emp) ht
  rw [chSampleGlF_drawn 4 0 st rejects] at ok
  contradiction

/-- An observed terminating run visits distinct states. If at least 64
words reject, two distinct empty-buffer states each process a full digest
with all four words rejected. This does not require a collision hypothesis. -/
theorem twoRejected {l : Log ByteAns} {cs : List (Call F)}
    (cover : Covered l cs) (failed : ¬ SampleBound 64 cs) : HasTwoAllNonCan l := by
  obtain ⟨c, st, k, mem, call, _, _, late, rejects, accepts, calls⟩ := failure failed
  obtain ⟨i, hi, ei⟩ := drain 56 st (cover mem call).1
  have next : byteListLen (drawn st (i + 1)).output ≤ 8 * 3 := by
    rw [drawn_succ]
    simp only [chSample8, ei]
    refine le_trans (pop_len _) ?_
    rw [rev_len, byteListLen_digest32Onto, byteListLen]
  obtain ⟨n, hn, en⟩ := drain 3 _ next
  let j := i + 1 + n
  have ej : (drawn st j).output = .nil := by rw [drawn_add]; exact en
  have hj : j ≤ 60 := by unfold j; omega
  obtain ⟨c₁, m₁, h₁⟩ := calls i (by omega)
  obtain ⟨c₂, m₂, h₂⟩ := calls j (by omega)
  obtain ⟨d₁, hit₁, bad₁⟩ := rejected_digest cover m₁ h₁ ei (by
    intro a ha
    rw [← drawn_add]
    exact rejects _ (by omega))
  obtain ⟨d₂, hit₂, bad₂⟩ := rejected_digest cover m₂ h₂ ej (by
    intro a ha
    rw [← drawn_add]
    exact rejects _ (by omega))
  refine two_le_countAllNonCan_of_two_entries ?_ hit₁ hit₂ bad₁ bad₂
  intro eq
  have ij := drawn_injective rejects accepts (by omega : i ≤ k) (by omega : j ≤ k)
    (same h₁ h₂ ei ej eq)
  unfold j at ij
  omega

/-- Even for an adaptively chosen trace, the joint event of coverage and
semantic failure is bounded by the probability of two bad responses. -/
theorem covered_failure_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ cs, Covered l cs ∧ ¬ SampleBound 64 cs) c [] ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 := by
  refine le_trans (prob_mono_of_outcome ?_) (prob_hasTwoAllNonCan_le_pow257 hc)
  rintro _ _ _ ⟨cs, cover, failed⟩
  exact twoRejected cover failed

/-- info: 'Refine.Aggr.FixedSamples.covered_failure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered_failure_le

end Refine.Aggr.FixedSamples
