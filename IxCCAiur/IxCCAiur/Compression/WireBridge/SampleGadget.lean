import IxCCAiur.Compression.CompressWrapCoreSpec
import Ix.Cert.MultiStarkSource.SampleField

/-! # The mirror's field samplers against the deployed transcript gadgets (`WireBridge.SampleGadget`)

The mirror samples with `CompressWrapPure.chSampleGl` (`chSampleGlFuel 64`) and `chSampleExt` on a
byte-list challenger; the deployed program samples with `Transcript::ch_sample_field` and
`Transcript::ch_sample_ext` on two byte streams in the heap. `StreamRel st h ip op` says the
streams `ip`, `op` of `h` hold the mirror's input and output buffers of `st`, under the
well-formedness `CompressWrapSpec.ChallengerRel` asks of the mirror state (bytes below `256`, an
output buffer of whole words) and with an input buffer of fewer than `2 ^ 64` bytes (the bound of
the gadget's contract). The CertiFRI state the gadget's contract speaks of is `gadgetState st`,
the one state `ChallengerRel` couples with `st`.

* `ch_sample_field_eq_chSampleGl`: when the mirror's `chSampleGl` accepts, the gadget returns the
  mirror's element (as its eight bytes) and streams related to the mirror's next state; the
  gadget rejected `k < 64` words, and CertiFRI's `sampleBaseWith` agrees at every fuel above `k`.
* `ch_sample_ext_eq_chSampleExt`: the same for `chSampleExt` and `ch_sample_ext`, with CertiFRI's
  `sampleExt3?` returning the same element and state.

The relation is one-sided. The gadget has no fuel: from a state whose first `64` sampled words are
all at least the Goldilocks order, the mirror's `chSampleGl` returns `ok = 0` while the gadget
goes on sampling and returns an element; from a state with at least `256` such words CertiFRI's
`sampleBase` returns `none` while the gadget still returns one. These states bear only on the
completeness of the mirror (it rejects where the deployed program accepts), not on the statement
proved here, which holds whenever the mirror accepts.
-/

set_option autoImplicit false

namespace WireBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure CompressWrapSpec
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Sample (FieldSample ch_sample_field_state)
open IxVM.Refinement.Ingress (u64v)

/-- The CertiFRI challenger state of the mirror's state `st`: its two buffers as byte lists, not
exhausted. -/
def gadgetState (st : CompressWrapPure.ChallengerState) : Cryptix.CertiFRI.P3.ChallengerState :=
  ⟨⟨(byteListToUInt8List st.input).toArray⟩, byteListToUInt8List st.output, false⟩

/-- **The gadget's streams hold the mirror's challenger state.** The streams `ip`, `op` of `h`
hold the input and output buffers of `st` as bytes; the buffers are byte lists, the output buffer
has whole words, and the input buffer has fewer than `2 ^ 64` bytes. -/
structure StreamRel (st : CompressWrapPure.ChallengerState) (h : Heap F) (ip op : SourceValue F) :
    Prop where
  validInput : ValidBytes st.input
  validOutput : ValidBytes st.output
  outputMod8 : byteListLen st.output % 8 = 0
  inputLt : byteListLen st.input < 2 ^ 64
  input : MultiStarkSource.Aggregate.Leaf.Stream h (byteListToUInt8List st.input) ip
  output : MultiStarkSource.Aggregate.Leaf.Stream h (byteListToUInt8List st.output) op

theorem gadgetState_input (st : CompressWrapPure.ChallengerState) :
    (gadgetState st).input.data.toList = byteListToUInt8List st.input := by
  simp [gadgetState]

theorem gadgetState_size (st : CompressWrapPure.ChallengerState) :
    (gadgetState st).input.size = byteListLen st.input := by
  simp [gadgetState, ByteArray.size, byteListToUInt8List_length]

/-- Streams related to `st` couple `st` with `gadgetState st`. -/
theorem challengerRel_gadgetState {st : CompressWrapPure.ChallengerState} {h : Heap F}
    {ip op : SourceValue F} (hs : StreamRel st h ip op) : ChallengerRel st (gadgetState st) where
  validInput := hs.validInput
  validOutput := hs.validOutput
  inputBound := by have := hs.inputLt; omega
  outputMod8 := hs.outputMod8
  inputEq := rfl
  outputEq := rfl
  notExhausted := rfl

/-- `ChallengerRel` couples `st` with `gadgetState st` only. -/
theorem eq_gadgetState {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) : s = gadgetState st := by
  rcases s with ⟨i, o, e⟩
  have hi := hrel.inputEq
  have ho := hrel.outputEq
  have he := hrel.notExhausted
  simp only at hi ho he
  subst hi ho he
  rfl

/-- The streams of the state `gadgetState st` hold `st`, when its input buffer has fewer than
`2 ^ 64` bytes. -/
theorem streamRel_of_rel {st : CompressWrapPure.ChallengerState} {h : Heap F}
    {ip op : SourceValue F} (hrel : ChallengerRel st (gadgetState st))
    (hn : (gadgetState st).input.size < 2 ^ 64)
    (hi : MultiStarkSource.Aggregate.Leaf.Stream h (gadgetState st).input.data.toList ip)
    (ho : MultiStarkSource.Aggregate.Leaf.Stream h (gadgetState st).output op) :
    StreamRel st h ip op where
  validInput := hrel.validInput
  validOutput := hrel.validOutput
  outputMod8 := hrel.outputMod8
  inputLt := gadgetState_size st ▸ hn
  input := gadgetState_input st ▸ hi
  output := ho

/-- **`Transcript::ch_sample_field` is the mirror's `chSampleGl` where the mirror accepts.** On
streams holding the mirror's challenger state `st` (`StreamRel`), if `chSampleGl st` accepts, then
the gadget returns the eight bytes of the mirror's element `(chSampleGl st).val` and streams
holding the mirror's next state `(chSampleGl st).state`, in an extension of the heap. The gadget
rejected `k < 64` words; CertiFRI's `sampleBaseWith` on `gadgetState st` returns the element `a`
whose value is the mirror's and the state `gadgetState (chSampleGl st).state` at every fuel above
`k`, and `none` at every other. -/
theorem ch_sample_field_eq_chSampleGl {st : CompressWrapPure.ChallengerState}
    {ip op r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Transcript::ch_sample_field" [ip, op] h r h')
    (hs : StreamRel st h ip op) (hok : (chSampleGl st).ok = 1) :
    Heap.Extends h h' ∧ ∃ (k : Nat) (a : Cryptix.CertiFRI.P3.Goldilocks) (i' o' : SourceValue F),
      k < 64 ∧
      (∀ fuel, Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith
          (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) fuel (gadgetState st) =
        if k < fuel then some (a, gadgetState (chSampleGl st).state) else none) ∧
      a.val.toNat = (chSampleGl st).val ∧
      r = .tuple [u64v (UInt64.ofNat (chSampleGl st).val), i', o'] ∧
      StreamRel (chSampleGl st).state h' i' o' := by
  have hrel := challengerRel_gadgetState hs
  obtain ⟨ext, k, a, s', i', o', hk, hr, hi', ho', -, hn'⟩ :=
    ch_sample_field_state (s := gadgetState st) ev ((gadgetState_input st).symm ▸ hs.input)
      hs.output rfl (by rw [gadgetState_size]; exact hs.inputLt)
  obtain ⟨a0, s0, h64, -, -, -, hv, hrel'⟩ :=
    chSampleGlFuel_eq_sampleBaseStrict 64 64 (le_refl _) hrel hok
  have hs0 := eq_gadgetState hrel'
  have e : (if k < 64 then some (a, s') else none) = some (a0, s0) := (hk 64).symm.trans h64
  by_cases hk64 : k < 64
  · simp only [hk64, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    subst hs0
    refine ⟨ext, k, a, i', o', hk64, hk, hv, ?_, streamRel_of_rel hrel' hn' hi' ho'⟩
    have hv' : a.val.toNat = (chSampleGl st).val := hv
    rw [hr, ← hv', UInt64.ofNat_toNat]
  · simp [hk64] at e

theorem chSampleGlFuel_ok (k : Nat) (st : CompressWrapPure.ChallengerState) :
    (chSampleGlFuel k st).ok = 0 ∨ (chSampleGlFuel k st).ok = 1 := by
  induction k generalizing st with
  | zero => exact Or.inl rfl
  | succ k ih =>
    unfold chSampleGlFuel
    dsimp only
    split
    · exact Or.inr rfl
    · exact ih _

/-- An accepting `chSampleExt` is three accepting `chSampleGl` in turn. -/
theorem chSampleExt_parts {st : CompressWrapPure.ChallengerState}
    (hok : (chSampleExt st).ok = 1) :
    (chSampleGl st).ok = 1 ∧ (chSampleGl (chSampleGl st).state).ok = 1 ∧
      (chSampleGl (chSampleGl (chSampleGl st).state).state).ok = 1 ∧
      (chSampleExt st).val = ExtGl.mk (chSampleGl st).val (chSampleGl (chSampleGl st).state).val
        (chSampleGl (chSampleGl (chSampleGl st).state).state).val ∧
      (chSampleExt st).state = (chSampleGl (chSampleGl (chSampleGl st).state).state).state := by
  unfold chSampleExt at hok ⊢
  rcases chSampleGlFuel_ok 64 st with h0 | h0
  · simp [chSampleGl, h0] at hok
  rcases chSampleGlFuel_ok 64 (chSampleGl st).state with h1 | h1
  · simp only [chSampleGl] at h1; simp [chSampleGl, h0, h1] at hok
  rcases chSampleGlFuel_ok 64 (chSampleGl (chSampleGl st).state).state with h2 | h2
  · simp only [chSampleGl] at h1 h2; simp [chSampleGl, h0, h1, h2] at hok
  simp only [chSampleGl] at h1 h2 ⊢
  simp [h0, h1, h2]

/-- **`Transcript::ch_sample_ext` is the mirror's `chSampleExt` where the mirror accepts.** On
streams holding the mirror's challenger state `st` (`StreamRel`), if `chSampleExt st` accepts,
then the gadget returns the eight bytes of each coordinate of the mirror's element
`(chSampleExt st).val` and streams holding the mirror's next state `(chSampleExt st).state`, in an
extension of the heap; CertiFRI's `sampleExt3?` on `gadgetState st` returns an element with the
same coordinates and the state `gadgetState (chSampleExt st).state`. -/
theorem ch_sample_ext_eq_chSampleExt {st : CompressWrapPure.ChallengerState}
    {ip op r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Transcript::ch_sample_ext" [ip, op] h r h')
    (hs : StreamRel st h ip op) (hok : (chSampleExt st).ok = 1) :
    Heap.Extends h h' ∧ ∃ (e : Cryptix.CertiFRI.P3.GoldilocksExt3) (i' o' : SourceValue F),
      Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch)
          (gadgetState st) = some (e, gadgetState (chSampleExt st).state) ∧
      e.c0.val.toNat = (chSampleExt st).val.c0 ∧ e.c1.val.toNat = (chSampleExt st).val.c1 ∧
      e.c2.val.toNat = (chSampleExt st).val.c2 ∧
      r = .tuple [u64v (UInt64.ofNat (chSampleExt st).val.c0),
        u64v (UInt64.ofNat (chSampleExt st).val.c1), u64v (UInt64.ofNat (chSampleExt st).val.c2),
        i', o'] ∧
      StreamRel (chSampleExt st).state h' i' o' := by
  obtain ⟨e, s', hse, he0, he1, he2, -, -, -, hrel'⟩ :=
    chSampleExt_eq_sampleExtStrict (challengerRel_gadgetState hs) hok
  have hs' := eq_gadgetState hrel'
  subst hs'
  obtain ⟨ok0, ok1, ok2, hval, hst⟩ := chSampleExt_parts hok
  obtain ⟨cs, ob⟩ := ev.observe
  obtain ⟨m0, cs0, c0, i0, o0, m1, cs1, c1, i1, o1, m2, cs2, c2, i2, o2, e0, e1, e2, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Transcript::ch_sample_ext».obs ob
  obtain ⟨x0, -, -, j0, p0, -, -, -, hr0, hs0⟩ := ch_sample_field_eq_chSampleGl e0.erase hs ok0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr0
  obtain ⟨rfl, rfl, rfl⟩ := hr0
  obtain ⟨x1, -, -, j1, p1, -, -, -, hr1, hs1⟩ := ch_sample_field_eq_chSampleGl e1.erase hs0 ok1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
  obtain ⟨rfl, rfl, rfl⟩ := hr1
  obtain ⟨x2, -, -, j2, p2, -, -, -, hr2, hs2⟩ := ch_sample_field_eq_chSampleGl e2.erase hs1 ok2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr2
  obtain ⟨rfl, rfl, rfl⟩ := hr2
  subst hr hh
  refine ⟨x0.trans (x1.trans x2), e, _, _, hse, he0, he1, he2, ?_, hst ▸ hs2⟩
  rw [hval]

/-! ## Non-vacuity -/

/-- The empty challenger state is held by the empty stream. -/
theorem streamRel_empty (h : Heap F) :
    StreamRel ⟨.nil, .nil⟩ (h ++ [.construct IxVM.Refinement.byteStreamEnum "Nil" []])
      (.ptr (.enum IxVM.Refinement.byteStreamEnum) h.length)
      (.ptr (.enum IxVM.Refinement.byteStreamEnum) h.length) where
  validInput := trivial
  validOutput := trivial
  outputMod8 := rfl
  inputLt := by decide
  input := MultiStarkSource.Aggregate.Leaf.stream_nil_snoc h
  output := MultiStarkSource.Aggregate.Leaf.stream_nil_snoc h

#guard (chSampleGl ⟨.nil, .nil⟩).ok == 1
#guard (chSampleExt ⟨.nil, .nil⟩).ok == 1

end WireBridge
