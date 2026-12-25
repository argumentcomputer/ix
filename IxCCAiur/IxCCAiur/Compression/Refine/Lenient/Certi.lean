import IxCCAiur.Compression.Refine.Lenient.Mono
import IxCCAiur.Compression.CompressWrapCoreSpec

/-! # The lenient sampler at CertiFRI's rejection fuel is CertiFRI's sampler (`Refine.Lenient`)

CertiFRI samples a base element with `sampleBaseWith hash fuel`, at `fuel = rejectionFuel = 256`
(`sampleBase`), and an extension element with three of them (`sampleExt3?`). For a coupled
challenger state (`CompressWrapSpec.ChallengerRel`):

* `chSampleGlF_eq_sampleBaseWith`: whenever `chSampleGlF k` accepts and `k ≤ fuel`,
  `sampleBaseWith fuel` returns the same element and a coupled state;
* `chSampleGlF_of_sampleBaseWith`: whenever `sampleBaseWith fuel` returns an element,
  `chSampleGlF fuel` accepts;
* `chSampleGlF_rejectionFuel_iff`, `chSampleExtF_rejectionFuel_iff`: at `rejectionFuel` the
  lenient sampler accepts exactly when CertiFRI's does, that is when fewer than `256` words in a
  row are rejected;
* `chSampleExtF_eq_sampleExtStrict`: the extension sampler at any fuel `k ≤ 256`, the analogue of
  `CompressWrapSpec.chSampleExt_eq_sampleExtStrict` (fuel `64`). -/

set_option autoImplicit false

namespace Refine.Lenient

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI.P3.ChallengerState (rejectionFuel sampleBaseWith sampleBase sampleExt3?)

/-- CertiFRI's base sampler accepts whenever the lenient one does with no more fuel. -/
theorem chSampleGlF_eq_sampleBaseWith {k fuel : Nat} {st : ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hk : k ≤ fuel) (hrel : ChallengerRel st s)
    (hok : (chSampleGlF k st).ok = 1) :
    ∃ (a : Cryptix.CertiFRI.P3.Goldilocks) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      sampleBaseWith (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) fuel s = some (a, s') ∧
      ValidU64Bytes (chSampleGlF k st).raw ∧
      (chSampleGlF k st).val = u64BytesToNat (chSampleGlF k st).raw ∧
      (chSampleGlF k st).val < glPrime ∧
      a.val.toNat = (chSampleGlF k st).val ∧
      ChallengerRel (chSampleGlF k st).state s' :=
  chSampleGlFuel_eq_sampleBaseStrict k fuel hk hrel hok

/-- The lenient base sampler accepts whenever CertiFRI's does with the same fuel. -/
theorem chSampleGlF_of_sampleBaseWith : ∀ (fuel : Nat) {st : ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} {a : Cryptix.CertiFRI.P3.Goldilocks}
    {s' : Cryptix.CertiFRI.P3.ChallengerState}, ChallengerRel st s →
    sampleBaseWith (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) fuel s = some (a, s') →
    (chSampleGlF fuel st).ok = 1
  | 0, _, _, _, _, _, hs => by simp [sampleBaseWith] at hs
  | fuel + 1, st, s, a, s', hrel, hs => by
    obtain ⟨hvW, hwEq, hrel'⟩ := chSample8_eq_sampleWord hrel
    have hlt64 : u64BytesToNat (chSample8 st).word < 2 ^ 64 := u64BytesToNat_lt _ hvW
    have hp3_toNat :
        (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s).1.toNat =
          u64BytesToNat (chSample8 st).word := by
      rw [← hwEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    unfold sampleBaseWith at hs
    simp only [hrel.notExhausted, Bool.false_eq_true, ↓reduceIte] at hs
    unfold chSampleGlF chSampleGlFuel
    by_cases hltP : glLtPBytes (chSample8 st).word = 1
    · simp only [hltP, beq_self_eq_true, ↓reduceIte]
    · have hbf : (glLtPBytes (chSample8 st).word == 1) = false := beq_false_of_ne hltP
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hgeP : ¬ u64BytesToNat (chSample8 st).word < glPrime :=
        fun h => hltP ((glLtPBytes_eq_one_iff hvW).mpr h)
      have hgeU64 : ¬ (Cryptix.CertiFRI.P3.ChallengerState.sampleWord
          (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s).1 < (18446744069414584321 : UInt64) := by
        rw [UInt64.lt_iff_toNat_lt, hp3_toNat]
        exact hgeP
      have hofCan :
          Cryptix.CertiFRI.P3.Goldilocks.ofCanonical?
            (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s).1 =
          none := by
        unfold Cryptix.CertiFRI.P3.Goldilocks.ofCanonical?
        rw [dite_eq_right hgeU64]
      rw [hofCan] at hs
      exact chSampleGlF_of_sampleBaseWith fuel hrel' hs

/-- **At CertiFRI's rejection fuel the lenient base sampler accepts exactly when CertiFRI's
`sampleBase` does.** -/
theorem chSampleGlF_rejectionFuel_iff {st : ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) :
    (chSampleGlF rejectionFuel st).ok = 1 ↔
      ∃ (a : Cryptix.CertiFRI.P3.Goldilocks) (s' : Cryptix.CertiFRI.P3.ChallengerState),
        sampleBase (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s = some (a, s') := by
  constructor
  · intro hok
    obtain ⟨a, s', h, -⟩ := chSampleGlF_eq_sampleBaseWith (Nat.le_refl _) hrel hok
    exact ⟨a, s', h⟩
  · rintro ⟨a, s', h⟩
    exact chSampleGlF_of_sampleBaseWith rejectionFuel hrel h

/-- The lenient extension sampler, when it accepts, is three accepted base samples. -/
theorem chSampleExtF_ok {k : Nat} {st : ChallengerState} (hok : (chSampleExtF k st).ok = 1) :
    (chSampleGlF k st).ok = 1 ∧ (chSampleGlF k (chSampleGlF k st).state).ok = 1 ∧
      (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).ok = 1 ∧
      chSampleExtF k st =
        { ok := 1
          r0 := (chSampleGlF k st).raw
          r1 := (chSampleGlF k (chSampleGlF k st).state).raw
          r2 := (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).raw
          val := ⟨(chSampleGlF k st).val, (chSampleGlF k (chSampleGlF k st).state).val,
            (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).val⟩
          state := (chSampleGlF k (chSampleGlF k (chSampleGlF k st).state).state).state } := by
  have o0 := chSampleGlF_ok01 k st
  unfold chSampleExtF at hok ⊢
  dsimp only at hok ⊢
  generalize chSampleGlF k st = s0 at hok o0 ⊢
  have o1 := chSampleGlF_ok01 k s0.state
  generalize chSampleGlF k s0.state = s1 at hok o1 ⊢
  have o2 := chSampleGlF_ok01 k s1.state
  generalize chSampleGlF k s1.state = s2 at hok o2 ⊢
  rcases o0 with e0 | e0 <;> rcases o1 with e1 | e1 <;> rcases o2 with e2 | e2 <;>
    simp [e0, e1, e2] at hok ⊢

/-- **The lenient extension sampler at any fuel `k ≤ 256` is CertiFRI's `sampleExt3?`** when it
accepts. -/
theorem chSampleExtF_eq_sampleExtStrict {k : Nat} {st : ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hk : k ≤ rejectionFuel) (hrel : ChallengerRel st s)
    (hok : (chSampleExtF k st).ok = 1) :
    ∃ (e : Cryptix.CertiFRI.P3.GoldilocksExt3) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      sampleExt3? (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s = some (e, s') ∧
      e.c0.val.toNat = (chSampleExtF k st).val.c0 ∧
      e.c1.val.toNat = (chSampleExtF k st).val.c1 ∧
      e.c2.val.toNat = (chSampleExtF k st).val.c2 ∧
      (chSampleExtF k st).val.c0 < glPrime ∧
      (chSampleExtF k st).val.c1 < glPrime ∧
      (chSampleExtF k st).val.c2 < glPrime ∧
      ChallengerRel (chSampleExtF k st).state s' := by
  obtain ⟨h0, h1, h2, heq⟩ := chSampleExtF_ok hok
  rw [heq]
  obtain ⟨a0, st1, he0, _, _, hlt0, hv0, hrel1⟩ := chSampleGlF_eq_sampleBaseWith hk hrel h0
  obtain ⟨a1, st2, he1, _, _, hlt1, hv1, hrel2⟩ := chSampleGlF_eq_sampleBaseWith hk hrel1 h1
  obtain ⟨a2, st3, he2, _, _, hlt2, hv2, hrel3⟩ := chSampleGlF_eq_sampleBaseWith hk hrel2 h2
  refine ⟨⟨a0, a1, a2⟩, st3, ?_, hv0, hv1, hv2, hlt0, hlt1, hlt2, hrel3⟩
  unfold sampleExt3? sampleBase
  simp only [he0, he1, he2]

/-- **At CertiFRI's rejection fuel the lenient extension sampler accepts exactly when CertiFRI's
`sampleExt3?` does**: when each of the three coordinates rejects fewer than `256` words. -/
theorem chSampleExtF_rejectionFuel_iff {st : ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) :
    (chSampleExtF rejectionFuel st).ok = 1 ↔
      (sampleExt3? (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s).isSome := by
  constructor
  · intro hok
    obtain ⟨e, s', h, -⟩ := chSampleExtF_eq_sampleExtStrict (Nat.le_refl _) hrel hok
    rw [h]; rfl
  · intro hs
    unfold sampleExt3? at hs
    cases hb0 : sampleBase (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s with
    | none => simp [hb0] at hs
    | some p0 =>
      obtain ⟨c0, s1⟩ := p0
      cases hb1 : sampleBase (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s1 with
      | none => simp [hb0, hb1] at hs
      | some p1 =>
        obtain ⟨c1, s2⟩ := p1
        cases hb2 : sampleBase (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s2 with
        | none => simp [hb0, hb1, hb2] at hs
        | some p2 =>
          obtain ⟨c2, s3⟩ := p2
          have g0 : (chSampleGlF rejectionFuel st).ok = 1 :=
            chSampleGlF_of_sampleBaseWith rejectionFuel hrel hb0
          obtain ⟨a0, t1, e0, -, -, -, -, r1⟩ := chSampleGlF_eq_sampleBaseWith (Nat.le_refl _) hrel g0
          rw [show sampleBase (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s =
            sampleBaseWith (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) rejectionFuel s from rfl,
            e0] at hb0
          cases hb0
          have g1 : (chSampleGlF rejectionFuel (chSampleGlF rejectionFuel st).state).ok = 1 :=
            chSampleGlF_of_sampleBaseWith rejectionFuel r1 hb1
          obtain ⟨a1, t2, e1, -, -, -, -, r2⟩ := chSampleGlF_eq_sampleBaseWith (Nat.le_refl _) r1 g1
          rw [show sampleBase (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) s1 =
            sampleBaseWith (Cryptix.CertiFRI.P3.blake3Transcript .v6Batch) rejectionFuel s1 from rfl,
            e1] at hb1
          cases hb1
          have g2 : (chSampleGlF rejectionFuel
              (chSampleGlF rejectionFuel (chSampleGlF rejectionFuel st).state).state).ok = 1 :=
            chSampleGlF_of_sampleBaseWith rejectionFuel r2 hb2
          unfold chSampleExtF
          simp only [g0, g1, g2, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]

end Refine.Lenient
