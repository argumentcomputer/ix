import IxCCAiur.Compression.KzgPairingSpec
import Batteries.Tactic.OpenPrivate

/-! # The opening terms of an accepted packed-SHPLONK run, computed

`KzgPackedPure.verifyPacked` ends in the batched opening reduction `reducePcs`, whose deferred
pair is

  `a = [−κ]G + [z]W₂ + Σ [s_t]T_t − W₁`,  `b = −W₂`,

with `κ` the weighted constant and `(T_t, s_t)` the MSM terms of the weighing `weighPacks`, and
`z` the batching point sampled after `W₁`. `verifyPackedTerms` recomputes `(weighing, z)` from
the key, the proof and the claims by the same transcript steps as the verifier; it is an
ordinary computable function. `verifyPacked_terms_sound` states that on an accepted run the
deferred pair is exactly that combination of the key generator, `W₁`, `W₂` and the term points.
The statement is generic in the curve (`CurveParams`) and in the group model of its points.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ShplonkTerms

open KzgWire KzgPackedPure
open IxCCAiur.Compression.KzgPairingSpec

open private roundPacks_valid buildPcsRounds_valid weighPacks_valid
  g1TermListAllValid_of_validPoint pcsRoundsValid shplonkPacksValid g1TermsValidPoint
  from IxCCAiur.Compression.KzgPairingSpec

/-- The weighing and the batching point `z` of `reducePcs` on the same inputs. -/
def reducePcsTerms (c : CurveParams) (tr : KzgTranscript) (rounds : PcsRoundList)
    (extras : FList) (w1 : PackedWitness) (zeta : Nat) (maxLog : Nat) : WeighResult × Nat :=
  let tr1 := transcriptObserveBytes tr openDomainBytes
  let tr2 := transcriptObserveU64 tr1 (pcsRoundLen rounds)
  let tr3 := observeRounds c tr2 rounds zeta
  let rp := roundPacks tr3 rounds extras maxLog
  let tr4 := transcriptObserveBytes rp.transcript batchDomainBytes
  let sGamma := transcriptSampleFr c tr4
  let tr5 := transcriptObserveBytes sGamma.transcript w1.rawBytes
  let sZ := transcriptSampleFr c tr5
  (weighPacks c rp.packs sGamma.challenge sZ.challenge zeta 1 0 .nil, sZ.challenge)

/-- The weighing and the batching point of the opening reduction `verifyPacked` runs. -/
def verifyPackedTerms (c : CurveParams) (key : PackedKey) (proof : PackedProof)
    (claims : FListList) : WeighResult × Nat :=
  let bf := buildFrames c key proof
  let tr0 := observeKey key.seed key.circuits proof.active key.fixed
  let tr1 := transcriptObserveBytes tr0 proof.main.rawBytes
  let tr2 := transcriptObserveFields tr1 proof.logs
  let tr3 := transcriptObserveClaims tr2 claims
  let sBeta := transcriptSampleFr c tr3
  let tr4 := transcriptObserveField sBeta.transcript sBeta.challenge
  let sGamma := transcriptSampleFr c tr4
  let tr5 := transcriptObserveField sGamma.transcript sGamma.challenge
  let tr6 := transcriptObserveBytes tr5 proof.stage2.rawBytes
  let tr7 := transcriptObserveFields tr6 proof.accumulators
  let sAlpha := transcriptSampleFr c tr7
  let tr8 := transcriptObserveBytes sAlpha.transcript proof.quotient.rawBytes
  let sZeta := transcriptSampleFr c tr8
  let rounds := buildPcsRounds bf.frames proof.main proof.stage2 proof.quotient key.fixed
  reducePcsTerms c sZeta.transcript rounds proof.extras proof.w1 sZeta.challenge
    key.maxLog

private theorem reducePcs_terms_sound {c : CurveParams} {G : Type*} [AddCommGroup G]
    (M : G1GroupModel c G) (hvalid : ∀ P, g1ValidPoint c P = true → M.Valid P)
    (hfrPos : 0 < c.frMod) (hfrLt : c.frMod < 2 ^ 256)
    {tr : KzgTranscript} {rounds : PcsRoundList} {extras : FList}
    {w1 w2 : PackedWitness} {zeta : Nat} {generator : G1Point} {maxLog : Nat}
    (hrounds : pcsRoundsValid c rounds)
    (hgen : g1ValidPoint c generator = true)
    (hw1 : g1ValidPoint c w1.point = true)
    (hw2 : g1ValidPoint c w2.point = true)
    (h : (reducePcs c tr rounds extras w1 w2 zeta generator maxLog).ok = 1) :
    (reducePcsTerms c tr rounds extras w1 zeta maxLog).1.ok = 1 ∧
    M.toG (reducePcs c tr rounds extras w1 w2 zeta generator maxLog).a =
      (frNeg c.frMod (reducePcsTerms c tr rounds extras w1 zeta maxLog).1.constant %
          c.frMod) • M.toG generator +
        ((reducePcsTerms c tr rounds extras w1 zeta maxLog).2 % c.frMod) • M.toG w2.point +
        g1TermSum M (reducePcsTerms c tr rounds extras w1 zeta maxLog).1.terms -
        M.toG w1.point ∧
    M.toG (reducePcs c tr rounds extras w1 w2 zeta generator maxLog).b = -M.toG w2.point := by
  unfold reducePcs at h
  unfold reducePcs reducePcsTerms
  dsimp only at h ⊢
  set tr1 := transcriptObserveBytes tr openDomainBytes
  set tr2 := transcriptObserveU64 tr1 (pcsRoundLen rounds)
  set tr3 := observeRounds c tr2 rounds zeta
  set rp := roundPacks tr3 rounds extras maxLog
  by_cases hrp : (rp.ok == 0) = true
  · simp [hrp] at h
  simp only [hrp, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hrp1 : rp.ok = 1 := by
    have h01 : ∀ tr' rds' ex' ml', (roundPacks tr' rds' ex' ml').ok = 0 ∨
        (roundPacks tr' rds' ex' ml').ok = 1 := by
      intro tr' rds'; induction rds' generalizing tr' with
      | nil => intro ex' _; cases ex' <;> simp [roundPacks]
      | cons _ _ ih => intro ex' ml'; unfold roundPacks; dsimp only; split_ifs <;> simp
    rcases h01 tr3 rounds extras maxLog with h0 | h1
    · exfalso; exact hrp (by simp [rp, h0])
    · exact h1
  have hpacksV : shplonkPacksValid c rp.packs :=
    roundPacks_valid c tr3 rounds extras maxLog hrounds hrp1
  set tr4 := transcriptObserveBytes rp.transcript batchDomainBytes
  set sGamma := transcriptSampleFr c tr4
  set tr5 := transcriptObserveBytes sGamma.transcript w1.rawBytes
  set sZ := transcriptSampleFr c tr5
  set wg := weighPacks c rp.packs sGamma.challenge sZ.challenge zeta 1 0 .nil
  by_cases hwg : (wg.ok == 0) = true
  · simp [hwg] at h
  simp only [hwg, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hwg1 : wg.ok = 1 := by
    have h01 : ∀ pks' gm' zz' zt' pw' cn' tms',
        (weighPacks c pks' gm' zz' zt' pw' cn' tms').ok = 0 ∨
        (weighPacks c pks' gm' zz' zt' pw' cn' tms').ok = 1 := by
      intro pks'; induction pks' with
      | nil => intro _ _ _ _ _ _; exact Or.inr rfl
      | cons _ _ ih =>
        intro gm' zz' zt' pw' cn' tms'
        unfold weighPacks; dsimp only
        split_ifs
        · exact Or.inl rfl
        · exact ih _ _ _ _ _ _
    rcases h01 rp.packs sGamma.challenge sZ.challenge zeta 1 0 .nil with h0 | h1
    · exfalso; exact hwg (by simp [wg, h0])
    · exact h1
  have hwgTermsV : g1TermsValidPoint c wg.terms :=
    weighPacks_valid c rp.packs sGamma.challenge sZ.challenge zeta 1 0 .nil hpacksV trivial hwg1
  have hallTermsV : g1TermListAllValid M
      (.cons { point := generator, scalar := frNeg c.frMod wg.constant }
        (.cons { point := w2.point, scalar := sZ.challenge } wg.terms)) :=
    ⟨hvalid _ hgen, hvalid _ hw2, g1TermListAllValid_of_validPoint M hvalid hwgTermsV⟩
  obtain ⟨hmsmV, hmsmG⟩ := g1Msm_sound M hfrPos hfrLt hallTermsV
  have hnegW1V : M.Valid (g1Neg c w1.point) := M.valid_neg (hvalid _ hw1)
  refine ⟨hwg1, ?_, ?_⟩
  · rw [M.toG_add hmsmV hnegW1V, hmsmG, M.toG_neg (hvalid _ hw1)]
    simp only [g1TermSum]
    abel
  · exact M.toG_neg (hvalid _ hw2)

/-- **The deferred pair of an accepted `verifyPacked` run, with computed terms.** If
`verifyPacked` accepts, the weighing `wg` and the point `z` returned by `verifyPackedTerms`
satisfy `wg.ok = 1` and
`a = [−κ]G + [z]W₂ + Σ [s_t]T_t − W₁`, `b = −W₂` in the group model. -/
theorem verifyPacked_terms_sound {c : CurveParams} {G : Type*} [AddCommGroup G]
    (M : G1GroupModel c G) (hvalid : ∀ P, g1ValidPoint c P = true → M.Valid P)
    (hfrPos : 0 < c.frMod) (hfrLt : c.frMod < 2 ^ 256)
    {key : PackedKey} {proof : PackedProof} {claims : FListList}
    (h : (verifyPacked c key proof claims).ok = 1) :
    (verifyPackedTerms c key proof claims).1.ok = 1 ∧
    M.toG (verifyPacked c key proof claims).a =
      (frNeg c.frMod (verifyPackedTerms c key proof claims).1.constant % c.frMod) •
          M.toG key.generator +
        ((verifyPackedTerms c key proof claims).2 % c.frMod) • M.toG proof.w2.point +
        g1TermSum M (verifyPackedTerms c key proof claims).1.terms - M.toG proof.w1.point ∧
    M.toG (verifyPacked c key proof claims).b = -M.toG proof.w2.point := by
  have hkb := verifyPacked_key_binding_sound h
  obtain ⟨hseed1, _, hgenInf, hgen, hfix, hmain, hs2, hquot, hw1, hw2, _, _, _⟩ := hkb
  unfold verifyPacked at h
  unfold verifyPacked verifyPackedTerms
  dsimp only at h ⊢
  have hseedNe0 : (seedBindsPackedKey c key.seed key.circuits key.fixed == 0) = false := by
    rw [hseed1]; rfl
  have hptsOk : (!(key.generator.isInf == 0) || !g1ValidPoint c key.generator ||
      !fixedPointsValid c key.fixed ||
      !g1PointListValid c proof.main.points || !g1PointListValid c proof.stage2.points ||
      !g1PointListValid c proof.quotient.points || !g1ValidPoint c proof.w1.point ||
      !g1ValidPoint c proof.w2.point) = false := by
    simp [hgenInf, hgen, hfix, hmain, hs2, hquot, hw1, hw2]
  simp only [hseedNe0, hptsOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set bf := buildFrames c key proof
  by_cases hbf : (bf.ok == 0) = true; · simp [hbf] at h
  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set tr0 := observeKey key.seed key.circuits proof.active key.fixed
  set tr1 := transcriptObserveBytes tr0 proof.main.rawBytes
  set tr2 := transcriptObserveFields tr1 proof.logs
  set tr3 := transcriptObserveClaims tr2 claims
  set sBeta := transcriptSampleFr c tr3
  set tr4 := transcriptObserveField sBeta.transcript sBeta.challenge
  set sGamma := transcriptSampleFr c tr4
  set tr5 := transcriptObserveField sGamma.transcript sGamma.challenge
  set initial := claimsAccumulator c.frMod claims sBeta.challenge sGamma.challenge
  set tr6 := transcriptObserveBytes tr5 proof.stage2.rawBytes
  set tr7 := transcriptObserveFields tr6 proof.accumulators
  set sAlpha := transcriptSampleFr c tr7
  set tr8 := transcriptObserveBytes sAlpha.transcript proof.quotient.rawBytes
  set sZeta := transcriptSampleFr c tr8
  by_cases hzeta : (frIsZero sZeta.challenge == 1) = true; · simp [hzeta] at h
  simp only [hzeta, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set framesOk := verifyFrames c bf.frames
    sBeta.challenge sGamma.challenge sAlpha.challenge sZeta.challenge initial
  by_cases hfrOk : (framesOk == 0) = true; · simp [hfrOk] at h
  simp only [hfrOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hrounds := buildPcsRounds_valid bf.frames hmain hs2 hquot hfix
  exact reducePcs_terms_sound M hvalid hfrPos hfrLt hrounds hgen hw1 hw2 h

end IxCCAiur.Compression.ShplonkTerms
