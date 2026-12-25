import Ix.Cert.MultiStark.OuterZkChecks
import CryptixProofs.CertiFRI.P3.ZkKeyChecksCompact
import CryptixProofs.CertiFRI.P3.BitsDischarge

/-! # Soundness of the hiding outer STARK `ix verify` accepts (`Ix.Cert.MultiStark.OuterZkSound`)

The hiding counterpart of `OuterSound`: `ix verify` verifies a hiding outer proof natively via
`OuterCompact.outerAcceptsStrict true` (CertiFRI's `Profile.verifyCompactZkBytes` with
`rejectInactivePreprocessed := true`), so CertiFRI's random-oracle theorem about that verifier
applies to it directly. This module proves both live-`fixed` (`outerVerify_zk_sound`,
`outerVerify_zk_strict_sound`) and pinned-VK (`outerVerify_zk_sound_pinnedVk`,
`outerVerify_zk_strict_sound_pinnedVk`, matching `BatchVerifier.checkOuter`'s `fixed.isEmpty`
`LeanTiling2V1` path) soundness by composing with
`ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`,
together with `123.7`-bit and `123`-bit classical byte-ROM corollaries.

The statements in this module are about the outer system alone (the recursive verifier's circuit):
`OneShardStatementHoldsFieldPlainFixedBaseZk`. Downstream single-shared-oracle byte-ROM 3-stage
composition linking the outer circuit's execution to inner aggregation and IxVM lives in
`Ix.Cert.ProgramBridge.OuterTiling2Sound` and `IxCCAiur.Compression.Refine.EndToEnd.*` (see also
`docs/recursion-soundness.md`). The key bytes and fixed traces' content come from the Rust
shrinker (or offline-certified pinned outer VK), as `OuterChecks` describes. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.ZkKeyChecksSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3

/-- **The statement of a hiding outer key** `k` with system `sys` and fixed traces `T`: the
conclusion of CertiFRI's
`verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`. -/
def OuterZkSoundImported (P : Profile) (vkBytes : ByteArray) (k : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q)

/-- **Soundness of the hiding outer proofs `ix verify` accepts.** When the Lean verifier accepts a
hiding outer proof under the profile `P` of the named preset and the outer key passes the key
check on the fixed traces `T` from the Rust shrinker, then `P.verifyCompactZkBytes` accepts, the
key bytes decode to a hiding key `k` with system `sys`, and CertiFRI's statement holds of them
(`OuterZkSoundImported`): an adversary with at most `Q` queries makes, with probability at most
the stated bound, an accepted compact proof whose `OneShardStatementHoldsFieldPlainFixedBaseZk`
fails.

The statement here is about the outer system alone; end-to-end 3-stage composition with inner
aggregation and IxVM lives in `Ix.Cert.ProgramBridge.OuterTiling2Sound` and
`IxCCAiur.Compression.Refine.EndToEnd.*`. -/
theorem outerVerify_zk_sound {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P T k sys, outerProfile true profile = some P ∧ fixedTraceOfBytes fixed = some T ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      decodeZkKey key = some k ∧ k.toSystem = some sys ∧ OuterZkSoundImported P key k sys T := by
  obtain ⟨P, pre, T, hP, -, hT, hv, hchk⟩ := outerVerify_zk_checker h hk
  obtain ⟨k, sys, hd, hs, hsound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  exact ⟨P, T, k, sys, hP, hT, hv, hd, hs, hsound⟩

/-! ## Classical Bit-Level Corollaries (`123.7` bits and `123` bits in total byte-level work) -/

private theorem maxLogHeight_le_of_forall_zk {dims : List Cryptix.CertiFRI.Dimensions} {M : ℕ}
    (h : ∀ d ∈ dims, d.logHeight ≤ M) : Cryptix.CertiFRI.Merkle.maxLogHeight dims ≤ M := by
  induction dims with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    simp only [Cryptix.CertiFRI.Merkle.maxLogHeight, Nat.max_le]
    exact ⟨h d (by simp), ih fun x hx => h x (by simp [hx])⟩

/-- Under `fixedTraceOkZk sys T = true` over Goldilocks (`twoAdicity = 32`), the salted
fixed-trace Merkle tree has depth at most `32`, so `fixedRootQueriesZk starkModel sys T ≤ 2 ^ 34`. -/
theorem fixedRootQueriesZk_le_of_fixedTraceOkZk {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hT : fixedTraceOkZk sys T = true) :
    fixedRootQueriesZk starkModel sys T ≤ 2 ^ 34 := by
  have hdepth :
      Cryptix.CertiFRI.Merkle.maxLogHeight (Cryptix.CertiFRI.Merkle.dimsOf (fixedMatsZk starkModel sys T)).toList ≤
        32 := by
    refine maxLogHeight_le_of_forall_zk fun d hd => ?_
    simp only [Cryptix.CertiFRI.Merkle.dimsOf, List.mem_map] at hd
    obtain ⟨mat, hmat, rfl⟩ := hd
    simp only [fixedMatsZk, List.mem_filterMap, List.mem_range] at hmat
    obtain ⟨ci, -, hci⟩ := hmat
    cases hnone : (sys.preprocessedIndices.getD ci none).isNone
    · simp only [hnone, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hci
      subst hci
      have hsome : (sys.preprocessedIndices.getD ci none).isSome = true := by
        cases hopt : sys.preprocessedIndices.getD ci none <;> simp_all
      obtain ⟨-, -, hlog, hsz⟩ := fixedTraceOkZk_spec hT hsome
      simp only [fixedMatrixZk, fixedLog, hsz]
      have hta : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
      omega
    · simp only [hnone, ↓reduceIte, reduceCtorEq] at hci
  have hmono := TightBound.nodeFromQueries_mono hdepth
  have h32 := TightBound.nodeFromQueries_eq 32
  unfold fixedRootQueriesZk
  omega

/-- Every hiding outer profile has shard bound `P.bounds.shards = 1`. -/
theorem outerProfile_shards_eq_one {zk : Bool} {profile : String} {P : Profile}
    (hP : outerProfile zk profile = some P) : P.bounds.shards = 1 := by
  unfold outerProfile at hP
  split at hP <;> cases hP <;> rfl

/-- The explicit polynomial bound in `OuterZkSoundImported` equals CertiFRI's
`TightBound.cBoundE ((3 / 4 : ℝ) / 2 ^ 128) 1 NT N SQ Q`. -/
theorem outerZkBound_eq_cBoundE (NT N SQ Q : ℕ) :
    ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
      3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
      hybridLoss 12 (NT + N) (NT + Q) =
      TightBound.cBoundE ((3 / 4 : ℝ) / 2 ^ 128) 1 NT N SQ Q := by
  unfold TightBound.cBoundE
  rw [ByteLinkHybrid.hybridLoss_eq_cost 12 (NT + N) (NT + Q)]
  unfold ByteLinkHybrid.hybridQueries
  have h12 : (1 + 11 : ℕ) = 12 := rfl
  simp only [h12]

/-- **123.7-bit classical soundness statement of a hiding outer key** in total byte-level query
work `M₀ = (NT + Q) + (NT + N)` (same `verifyM` and experiment as `OuterZkSoundImported`). -/
def OuterZkSoundImportedBits (lam : ℝ) (P : Profile) (vkBytes : ByteArray) (k : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ lam

/-- Every strict outer profile has shard bound `P.bounds.shards = 1`. -/
theorem outerProfileStrict_shards_eq_one {zk : Bool} {profile : String} {P : Profile}
    (hP : outerProfileStrict zk profile = some P) : P.bounds.shards = 1 := by
  unfold outerProfileStrict outerProfile at hP
  split at hP <;> simp at hP <;> subst hP <;> rfl

/-- **Pinned-VK hiding key check + offline-certified fixed-trace root discharges CertiFRI's
`Profile.zkKeyChecksSingleImported`.** Given that the compact hiding key bytes pass the fast
structural check `outerZkKeyCheckPinnedVk` (the live path `BatchVerifier.checkOuter` executes
when verifying pinned `--stark-zk` `IXSTARK6` v3 proofs with `fixed.isEmpty`), and given fixed
traces `T` passing `fixedTraceOkZk sys T = true` whose salted commitment root matches
`k.key.preprocessedCommit` (`hRoot`, certified offline for the pinned VK), CertiFRI's bundled
hiding key checker `P.zkKeyChecksSingleImported pre key T false true` returns `true` for both
`outerProfile true` and `outerProfileStrict true`. -/
theorem zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk {profile : String} {key : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P pre, outerProfile true profile = some P ∧ outerHidingPreset profile = some pre ∧
      P.zkKeyChecksSingleImported pre key T false true = true := by
  obtain ⟨P, pre, k', sys', hP, hdec', hsys', hw, hrw, hmld, hck, hfix, -, hsysOk, hgate⟩ :=
    outerZkKeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hpre : outerHidingPreset profile = some pre := by
    have hfri : P.fri = pre.fri := by
      unfold ZkKeyChecks.sysOk at hsysOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsysOk
      exact hsysOk.1.1.1.1.1.1.1.1
    unfold outerProfile at hP
    split at hP <;> cases hP <;> cases pre <;>
      first | rfl | (exfalso; revert hfri; decide)
  refine ⟨P, pre, hP, hpre, ?_⟩
  unfold Profile.zkKeyChecksSingleImported ZkKeyChecks.keyOk
  have hT' : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true := hT
  simp only [hdec, hsys, hw, hrw, hmld, hck, hT', hfix, hRoot, hsysOk, hgate,
    decide_true, beq_self_eq_true, Bool.and_true]

/-- Changing `rejectInactivePreprocessed` leaves `Profile.zkKeyChecksSingleImported` unchanged
(`ZkKeyChecks.sysOk` and `ZkKeyChecks.gateOk` do not read `rejectInactivePreprocessed`). -/
theorem zkKeyChecksSingleImported_withRejectInactive (P : Profile) (pre : HidingPreset)
    (vkBytes : ByteArray) (T : FixedTrace Goldilocks) (balance plain reject : Bool) :
    ({ P with rejectInactivePreprocessed := reject } : Profile).zkKeyChecksSingleImported
        pre vkBytes T balance plain =
      P.zkKeyChecksSingleImported pre vkBytes T balance plain := rfl

/-- **Soundness of a pinned-VK hiding outer proof (`--stark-zk`, `IXSTARK6` v3 with
`fixed.isEmpty`)**: composes `outerAccepts true` + `outerZkKeyCheckPinnedVk` (the live path
`BatchVerifier.checkOuter` executes) with the offline-certified fixed-trace shape `hT` and salted
root equality `hRoot`, concluding `OuterZkSoundImported P key k sys T`. -/
theorem outerVerify_zk_sound_pinnedVk {profile : String} {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P, outerProfile true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImported P key k sys T := by
  obtain ⟨P, pre, hP, -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hv : P.verifyCompactZkBytes key claims proof = true := by
    unfold outerAccepts at h
    simpa [hP] using h
  obtain ⟨k', sys', hd', hs', hsound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  exact ⟨P, hP, hv, hsound⟩

/-- **Strict soundness of a pinned-VK hiding outer proof (`rejectInactivePreprocessed := true`)**:
same as `outerVerify_zk_sound_pinnedVk` under `outerAcceptsStrict true`. -/
theorem outerVerify_zk_strict_sound_pinnedVk {profile : String} {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAcceptsStrict true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P, outerProfileStrict true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImported P key k sys T := by
  obtain ⟨P0, pre, hP0, -, hchk0⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  let P : Profile := { P0 with rejectInactivePreprocessed := true }
  have hP : outerProfileStrict true profile = some P := by
    unfold outerProfileStrict
    simp [hP0, P]
  have hv : P.verifyCompactZkBytes key claims proof = true := by
    unfold outerAcceptsStrict at h
    simpa [hP] using h
  have hchk : P.zkKeyChecksSingleImported pre key T false true = true := by
    simpa [P, zkKeyChecksSingleImported_withRejectInactive] using hchk0
  obtain ⟨k', sys', hd', hs', hsound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  exact ⟨P, hP, hv, hsound⟩

/-- Shared `123.7`-bit reduction from CertiFRI's bundled `P.zkKeyChecksSingleImported`. -/
theorem outerZkSoundImportedBits_123_7_of_check {P : Profile} {pre : HidingPreset}
    {key : ByteArray} {T : FixedTrace Goldilocks}
    (hS1 : P.bounds.shards = 1)
    (hchk : P.zkKeyChecksSingleImported pre key T false true = true) :
    ∃ k sys, decodeZkKey key = some k ∧ k.toSystem = some sys ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T := by
  obtain ⟨k, sys, hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  obtain ⟨k', sys', hd', hs', hfacts, heq, verifyM, hcomp, hbound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  rw [hH.hdec] at hd'; cases hd'
  rw [hH.hks] at hs'; cases hs'
  have hNT : fixedRootQueriesZk starkModel sys T ≤ 2 ^ 34 :=
    fixedRootQueriesZk_le_of_fixedTraceOkZk hH.hT
  have hq : sys.fri.numQueries < 2 ^ 16 := by
    rw [(KeyChecksProfile.zkToSystem_params hH.hks).2.2]
    exact TightBound.numQueries_lt_of_wireOk hH.hw
  have hN48 :
      fixedRootQueriesZk starkModel sys T +
        (fixedRootQueriesZk starkModel sys T + ByteQueries.byteBatchQueries sys.fri.numQueries 1) ≤
        2 ^ 48 :=
    TightBound.two_nt_add_byteBatchQueries_le_pow48 hNT (by omega) hq
  have hSQ :
      shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤
        2 * (fixedRootQueriesZk starkModel sys T +
          (fixedRootQueriesZk starkModel sys T +
            ByteQueries.byteBatchQueries sys.fri.numQueries 1)) := by
    have h1 := TightBound.unpinnedSQ_le_two_mul sys P.bounds
      (fixedRootQueriesZk starkModel sys T) (by omega)
    simpa only [hS1, one_mul] using h1
  refine ⟨k, sys, hH.hdec, hH.hks, hfacts, heq, verifyM, hcomp, ?_⟩
  intro A adv Q hQ output
  have hb := hbound A adv Q hQ output
  rw [outerZkBound_eq_cBoundE] at hb
  exact TightBound.prob_le_of_min_le hb
    (TightBound.cBound_bits_123_7 (ε := (3 / 4 : ℝ) / 2 ^ 128) 1
      (fixedRootQueriesZk starkModel sys T)
      (ByteQueries.byteBatchQueries sys.fri.numQueries 1)
      (shardQueriesPrunedSponge sys P.bounds.toBounds 32) Q
      (by norm_num) (by norm_num) (by omega) hN48 hSQ)

/-- Weakening `OuterZkSoundImportedBits (123.7)` to the integer-power `123`-bit bound. -/
theorem outerZkSoundImportedBits_123_of_123_7 {P : Profile} {key : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T) :
    OuterZkSoundImportedBits (123 : ℝ) P key k sys T := by
  obtain ⟨hfacts, heq, verifyM, hcomp, hbound⟩ := h
  refine ⟨hfacts, heq, verifyM, hcomp, ?_⟩
  intro A adv Q hQ output
  refine (hbound A adv Q hQ output).trans ?_
  have hpow : (2 : ℝ) ^ (123 : ℝ) ≤ (2 : ℝ) ^ (123.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _) hpow

/-- **123.7-bit classical soundness of the hiding outer proofs `ix verify` accepts**
(`--stark-zk`, `v6-zk` compact verifier): in total byte-level query work `M₀ = (NT + Q) + (NT + N)`,
an adversary with at most `Q` oracle queries produces an accepted hiding compact proof violating
`OneShardStatementHoldsFieldPlainFixedBaseZk` with probability at most `M₀ / 2 ^ 123.7`.

As in `outerVerify_zk_sound`, this covers the outer recursive-verifier system; linking it to the
inner aggregate proof still rests on the recursive-composition heuristic, and no hiding property
is proved here for the shipped Rust prover. -/
theorem outerVerify_zk_sound_bits_123_7 {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P T k sys, outerProfile true profile = some P ∧ fixedTraceOfBytes fixed = some T ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      decodeZkKey key = some k ∧ k.toSystem = some sys ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T := by
  obtain ⟨P, _, T, hP, -, hT, hv, hchk⟩ := outerVerify_zk_checker h hk
  obtain ⟨k, sys, hdec, hks, hbits⟩ :=
    outerZkSoundImportedBits_123_7_of_check (outerProfile_shards_eq_one hP) hchk
  exact ⟨P, T, k, sys, hP, hT, hv, hdec, hks, hbits⟩

/-- **123-bit integer-power classical soundness of the hiding outer proofs `ix verify` accepts**
(`≤ M₀ / 2 ^ 123`, plus fixed-budget specializations `≤ 1 / 2 ^ 63` at `M₀ ≤ 2 ^ 60` and
`≤ 1 / 2 ^ 43` at `M₀ ≤ 2 ^ 80`). -/
theorem outerVerify_zk_sound_bits_123 {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P T k sys, outerProfile true profile = some P ∧ fixedTraceOfBytes fixed = some T ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      decodeZkKey key = some k ∧ k.toSystem = some sys ∧
      OuterZkSoundImportedBits (123 : ℝ) P key k sys T := by
  obtain ⟨P, T, k, sys, hP, hT, hv, hd, hs, hbits⟩ := outerVerify_zk_sound_bits_123_7 h hk
  exact ⟨P, T, k, sys, hP, hT, hv, hd, hs, outerZkSoundImportedBits_123_of_123_7 hbits⟩

/-- **123.7-bit classical soundness of pinned-VK `--stark-zk` outer proofs** (`IXSTARK6` v3 with
`fixed.isEmpty`, matching `BatchVerifier.checkOuter` via `outerZkKeyCheckPinnedVk`): given
offline-certified fixed-trace shape `hT` and salted commitment root `hRoot`, an adversary with at
most `Q` oracle queries produces an accepted hiding compact proof violating
`OneShardStatementHoldsFieldPlainFixedBaseZk` with probability at most `M₀ / 2 ^ 123.7`, where
`M₀ = (NT + Q) + (NT + N)`. -/
theorem outerVerify_zk_sound_pinnedVk_bits_123_7 {profile : String} {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P, outerProfile true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T := by
  obtain ⟨P, _, hP, -, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  have hv : P.verifyCompactZkBytes key claims proof = true := by
    unfold outerAccepts at h
    simpa [hP] using h
  obtain ⟨k', sys', hd', hs', hbits⟩ :=
    outerZkSoundImportedBits_123_7_of_check (outerProfile_shards_eq_one hP) hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  exact ⟨P, hP, hv, hbits⟩

/-- **123-bit integer-power classical soundness of pinned-VK `--stark-zk` outer proofs**
(`≤ M₀ / 2 ^ 123`, `outerAccepts true` + `outerZkKeyCheckPinnedVk` + offline `(hT, hRoot)`). -/
theorem outerVerify_zk_sound_pinnedVk_bits_123 {profile : String} {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P, outerProfile true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImportedBits (123 : ℝ) P key k sys T := by
  obtain ⟨P, hP, hv, hbits⟩ := outerVerify_zk_sound_pinnedVk_bits_123_7 h hk hdec hsys hT hRoot
  exact ⟨P, hP, hv, outerZkSoundImportedBits_123_of_123_7 hbits⟩

/-- **123.7-bit strict classical soundness of pinned-VK `--stark-zk` outer proofs**
(`outerAcceptsStrict true`, setting `rejectInactivePreprocessed := true`). -/
theorem outerVerify_zk_strict_sound_pinnedVk_bits_123_7 {profile : String}
    {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAcceptsStrict true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P, outerProfileStrict true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T := by
  obtain ⟨P0, pre, hP0, -, hchk0⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hk hdec hsys hT hRoot
  let P : Profile := { P0 with rejectInactivePreprocessed := true }
  have hP : outerProfileStrict true profile = some P := by
    unfold outerProfileStrict
    simp [hP0, P]
  have hv : P.verifyCompactZkBytes key claims proof = true := by
    unfold outerAcceptsStrict at h
    simpa [hP] using h
  have hchk : P.zkKeyChecksSingleImported pre key T false true = true := by
    simpa [P, zkKeyChecksSingleImported_withRejectInactive] using hchk0
  obtain ⟨k', sys', hd', hs', hbits⟩ :=
    outerZkSoundImportedBits_123_7_of_check (outerProfileStrict_shards_eq_one hP) hchk
  rw [hdec] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  exact ⟨P, hP, hv, hbits⟩

/-- **123-bit integer-power strict classical soundness of pinned-VK `--stark-zk` outer proofs**
(`outerAcceptsStrict true`, setting `rejectInactivePreprocessed := true`). -/
theorem outerVerify_zk_strict_sound_pinnedVk_bits_123 {profile : String}
    {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAcceptsStrict true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ P, outerProfileStrict true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImportedBits (123 : ℝ) P key k sys T := by
  obtain ⟨P, hP, hv, hbits⟩ :=
    outerVerify_zk_strict_sound_pinnedVk_bits_123_7 h hk hdec hsys hT hRoot
  exact ⟨P, hP, hv, outerZkSoundImportedBits_123_of_123_7 hbits⟩

/-- Fixed-budget specialization of `outerVerify_zk_sound_bits_123` (`M₀ ≤ 2 ^ k → p ≤ 1 / 2 ^ (123 - k)`). -/
theorem outerZk_budget_of_bits_123 {p M₀ : ℝ} {k : ℕ}
    (hp : p ≤ M₀ / (2 : ℝ) ^ (123 : ℝ)) (hk : k ≤ 123) (hM : M₀ ≤ (2 : ℝ) ^ k) :
    p ≤ 1 / (2 : ℝ) ^ (123 - k) := by
  have h123 : (2 : ℝ) ^ (123 : ℝ) = (2 : ℝ) ^ (123 : ℕ) := by norm_num
  rw [h123] at hp
  exact hp.trans (TightBound.div_two_pow_le_of_le hk hM)

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.MultiStark.OuterCompact.zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_sound_pinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_strict_sound_pinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_sound_bits_123_7

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_sound_bits_123

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_strict_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_strict_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_strict_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.MultiStark.OuterCompact.outerZk_budget_of_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZk_budget_of_bits_123

end Ix.Cert.MultiStark.OuterCompact
