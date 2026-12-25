import Ix.Cert.MultiStark.OuterChecks
import CryptixProofs.CertiFRI.P3.KeyChecksCompactSingle

/-! # Soundness of the outer STARK `ix verify` accepts (`Ix.Cert.MultiStark.OuterSound`)

`ix verify` verifies the outer (`IXSTARK6`) proof natively via `OuterCompact.outerAcceptsStrict`
(CertiFRI's `Profile.verifyCompactSingleBytes` with `rejectInactivePreprocessed := true`) on the
outer key, the claim, and the compact proof bytes. The random-oracle theorems of CertiFRI about
that verifier therefore apply to it directly. This file composes `OuterCompact.outerVerify_hypotheses`
(and the strict factorization `outerAcceptsStrict_eq_and_fixedActiveOk`) with CertiFRI's checked
compact theorems
(`KeyChecked.verifyCompactSingleBytes_soundness_ep1{Balanced,UltraZk,Fast}_checked_plain_field_base_tight`
and the `noFixed` forms), so that `outerVerify_sound` and `outerVerify_strict_sound` run from
"the Lean outer verifier and the outer key check accepted" to the field-balance base statement of
the outer system with the bound `tightBound 1 N_T N SQ Q W`.

What the statements in this module are about: the outer system alone (the circuit of the recursive
verifier program). `OneShardStatementHoldsFieldPlainBase` says that the outer trace satisfies that
circuit; downstream single-shared-oracle byte-ROM 3-stage composition linking the outer circuit's
execution to inner aggregation and IxVM lives in `Ix.Cert.ProgramBridge.OuterTiling2Sound` and
`IxCCAiur.Compression.Refine.EndToEnd.*` (see also `docs/recursion-soundness.md`). The key bytes and the
fixed traces' content come from the Rust shrinker and the claim's header words from the outer
program, as `OuterChecks` describes. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound

/-- **The tight statement of an outer key with fixed traces** `T`: the conclusion of CertiFRI's
`verifyCompactSingleBytes_soundness_ep1X_checked_plain_field_base_tight` for the key `k` with
system `sys` that `vkBytes` decodes to. -/
def OuterSoundImported (P : Profile) (vkBytes : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W

/-- **The tight statement of an outer key without fixed traces**: the conclusion of CertiFRI's
`verifyCompactSingleBytes_soundness_ep1X_noFixed_checked_plain_field_base_tight` for the key `k`
with system `sys`. -/
def OuterSoundNoFixed (P : Profile) (vkBytes : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) : Prop :=
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W)

/-- The preset of an outer FRI preset is one CertiFRI proves the compact theorems at. -/
theorem outerPreset_cases {profile : String} {pre : Preset}
    (h : outerPreset profile = some pre) :
    pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast ∨
      pre = .balancedLb5 ∨ pre = .ultraZkLb5 ∨ pre = .fastLb5 := by
  unfold outerPreset at h
  split at h <;> cases h <;> simp

/-- CertiFRI's checked compact theorem for an imported key, at every outer preset. -/
theorem outerSoundImported_of_check {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks}
    (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast ∨
      pre = .balancedLb5 ∨ pre = .ultraZkLb5 ∨ pre = .fastLb5)
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      OuterSoundImported P vkBytes k sys T := by
  rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight
      hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight
      hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1BalancedLb5_checked_plain_field_base_tight
      hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZkLb5_checked_plain_field_base_tight
      hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1FastLb5_checked_plain_field_base_tight
      hchk

/-- CertiFRI's checked compact theorem for a key without fixed traces, at every outer preset. -/
theorem outerSoundNoFixed_of_check {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key}
    (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast ∨
      pre = .balancedLb5 ∨ pre = .ultraZkLb5 ∨ pre = .fastLb5)
    (hdec : decodeKey vkBytes = some k) (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧ OuterSoundNoFixed P vkBytes k sys := by
  rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1BalancedLb5_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZkLb5_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1FastLb5_noFixed_checked_plain_field_base_tight
      hdec hchk

/-- **Soundness of the transparent outer proofs `ix verify` accepts.** When the Lean outer
verifier accepts the proof bytes for the outer key and claim under the profile `P` of the named
preset (`outerAccepts`) and the outer key passes the key check on the fixed traces from the Rust
shrinker (`outerKeyCheck`), then `P.verifyCompactSingleBytes` accepts, the key bytes decode to a
key `k` with system `sys` without stage-1 pinning, and either (fixed traces `T`) or (none)
CertiFRI's tight random-oracle statement holds of them: an adversary with at most `Q` queries and
transcript load at most `W` produces, with probability at most `tightBound 1 N_T N SQ Q W`, an
accepted compact proof whose outer statement `OneShardStatementHoldsFieldPlainBase` fails.

The statement is about the outer system (the recursive verifier's circuit). What the accepted
outer proof says about the inner aggregate proof is the in-circuit verification it encodes, which
only the recursive-composition heuristic covers. -/
theorem outerVerify_sound {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P, outerProfile false profile = some P ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey key = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P key k sys T) ∨
        (∃ k sys, decodeKey key = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P key k sys)) := by
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_hypotheses h hk
  have hcases := outerPreset_cases hpre
  refine ⟨P, hP, hv, ?_⟩
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hs⟩ := outerSoundNoFixed_of_check hcases hd hnf
    exact Or.inr ⟨k, sys, hd, hks, hs⟩
  · obtain ⟨k', sys, hd', hks, hs⟩ := outerSoundImported_of_check hcases himp
    exact Or.inl ⟨T, k', sys, hT, hd', hks, hs⟩

/-! ## Strict (`rejectInactivePreprocessed := true`) outer factorization & soundness -/

/-- **Oracle-independent preprocessed-circuit activation check (`Admissible.fixedActiveOk`)**
for a transparent compact single proof: decodes `vkBytes` to `(key, sys)` and `compactBytes` to
`p`, and checks that every circuit with a preprocessed table is marked active in `p.active`.
This check is independent of both `claimsBytes` and the random oracle `G`, and is the exact
byte-level delta between `outerAccepts false` (`rejectInactivePreprocessed = false`) and
`outerAcceptsStrict false` (`rejectInactivePreprocessed = true`). -/
def outerFixedActiveOk (vkBytes compactBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    match key.toSystem, decodeCompactV6 key.compactShape compactBytes with
    | some sys, some p => Admissible.fixedActiveOk sys (oneShardBatch #[] p).preamble
    | _, _ => false

/-- Enabling `rejectInactivePreprocessed := true` on any profile `P` multiplies
`Profile.preambleChecks` by `Admissible.fixedActiveOk sys b.preamble`. -/
theorem preambleChecks_rejectInactive_eq (P : Profile) (sys : System Goldilocks Digest) (b : Batch) :
    ({ P with rejectInactivePreprocessed := true }).preambleChecks sys b =
      (P.preambleChecks sys b && Admissible.fixedActiveOk sys b.preamble) := by
  cases P with
  | mk fri bounds listSize zk rej pin stmt =>
    unfold Profile.preambleChecks Profile.powWitnessesCanonical
    dsimp only
    cases Admissible.batchCoveredOk bounds b <;>
      cases rej <;>
      cases Admissible.fixedActiveOk sys b.preamble <;>
      simp

/-- Exact oracle-parametric factorization: setting `rejectInactivePreprocessed := true` on any
profile `P` is byte-for-byte equivalent to running `P.verifyCompactSingleBytesOf G` conjoined
with the oracle-free check `outerFixedActiveOk vkBytes compactBytes`. -/
theorem verifyCompactSingleBytesOf_strict_eq_and_fixedActiveOk
    (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    ({ P with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
        vkBytes claimsBytes compactBytes =
      (P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes &&
        outerFixedActiveOk vkBytes compactBytes) := by
  unfold Profile.verifyCompactSingleBytesOf outerFixedActiveOk
  cases P with
  | mk fri bounds listSize zk rej pin stmt =>
    cases zk <;> cases pin
    · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      cases hdec : decodeKey vkBytes with
      | none => rfl
      | some key =>
        dsimp only
        cases hsys : key.toSystem with
        | none => simp
        | some sys =>
          dsimp only
          by_cases hfri : sys.fri = fri
          · simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte]
            cases hcl : decodeClaims claimsBytes with
            | none => rfl
            | some claims =>
              cases hp : decodeCompactV6 key.compactShape compactBytes with
              | none => simp
              | some p =>
                dsimp only
                let P0 : Profile := ⟨fri, bounds, listSize, false, rej, false, stmt⟩
                have hpre := preambleChecks_rejectInactive_eq P0 sys (oneShardBatch claims p)
                have hact : Admissible.fixedActiveOk sys (oneShardBatch claims p).preamble =
                    Admissible.fixedActiveOk sys (oneShardBatch #[] p).preamble := by
                  simp [Admissible.fixedActiveOk, oneShardBatch]
                have hvs :
                    ({ P0 with rejectInactivePreprocessed := true }).verifySingleOf
                        G (v6SingleInit key) sys claims p =
                      P0.verifySingleOf G (v6SingleInit key) sys claims p := by
                  unfold Profile.verifySingleOf Profile.multiArity; rfl
                have hsc :
                    ({ P0 with rejectInactivePreprocessed := true }).singleCheckOf
                        G key sys claims p =
                      (P0.singleCheckOf G key sys claims p &&
                        Admissible.fixedActiveOk sys (oneShardBatch #[] p).preamble) := by
                  unfold Profile.singleCheckOf
                  rw [hpre, hact, hvs]
                  cases P0.preambleChecks sys (oneShardBatch claims p) <;>
                    cases Admissible.fixedActiveOk sys (oneShardBatch #[] p).preamble <;>
                    cases P0.verifySingleOf G (v6SingleInit key) sys claims p <;> rfl
                have hstmt :
                    ({ P0 with rejectInactivePreprocessed := true }).statementAdmitted
                        sys claims #[] =
                      P0.statementAdmitted sys claims #[] := rfl
                change (({ P0 with rejectInactivePreprocessed := true }).singleCheckOf
                    G key sys claims p &&
                    ({ P0 with rejectInactivePreprocessed := true }).statementAdmitted
                    sys claims #[]) =
                  (P0.singleCheckOf G key sys claims p && P0.statementAdmitted sys claims #[] &&
                    Admissible.fixedActiveOk sys (oneShardBatch #[] p).preamble)
                rw [hsc, hstmt]
                cases P0.singleCheckOf G key sys claims p <;>
                  cases P0.statementAdmitted sys claims #[] <;>
                  cases Admissible.fixedActiveOk sys (oneShardBatch #[] p).preamble <;> rfl
          · simp [hfri]
    · simp
    · simp
    · simp

/-- Shipped `keyedDigest` specialization of `verifyCompactSingleBytesOf_strict_eq_and_fixedActiveOk`. -/
theorem verifyCompactSingleBytes_strict_eq_and_fixedActiveOk
    (P : Profile) (vkBytes claimsBytes compactBytes : ByteArray) :
    ({ P with rejectInactivePreprocessed := true }).verifyCompactSingleBytes
        vkBytes claimsBytes compactBytes =
      (P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes &&
        outerFixedActiveOk vkBytes compactBytes) := by
  rw [← Profile.verifyCompactSingleBytesOf_keyedDigest,
    ← Profile.verifyCompactSingleBytesOf_keyedDigest]
  exact verifyCompactSingleBytesOf_strict_eq_and_fixedActiveOk P keyedDigest
    vkBytes claimsBytes compactBytes

/-- Exact factorization of `outerAcceptsStrict false`: strict outer acceptance is literally
`outerAccepts false` conjoined with `outerFixedActiveOk`. -/
theorem outerAcceptsStrict_eq_and_fixedActiveOk
    (profile : String) (key claims proof : ByteArray) :
    outerAcceptsStrict false profile key claims proof =
      (outerAccepts false profile key claims proof && outerFixedActiveOk key proof) := by
  unfold outerAcceptsStrict outerAccepts outerProfileStrict
  cases hP : outerProfile false profile with
  | none => rfl
  | some P =>
    simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
    exact verifyCompactSingleBytes_strict_eq_and_fixedActiveOk P key claims proof

/-- CertiFRI's one-shard no-fixed key checker does not read `P.rejectInactivePreprocessed`. -/
theorem keyChecksOneShardNoFixed_rejectInactive (P : Profile) (b : Bool) (pre : Preset) (k : Key)
    (plain : Bool) :
    ({ P with rejectInactivePreprocessed := b }).keyChecksOneShardNoFixed pre k plain =
      P.keyChecksOneShardNoFixed pre k plain := by
  unfold Profile.keyChecksOneShardNoFixed KeyChecks.oneShardSysOk KeyChecks.oneShardGateOk
  cases k.toSystem <;> cases pre <;> rfl

/-- CertiFRI's one-shard imported key checker does not read `P.rejectInactivePreprocessed`. -/
theorem keyChecksOneShardImported_rejectInactive (P : Profile) (b : Bool) (pre : Preset)
    (vkBytes : ByteArray) (T : FixedTrace Goldilocks) (balance plain : Bool) :
    ({ P with rejectInactivePreprocessed := b }).keyChecksOneShardImported pre vkBytes T balance plain =
      P.keyChecksOneShardImported pre vkBytes T balance plain := by
  unfold Profile.keyChecksOneShardImported KeyChecks.oneShardSysOk KeyChecks.oneShardGateOk
  cases decodeKey vkBytes with
  | none => rfl
  | some k => cases k.toSystem <;> cases pre <;> rfl

/-- **Strict outer verifier hypotheses**: `outerAcceptsStrict false profile` together with
`outerKeyCheck false profile` yields `outerProfileStrict false profile = some P` (with
`P.rejectInactivePreprocessed = true`) and CertiFRI's checked one-shard key hypotheses on `P`. -/
theorem outerVerify_strict_hypotheses {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAcceptsStrict false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P pre k, outerProfileStrict false profile = some P ∧ outerPreset profile = some pre ∧
      decodeKey key = some k ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      (P.keyChecksOneShardNoFixed pre k true = true ∨
        ∃ T, fixedTraceOfBytes fixed = some T ∧
          P.keyChecksOneShardImported pre key T false true = true) := by
  have hacc : outerAccepts false profile key claims proof = true := by
    rw [outerAcceptsStrict_eq_and_fixedActiveOk, Bool.and_eq_true] at h
    exact h.1
  obtain ⟨P0, pre, k, hP0, hpre, hd, -, hcase⟩ := outerVerify_hypotheses hacc hk
  refine ⟨{ P0 with rejectInactivePreprocessed := true }, pre, k, ?_, hpre, hd, ?_, ?_⟩
  · simp [outerProfileStrict, hP0]
  · unfold outerAcceptsStrict outerProfileStrict at h
    simpa [hP0] using h
  · rcases hcase with hnf | ⟨T, hT, himp⟩
    · exact Or.inl (by rw [keyChecksOneShardNoFixed_rejectInactive]; exact hnf)
    · exact Or.inr ⟨T, hT, by rw [keyChecksOneShardImported_rejectInactive]; exact himp⟩

/-- **Tight soundness of strict transparent outer acceptance (`outerAcceptsStrict false`)**:
when `outerAcceptsStrict false profile` accepts and `outerKeyCheck false profile` holds on the
fixed traces, `OuterSoundImported` or `OuterSoundNoFixed` holds under `outerProfileStrict false`
(whose `rejectInactivePreprocessed = true` enforces `Admissible.fixedActiveOk` on accepted proofs). -/
theorem outerVerify_strict_sound {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAcceptsStrict false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P, outerProfileStrict false profile = some P ∧
      P.verifyCompactSingleBytes key claims proof = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey key = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P key k sys T) ∨
        (∃ k sys, decodeKey key = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P key k sys)) := by
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_strict_hypotheses h hk
  have hcases := outerPreset_cases hpre
  refine ⟨P, hP, hv, ?_⟩
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hs⟩ := outerSoundNoFixed_of_check hcases hd hnf
    exact Or.inr ⟨k, sys, hd, hks, hs⟩
  · obtain ⟨k', sys, hd', hks, hs⟩ := outerSoundImported_of_check hcases himp
    exact Or.inl ⟨T, k', sys, hT, hd', hks, hs⟩

end Ix.Cert.MultiStark.OuterCompact
