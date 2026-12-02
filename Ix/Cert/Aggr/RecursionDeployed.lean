import Ix.Cert.Aggr.RecursionIx
import CertiFriProofs.P3.VerifyBytesPinnedBaseImported
import CertiFriProofs.P3.FixedKeygenEq
import Ix.Cert.MultiStark.ConsumerChecks

/-! # Soundness of Ix aggregation on the deployed key bytes (`Ix.Cert.Aggr.RecursionDeployed`)

`Ix.Cert.Aggr.RecursionIx.ix_aggregation_sound` is stated for templates `kA`, `kV` and their key
families `keyWith k d`. The deployed aggregation and IxVM keys are byte strings `vkA`, `vkV` that
commit to their fixed traces `TA`, `TV` by one root. CertiFRI's checker of such bytes is
`Profile.keyChecksPinnedImported`: the bytes decode to a key `k` that passes the wire and key
checks and has a pinned system `sys`, `T` has the shape `sys` asks for, the commitment of `k` is
the root `FixedKeygen.fixedRoot sys T` recomputed from `T`, and `sys` and the profile pass
`KeyChecks.pinnedSysOk` at the binary preset. The acceptance of `ix verify` (`ixVerifyAccepts`
and `FixedTables.programFixedCheck`) on a key with fixed traces implies it with `plain = true`
(`keyChecksPinnedImported_of_ixVerify`), the `false true` form the corollary takes; every
`balance`/`plain` form implies the `false false` form (`keyChecksPinnedImported_false_false`).

From that check on the decoded key `k` (`deployed_family`):

* `k` carries the stage-1 pinning flag (it has a pinned system);
* `k` is the member `keyWith k d₀` of its own family at the root `d₀ = fixedRoot sys T`, and its
  encoding decodes back to it;
* the family checker `Profile.keyChecksPinned .binary k T false true` holds, and the template's
  pinned system is `sys.withFixedCommit default`.

The byte-level verifiers read key bytes only through `decodeKey`
(`VerifyBytesPinnedImported.verifyBytesPinnedOf_congr_key`), so `verifyBatchBytes vkA` accepts only
what the pinned byte-level verifier accepts on `encodeKey kA` with keyed BLAKE3. Key generation
against keyed BLAKE3 returns the deployed keys: on every run of `twoKeySetup` whose log agrees
with keyed BLAKE3, the generated family members are `kA` and `kV`.

The checks do not give `vkA = encodeKey kA` as bytes: `decodeKey` is not shown injective, so the
deployed bytes and the encoding of the decoded key agree only up to `decodeKey`. The verifiers do
not see the difference; the tree's family dispatch `familyIdx` compares a node's key bytes with
`encodeKey (keyWith k d)`, so the root node of the tree carries `encodeKey kA`.
-/

namespace Ix.Cert.Aggr.RecursionDeployed

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)

/-- The imported-key checker at any `balance` and `plain` implies it at `false false`: the two
flags only add checks. -/
theorem keyChecksPinnedImported_false_false {P : Profile} {pre : CertiFri.Stark.Preset}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    P.keyChecksPinnedImported pre vkBytes T false false = true := by
  obtain ⟨k, sys, hd, hs, hw, hck, hT, hroot, hsys⟩ :=
    CertiFri.P3.KeyChecked.keyChecksPinnedImported_spec h
  obtain ⟨hp, hf, ha, hpin, hm, -, -⟩ := CertiFri.P3.KeyChecked.pinnedSysOk_spec hsys
  unfold Profile.keyChecksPinnedImported
  rw [hd]
  simp only [hs]
  simp only [CertiFri.Stark.KeyChecks.pinnedSysOk, hw, hck, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, hp, hf, ha, hpin, hm, Bool.not_false, Bool.true_or, and_true]
  exact ⟨hT, hroot⟩

/-- **`ix verify` establishes the imported-key checker.** If `ixVerifyAccepts` accepts a batch on
`vk`, the fixed-trace check of the key's program passes, and the decoded key `key` has fixed
traces, then for the fixed traces `T` that check names, CertiFRI's checker
`Profile.keyChecksPinnedImported .binary vk T false true` holds at the key's Aiur profile: the
Aiur security floor gives the binary preset's arity and commit proof of work, `keyOk` the wire
checks, admissibility, pinning at `L = 5` and main width, and `keyedPlainOk` the plain-constraint
check. -/
theorem keyChecksPinnedImported_of_ixVerify
    {vk claimsBytes proofBytes sourceBytes : ByteArray} {key : Key}
    (hdec : decodeKey vk = some key) (h : ixVerifyAccepts vk claimsBytes proofBytes = true)
    (hf : FixedTables.programFixedCheck vk sourceBytes = true) (hfix : noFixedOk key = false) :
    ∃ T : FixedTrace Goldilocks,
      (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true := by
  obtain ⟨key', sys, hk, -, hkey, -, hplain, hbl, hqn, hqpow, hs, hcase⟩ :=
    ixVerify_hypotheses h hf
  obtain rfl : key' = key := Option.some.inj (hk.symm.trans hdec)
  rcases hcase with hnf | ⟨-, T, hT, hroot⟩
  · rw [hfix] at hnf; cases hnf
  refine ⟨T, ?_⟩
  obtain ⟨-, hfloor, sys', hs', -, -, hadm, hpinOk, hmain⟩ := keyOk_checks hkey
  have e : sys = sys' := Option.some.inj (hs.symm.trans hs')
  subst e
  have hw : key'.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hck : key'.check = true := by
    unfold decodeKey at hdec
    split at hdec
    · split at hdec
      · rename_i hc; cases hdec; exact hc
      · cases hdec
    · cases hdec
  have hfam : familySystem key' = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq,
      VerifyBytesPinnedImported.toPinnedSystem_keyWith hs hroot default]
  have hpl' : CertiFri.Stark.Admissible.constraintsPlainOk (sys.withFixedCommit default) =
      true := by
    simpa [keyedPlainOk, hfam] using hplain
  have hpl : CertiFri.Stark.Admissible.constraintsPlainOk sys = true := hpl'
  have hma := aiurProfile_multiArity hfloor
  have hcpow : key'.params.commitPowBits ≤ 64 := by
    have := (keyFloorOk_spec hfloor).2; omega
  have hfri : CertiFri.Stark.Preset.friOk .binary (aiurProfile key') = true := by
    simp only [CertiFri.Stark.Preset.friOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨hma, hbl⟩, hqn⟩, hqpow⟩, hcpow⟩
  unfold Profile.keyChecksPinnedImported
  rw [hdec]
  simp only [hs]
  simp only [CertiFri.Stark.KeyChecks.pinnedSysOk, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or, and_true]
  exact ⟨⟨⟨⟨hw, hck⟩, hT⟩, hroot⟩, ⟨⟨⟨⟨rfl, hfri⟩, hadm⟩, hpinOk⟩, hmain⟩, hpl⟩

/-- **The family hypotheses from the imported-key checker.** If `vk` decodes to `k` and
`Profile.keyChecksPinnedImported .binary vk T false true` holds at the key's Aiur profile, then
`k` has a pinned system `sys` and the stage-1 pinning flag, commits to the root
`d₀ = fixedRoot sys T`, is the member `keyWith k d₀` of its own family, reads back from its
encoding, the byte-level verifiers read `vk` as `encodeKey k`, and `k` passes the family checker
`Profile.keyChecksPinned .binary k T false true` with template system
`sys.withFixedCommit default`. -/
theorem deployed_family {vk : ByteArray} {k : Key} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vk = some k)
    (hchk : (aiurProfile k).keyChecksPinnedImported .binary vk T false true = true) :
    ∃ sys : System Goldilocks Digest, k.toPinnedSystem = some sys ∧
      k.params.stage1Pinning = true ∧
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      decodeKey (encodeKey k) = some k ∧
      (∀ (P : Profile) (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes
          proofBytes : ByteArray),
        P.verifyBytesPinnedOf G vk claimsBytes messagesBytes proofBytes =
          P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
      (aiurProfile k).keyChecksPinned .binary k T false true = true ∧
      (templateKey k).toPinnedSystem = some (sys.withFixedCommit default) := by
  obtain ⟨k', sys, hd, hs, hw, hck, hT, hroot, hsys⟩ :=
    CertiFri.P3.KeyChecked.keyChecksPinnedImported_spec hchk
  obtain rfl : k' = k := Option.some.inj (hd.symm.trans hdec)
  have hpin : k'.params.stage1Pinning = true := by
    unfold Key.toPinnedSystem at hs
    by_contra hne
    simp [hne] at hs
  have hkd : keyWith k' (FixedKeygen.fixedRoot sys T) = k' :=
    VerifyBytesPinnedImported.keyWith_eq_self hroot
  have hts : (templateKey k').toPinnedSystem = some (sys.withFixedCommit default) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hs hroot default
  have hck' : (keyWith k' default).check = true := by
    rw [VerifyBytesPinnedKeyed.keyWith_check k' default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdec' : decodeKey (encodeKey k') = some k' :=
    decodeKey_encodeKey k' (Key.wireOk_spec hw) hck
  refine ⟨sys, hs, hpin, hroot, hkd, hdec', fun P G c m p =>
    VerifyBytesPinnedImported.verifyBytesPinnedOf_congr_key (hdec.trans hdec'.symm) c m p, ?_,
    hts⟩
  have hts' : (CertiFri.Stark.KeyChecks.keyWith k' default).toPinnedSystem =
      some (sys.withFixedCommit default) := hts
  unfold Profile.keyChecksPinned
  rw [hts']
  simp only [hw, Bool.true_and, Bool.and_eq_true]
  exact ⟨⟨hck', hT⟩, hsys⟩

/-- **Key generation against keyed BLAKE3 returns the deployed keys.** On every run of
`twoKeySetup` at the template systems of `kA` and `kV` whose log agrees with keyed BLAKE3, the
generated roots are those the deployed keys commit to, so the generated family members are `kA`
and `kV`. -/
theorem twoKeySetup_keyed {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks}
    (hA : keyWith kA (FixedKeygen.fixedRoot sysA TA) = kA)
    (hV : keyWith kV (FixedKeygen.fixedRoot sysV TV) = kV) {k : Digest × Digest}
    {s : Log ByteAns}
    (hk : Outcome (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV) [] k s)
    (hG : ∀ x y, s.dlookup x = some y → CertiFri.P3.Encoding.keyedDigest x = y) :
    keyWith kA k.1 = kA ∧ keyWith kV k.2 = kV := by
  have hk' : Outcome (pairSetup (keygenRoot (sysA.withFixedCommit default) TA)
      (keygenRoot (sysV.withFixedCommit default) TV)) [] k s := hk
  obtain ⟨k₁, l₁, h₁, h₂⟩ := outcome_bind.mp hk'
  obtain ⟨k₂, l₂, h₂', h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := h₃
  have hr₁ := rootIs_keygenRoot h₁ CertiFri.P3.Encoding.keyedDigest
    fun x y hxy => hG x y (dlookup_of_prefix hxy h₂'.prefix)
  have hr₂ := rootIs_keygenRoot h₂' CertiFri.P3.Encoding.keyedDigest hG
  have e₁ : FixedKeygen.fixedRoot sysA TA = k₁ := (FixedKeygenEq.fixedRoot_eq sysA TA).trans hr₁
  have e₂ : FixedKeygen.fixedRoot sysV TV = k₂ := (FixedKeygenEq.fixedRoot_eq sysV TV).trans hr₂
  exact ⟨e₁ ▸ hA, e₂ ▸ hV⟩

/-- **Soundness of Ix aggregation on the deployed key bytes.**

`vkA` and `vkV` are the deployed aggregation and IxVM key bytes, with fixed traces `TA`, `TV`.
The hypotheses are the checks run on them: each decodes (`decodeKey`) and passes CertiFRI's
imported-key checker `Profile.keyChecksPinnedImported .binary vk T false true` at its Aiur
profile. Then there are pinned systems `sysA`, `sysV` of the decoded keys such that:

* each decoded key is the member of its own family at the root its bytes commit to, carries the
  stage-1 pinning flag, and passes the family hypotheses of `ix_aggregation_sound`
  (`Profile.keyChecksPinned .binary k T false true`, template system `sys.withFixedCommit
  default`);
* on every run of the key generation whose log agrees with keyed BLAKE3, the generated keys are
  the decoded deployed keys;
* `verifyBatchBytes` on `vkA` (resp. `vkV`) accepts only what the pinned byte-level verifier of the
  key's Aiur profile accepts with keyed BLAKE3 on `encodeKey kA` (resp. `encodeKey kV`), the bytes
  of the root node of the tree;
* the tree bound of `ix_aggregation_sound`, at the template systems: under
  `AggregateSourceRefines`, `RecursionSourceSound` and `InCircuitHashesAreOracleQueriesAfter`, for
  every adversary that runs after the key generation, reads both roots and makes at most `Q`
  queries, the probability that the root is accepted while some IxVM node at depth at most `d`
  has a false base-field statement (`¬ LeafHolds`) is at most
  `nodeBound b d · (∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + δ (NS + (Q + N)))`. -/
theorem ix_aggregation_sound_deployed {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (s₀ : Digest) :
    ∃ sysA sysV : System Goldilocks Digest,
    kA.toPinnedSystem = some sysA ∧ kV.toPinnedSystem = some sysV ∧
    kA.params.stage1Pinning = true ∧ kV.params.stage1Pinning = true ∧
    keyWith kA (FixedKeygen.fixedRoot sysA TA) = kA ∧
    keyWith kV (FixedKeygen.fixedRoot sysV TV) = kV ∧
    (aiurProfile kA).keyChecksPinned .binary kA TA false true = true ∧
    (aiurProfile kV).keyChecksPinned .binary kV TV false true = true ∧
    (templateKey kA).toPinnedSystem = some (sysA.withFixedCommit default) ∧
    (templateKey kV).toPinnedSystem = some (sysV.withFixedCommit default) ∧
    (∀ (k : Digest × Digest) (s : Log ByteAns),
      Outcome (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        [] k s →
      (∀ x y, s.dlookup x = some y → CertiFri.P3.Encoding.keyedDigest x = y) →
      keyWith kA k.1 = kA ∧ keyWith kV k.2 = kV) ∧
    MultiStark.aggregateDigest = pinnedAggregateDigest ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
        (callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
          callsOf b →
        RecursionSourceSound preparedR →
        ∀ δ : ℕ → ℝ, InCircuitHashesAreOracleQueriesAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R δ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode) (d : ℕ),
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ d ∧
              ∃ n, nodeAt R.children l (root r.1) p = some n ∧ IsVmNode kA kV n ∧
                ¬ LeafHolds kV (sysV.withFixedCommit default) TV n)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (nodeBound b d : ℝ) *
              ((∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                    (sysV.withFixedCommit default) TA TV
                    (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                      (sysV.withFixedCommit default) TA TV) i
                  (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                δ (NS + (Q + R.verifier.queries))) := by
  obtain ⟨sysA, hsA, hpinA, -, hkdA, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV, hsV, hpinV, -, hkdV, -, hcongV, hchkV', htsV⟩ := deployed_family hdecV hchkV
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨sysA, sysV, hsA, hsV, hpinA, hpinV, hkdA, hkdV, hchkA', hchkV', htsA, htsV,
    fun k s hk hG => twoKeySetup_keyed hkdA hkdV hk hG, aggregateDigest_eq,
    fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    fun c p m h => (hcongV _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecV hpinV h), ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_tree_not_good_le hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec δ hH A adv Q hQ
    root d _
  exact (prob_mono (fun _ _ ⟨hacc, p, hp, n, hn, hV, hnh⟩ =>
    ⟨hacc, p, hp, n, hn, fun hG => hnh (leafHolds_of_good hV hG)⟩) _ _).trans
    (H children calls b (circuitVerifies_of_aggregateSourceRefines hAgg hRec) δ hH A adv Q hQ
      root d)

end Ix.Cert.Aggr.RecursionDeployed
