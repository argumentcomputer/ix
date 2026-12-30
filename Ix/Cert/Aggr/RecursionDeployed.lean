import Ix.Cert.Aggr.RecursionIx
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported
import CryptixProofs.CertiFRI.P3.FixedKeygenEq
import Ix.Cert.MultiStark.ConsumerChecks

set_option autoImplicit false

/-! # The deployed key bytes of the aggregation tree (`Ix.Cert.Aggr.RecursionDeployed`)

The two-key tree of `Ix.Cert.Aggr.RecursionPinned` is stated for templates `kA`, `kV` and their
key families `keyWith k d`. The deployed aggregation and IxVM keys are byte strings `vkA`, `vkV` that
commit to their fixed traces `TA`, `TV` by one root. CertiFRI's checker of such bytes is
`Profile.keyChecksPinnedImported`: the bytes decode to a key `k` that passes the wire and key
checks and has a pinned system `sys`, `T` has the shape `sys` asks for, the commitment of `k` is
the root `FixedKeygen.fixedRoot sys T` recomputed from `T`, and `sys` and the profile pass
`KeyChecks.pinnedSysOk` at the binary preset. The acceptance of `ix verify` (`ixVerifyAccepts`
and `FixedTables.programKeyCheck`) on a key with fixed traces implies it with `plain = true`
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

The key decoder is canonical (`Cryptix.CertiFRI.P3.Wire.encodeKey_of_decodeKey`), so
`encodeKey kA = vkA` byte for byte: the root node of the tree, whose key bytes `encodeKey kA` are
tested by the family dispatch `familyIdx`, carries the deployed bytes
(`KeyCanonical.vk_eq_encodeKey_keyWith`).
-/

namespace Ix.Cert.Aggr.RecursionDeployed

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)

/-- The imported-key checker at any `balance` and `plain` implies it at `false false`: the two
flags only add checks. -/
theorem keyChecksPinnedImported_false_false {P : Profile} {pre : Cryptix.CertiFRI.Stark.Preset}
    {vkBytes : ByteArray} {T : FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    P.keyChecksPinnedImported pre vkBytes T false false = true := by
  obtain ⟨k, sys, hd, hs, hw, hck, hT, hroot, hsys⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec h
  have hgate : Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true := by
    unfold Profile.keyChecksPinnedImported at h
    rw [hd] at h
    simp only [hs, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨hp, hf, ha, hpin, hm, -, -⟩ := Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsys
  unfold Profile.keyChecksPinnedImported
  rw [hd]
  simp only [hs]
  simp only [Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk, hw, hck, hgate, Bool.true_and, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, hp, hf, ha, hpin, hm, Bool.not_false, Bool.true_or]
  exact ⟨hT, hroot⟩

/-- **`ix verify` establishes the imported-key checker.** If `ixVerifyAccepts` accepts a batch on
`vk`, the key check of the program passes (`FixedTables.programKeyCheck`, which runs CertiFRI's
bundled checker), and the decoded key `key` has fixed traces, then the program source decodes to
`src`, the key has pinned system `sys`, and CertiFRI's checker
`Profile.keyChecksPinnedImported .binary vk T false true` holds at the key's Aiur profile for the
fixed traces `T = fixedTrace sys src.fixedTables` of the program. -/
theorem keyChecksPinnedImported_of_ixVerify
    {vk claimsBytes proofBytes sourceBytes : ByteArray} {key : Key}
    (hdec : decodeKey vk = some key) (h : ixVerifyAccepts vk claimsBytes proofBytes = true)
    (hf : FixedTables.programKeyCheck vk sourceBytes = true) (hfix : noFixedOk key = false) :
    ∃ (sys : System Goldilocks Digest) (src : FixedTables.Source),
      FixedTables.Source.ofBytes sourceBytes = some src ∧ key.toPinnedSystem = some sys ∧
      (aiurProfile key).keyChecksPinnedImported .binary vk
        (FixedTables.fixedTrace sys src.fixedTables) false true = true := by
  obtain ⟨key', hk, -, -, hcase⟩ := ixVerify_hypotheses h hf
  obtain rfl : key' = key := Option.some.inj (hk.symm.trans hdec)
  rcases hcase with ⟨hnf, -⟩ | ⟨-, hT⟩
  · rw [hfix] at hnf; cases hnf
  · exact hT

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
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hchk
  obtain rfl : k' = k := Option.some.inj (hd.symm.trans hdec)
  have hgate : Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk (aiurProfile k') sys = true := by
    unfold Profile.keyChecksPinnedImported at hchk
    rw [hd] at hchk
    simp only [hs, Bool.and_eq_true] at hchk
    exact hchk.2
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
  have hts' : (Cryptix.CertiFRI.Stark.KeyChecks.keyWith k' default).toPinnedSystem =
      some (sys.withFixedCommit default) := hts
  unfold Profile.keyChecksPinned
  rw [hts']
  simp only [hw, Bool.true_and, Bool.and_eq_true]
  exact ⟨⟨⟨hck', hT⟩, hsys⟩, hgate⟩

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
    (hG : ∀ x y, s.dlookup x = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y) :
    keyWith kA k.1 = kA ∧ keyWith kV k.2 = kV := by
  have hk' : Outcome (pairSetup (keygenRoot (sysA.withFixedCommit default) TA)
      (keygenRoot (sysV.withFixedCommit default) TV)) [] k s := hk
  obtain ⟨k₁, l₁, h₁, h₂⟩ := outcome_bind.mp hk'
  obtain ⟨k₂, l₂, h₂', h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := h₃
  have hr₁ := rootIs_keygenRoot h₁ Cryptix.CertiFRI.P3.Encoding.keyedDigest
    fun x y hxy => hG x y (dlookup_of_prefix hxy h₂'.prefix)
  have hr₂ := rootIs_keygenRoot h₂' Cryptix.CertiFRI.P3.Encoding.keyedDigest hG
  have e₁ : FixedKeygen.fixedRoot sysA TA = k₁ := (FixedKeygenEq.fixedRoot_eq sysA TA).trans hr₁
  have e₂ : FixedKeygen.fixedRoot sysV TV = k₂ := (FixedKeygenEq.fixedRoot_eq sysV TV).trans hr₂
  exact ⟨e₁ ▸ hA, e₂ ▸ hV⟩

end Ix.Cert.Aggr.RecursionDeployed
