import Ix.Cert.MultiStark.OuterCompiledPinned
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.Blake3Parity

/-! # Certified 124-Bit Soundness of the Key-Pinning EP1 Verifiers (`Ix.Cert.MultiStark.OuterCompiledPinnedSound`)

Composes the Mathlib-free key-pinning strict compiled Endpoint 1 verifiers in
`Ix.Cert.MultiStark.OuterCompiledPinned` (`verifyEp1BalancedPinned` for `"balanced"` =
`COMPACT_400KB_BALANCED` and `verifyEp1CompactPinned` for `"compact"` =
`ULTRA_COMPACT_400KB_ZK`, the CLI default) with:
- `Ix.Cert.MultiStark.Blake3Parity.blake3_eq_pure` (lifting `Cryptix.CertiFRI.P3.Blake3.hash` equality to
  exact `Blake3.Pure.hash` equality),
- `OuterCompact.outerVerify_strict_sound` (`Ix.Cert.MultiStark.OuterSound`, tight ROM bound), and
- `OuterCompiled.outerVerify_strict_sound_bits_124` (`Ix.Cert.MultiStark.OuterCompiledSound`,
  CertiFRI's 124-bit ROM soundness bound for both `"balanced"` and `"compact"` / `.ultraZk`).

## Route D `Ep1Bridge` shape (`*_ep1`)
`IxCC.Correct.Ep1Bridge.endToEnd_bytes_of` / `IxCC.Correct.Ep1Bridge.verify` require a stored
theorem whose top-level Pi type is literally
`∀ (bs : ByteArray), @Eq.{1} Bool (verifyEp1...Pinned bs) Bool.true → P`.
`verifyEp1BalancedPinned_sound_bits_124_ep1` and `verifyEp1CompactPinned_sound_bits_124_ep1`
(along with their tight companions) satisfy this exact shape and conclude:
1. `bs` decodes to `(vkBytes, claimsBytes, compactBytes)`,
2. `Blake3.Pure.hash vkBytes = pinned...VkHash` (and `Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinned...VkDigest`),
3. `OuterCompact.outerAcceptsStrict false profile vkBytes claimsBytes compactBytes = true`, and
4. CertiFRI's 124-bit random-oracle soundness bound (`OuterSoundImportedBits124` /
   `OuterSoundNoFixedBits124`) holds whenever `outerKeyCheck false profile vkBytes fixed = true`.

Because key pinning (`Blake3.Pure.hash vkBytes = pinned...VkHash`) and strict preprocessed-circuit
activation (`rejectInactivePreprocessed := true`) are enforced **inside** the compiled binary,
the key in an accepted frame is the pinned one, closing the unpinned-VK trust gap of the unpinned
`verifyEp1BalancedCompiled` binary. Conclusion 4 is conditional on `outerKeyCheck` of that key, a
closed Boolean fact about the pinned bytes that no binary evaluates: `lake exe ep1-pinned-keys`
(`Scripts/CheckEp1PinnedKeys.lean`) derives the key bytes, checks that they hash to the pins and
that their `shrinker_vk_digest` is the `tools/formal-aiur.keys` line, and evaluates
`outerKeyCheck false profile vkBytes fixed` on the outer fixed traces. A relying party trusts that
run (or repeats it) and still validates the public claim commitment (`outerClaimOk*`) itself. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.OuterCompact

/-! ## `Blake3.Pure.hash` Bridge -/

private theorem pushWord32_size (b : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 b w).size = b.size + 4 := by
  simp [LittleEndian.pushWord32, ByteArray.size_push]

private theorem digest_toBytes_size (d : Digest) : d.toBytes.size = Blake3.BLAKE3_OUT_LEN := by
  unfold Digest.toBytes Blake3.BLAKE3_OUT_LEN
  simp only [List.foldl_cons, List.foldl_nil, pushWord32_size]
  rfl

/-- Convert a 32-byte `Cryptix.CertiFRI.P3.Digest` into a `Blake3.Blake3Hash` (`{ r : ByteArray // r.size = 32 }`). -/
def digestToBlake3Hash (d : Digest) : Blake3.Blake3Hash :=
  ⟨d.toBytes, digest_toBytes_size d⟩

/-- Pinned `Blake3.Pure.hash` of `vkBytes` for 1-hop `compiled-trace-v1` `"balanced"`
(`9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a`). -/
def pinnedBalancedVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedBalancedVkDigest

/-- Pinned `Blake3.Pure.hash` of `vkBytes` for 1-hop `compiled-trace-v1` `"compact"`
(`e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484`). -/
def pinnedCompactVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedCompactVkDigest

/-- Exact parity bridge: `Cryptix.CertiFRI.P3.Blake3.hash bs = d` implies
`Blake3.Pure.hash bs = digestToBlake3Hash d`. -/
theorem blake3_pure_hash_eq_of_digest_eq {bs : ByteArray} {d : Digest}
    (h : Blake3.hash bs = d) :
    Blake3.Pure.hash bs = digestToBlake3Hash d := by
  apply Subtype.ext
  change ByteArray.mk (Blake3.Pure.digest bs.data.toList).toArray = d.toBytes
  rw [← Ix.Cert.MultiStark.blake3_eq_pure]
  unfold Cryptix.CertiFRI.P3.blake3
  rw [h]

/-- Exact equality of `Blake3.Pure.hash` and `digestToBlake3Hash ∘ blake3KeyDigest32`. -/
theorem blake3KeyDigest32_pure_eq (bs : ByteArray) :
    digestToBlake3Hash (blake3KeyDigest32 bs) = Blake3.Pure.hash bs :=
  (blake3_pure_hash_eq_of_digest_eq (blake3KeyDigest32_eq bs).symm).symm

/-- Negative control (`balanced`, `Blake3.Pure.hash` form): any frame whose `vkBytes` does not
hash under `Blake3.Pure.hash` to `pinnedBalancedVkHash` is rejected. -/
theorem verifyEp1BalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedBalancedVkHash) :
    verifyEp1BalancedPinned bs = false :=
  verifyEp1BalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-- Negative control (`compact`, `Blake3.Pure.hash` form): any frame whose `vkBytes` does not
hash under `Blake3.Pure.hash` to `pinnedCompactVkHash` is rejected. -/
theorem verifyEp1CompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedCompactVkHash) :
    verifyEp1CompactPinned bs = false :=
  verifyEp1CompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ## Balanced Profile (`COMPACT_400KB_BALANCED`): Frame Acceptance & Soundness -/

/-- If `verifyEp1BalancedPinned` accepts `bs`, then `bs` decodes to `(vkBytes, claimsBytes, compactBytes)`
whose `vkBytes` has exact `Blake3.Pure.hash` equal to `pinnedBalancedVkHash` AND is accepted by
`outerAcceptsStrict false "balanced"`. -/
theorem verifyEp1BalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1BalancedPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true := by
  rw [verifyEp1BalancedPinned_eq] at h
  unfold verifyEp1BalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- Tight soundness of `verifyEp1BalancedPinned` under `outerProfileStrict false "balanced"`. -/
theorem verifyEp1BalancedPinned_sound_tight
    {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    (h : verifyEp1BalancedPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
    ∃ P, outerProfileStrict false "balanced" = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P vkBytes k sys)) := by
  rw [verifyEp1BalancedPinned_eq] at h
  unfold verifyEp1BalancedPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound h.2 hk⟩

/-- 124-bit soundness of `verifyEp1BalancedPinned` under `outerProfileStrict false "balanced"`. -/
theorem verifyEp1BalancedPinned_sound_bits_124
    {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    (h : verifyEp1BalancedPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
    ∃ P, outerProfileStrict false "balanced" = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  rw [verifyEp1BalancedPinned_eq] at h
  unfold verifyEp1BalancedPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound_bits_124 h.2 hk⟩

/-- **Route D `Ep1Bridge`-shaped tight soundness (`E_thm`)** of `verifyEp1BalancedPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1BalancedPinned bs = true → P`. -/
theorem verifyEp1BalancedPinned_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1BalancedPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1BalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    fun _ hk => (verifyEp1BalancedPinned_sound_tight h hdec hk).2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of `verifyEp1BalancedPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1BalancedPinned bs = true → P`.
Composed via Route D with a verified standalone Linux x86-64 ELF (`IxCC.Correct.Ep1Bridge.verify`),
every modeled run that prints `#1` and exits `0` implies that `stdin` decodes to a frame whose
`vkBytes` has exact `Blake3.Pure.hash` equal to `pinnedBalancedVkHash`, is accepted by
`outerAcceptsStrict false "balanced"`, and satisfies CertiFRI's 124-bit ROM soundness bound
whenever `outerKeyCheck` holds. -/
theorem verifyEp1BalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1BalancedPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1BalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    fun _ hk => (verifyEp1BalancedPinned_sound_bits_124 h hdec hk).2⟩

/-! ## Compact Profile (`ULTRA_COMPACT_400KB_ZK`, CLI Default): Frame Acceptance & Soundness -/

/-- If `verifyEp1CompactPinned` accepts `bs`, then `bs` decodes to `(vkBytes, claimsBytes, compactBytes)`
whose `vkBytes` has exact `Blake3.Pure.hash` equal to `pinnedCompactVkHash` AND is accepted by
`outerAcceptsStrict false "compact"`. -/
theorem verifyEp1CompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1CompactPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes = true := by
  rw [verifyEp1CompactPinned_eq] at h
  unfold verifyEp1CompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- Tight soundness of `verifyEp1CompactPinned` under `outerProfileStrict false "compact"`. -/
theorem verifyEp1CompactPinned_sound_tight
    {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    (h : verifyEp1CompactPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "compact" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
    ∃ P, outerProfileStrict false "compact" = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P vkBytes k sys)) := by
  rw [verifyEp1CompactPinned_eq] at h
  unfold verifyEp1CompactPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound h.2 hk⟩

/-- 124-bit soundness of `verifyEp1CompactPinned` under `outerProfileStrict false "compact"`. -/
theorem verifyEp1CompactPinned_sound_bits_124
    {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    (h : verifyEp1CompactPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "compact" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
    ∃ P, outerProfileStrict false "compact" = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  rw [verifyEp1CompactPinned_eq] at h
  unfold verifyEp1CompactPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound_bits_124 h.2 hk⟩

/-- **Route D `Ep1Bridge`-shaped tight soundness (`E_thm`)** of `verifyEp1CompactPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1CompactPinned bs = true → P`. -/
theorem verifyEp1CompactPinned_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1CompactPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "compact" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1CompactPinned_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    fun _ hk => (verifyEp1CompactPinned_sound_tight h hdec hk).2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of `verifyEp1CompactPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1CompactPinned bs = true → P`.
Composed via Route D with a verified standalone Linux x86-64 ELF (`IxCC.Correct.Ep1Bridge.verify`),
every modeled run that prints `#1` and exits `0` implies that `stdin` decodes to a frame whose
`vkBytes` has exact `Blake3.Pure.hash` equal to `pinnedCompactVkHash`, is accepted by
`outerAcceptsStrict false "compact"` (`ULTRA_COMPACT_400KB_ZK`), and satisfies CertiFRI's 124-bit
ROM soundness bound whenever `outerKeyCheck` holds. -/
theorem verifyEp1CompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1CompactPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "compact" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1CompactPinned_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    fun _ hk => (verifyEp1CompactPinned_sound_bits_124 h hdec hk).2⟩

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.blake3KeyDigest32_pure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3KeyDigest32_pure_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1CompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedPinned_sound_tight_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1CompactPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1CompactPinned_sound_tight_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1CompactPinned_sound_bits_124_ep1

end Ix.Cert.MultiStark.OuterCompiled
