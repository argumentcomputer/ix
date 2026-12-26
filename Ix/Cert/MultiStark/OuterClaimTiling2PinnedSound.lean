import Ix.Cert.MultiStark.OuterClaimTiling2Pinned
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # Certified 124-Bit Soundness of Claim-Pinning 4-Hop EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound`)

The claim-binding 4-hop counterpart of `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`. For
each claim- and key-pinning verifier of `Ix.Cert.MultiStark.OuterClaimTiling2Pinned`, proves the
exact Route D `Ep1Bridge`-shaped theorem (`∀ (bs : ByteArray), verifier bs = true → P`):

| verifier | theorem | bound |
|---|---|---|
| `verifyEp1ClaimTiling2CompactPinned` | `verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` | `2^-124` |
| `verifyEp1ClaimTiling2BalancedPinned` | `verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` | `2^-124` |
| `verifyEp1ClaimTiling2ZkCompactPinnedSpec` | `verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1` | `2^-123.7` |
| `verifyEp1ClaimTiling2ZkBalancedPinnedSpec` | `verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1` | `2^-123.7` |

Every theorem exposes:
1. the decoded `(vkBytes, claimBytes, compactBytes)` frame,
2. exact outer-VK pinning (`Blake3.Pure.hash vkBytes = pinnedTiling2...VkHash`),
3. exact claim-chain derivation `ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes)`
   binding `(pinnedAggrCVkDigest, blake3 (ep1StatementWith blake3 ep1Allowed 0 claimBytes))`
   through the 3 compiled-in `hop_pins` (`836727cf... -> dc10d7b3... -> 7e092b27...`),
4. `outerAcceptsStrict` on `ep1Tiling2OuterClaims claimBytes`, and
5. `TerminalOuterSoundBits124` / `TerminalOuterZkSoundBits123_7` on `ep1Tiling2OuterClaims claimBytes`.

Committed-key restatements live in `Ix.Cert.MultiStark.OuterClaimTiling2PinnedRoot`, and the
connection to `OuterTiling2MixedLink` / `OuterTiling2SingleLink` (including the shipped hop-1 key
`836727cf...`) lives in `Ix.Cert.ProgramBridge.OuterTiling2ShippedLink`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-! ### Transparent `compact-lb5` -/

/-- If `verifyEp1ClaimTiling2CompactPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash`
and `outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimTiling2CompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimTiling2CompactPinned_eq] at h
  unfold verifyEp1ClaimTiling2CompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of
`verifyEp1ClaimTiling2CompactPinned`**: top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2CompactPinned bs = true → P`. -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2CompactPinned_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterSoundBits124_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-- Negative control (`compact-lb5`, 4-hop, `Blake3.Pure.hash` form). -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2CompactVkHash) :
    verifyEp1ClaimTiling2CompactPinned bs = false :=
  verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ### Transparent `balanced-lb5` -/

/-- If `verifyEp1ClaimTiling2BalancedPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash`
and `outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimTiling2BalancedPinned_eq] at h
  unfold verifyEp1ClaimTiling2BalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of
`verifyEp1ClaimTiling2BalancedPinned`**: top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2BalancedPinned bs = true → P`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterSoundBits124_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-- Negative control (`balanced-lb5`, 4-hop, `Blake3.Pure.hash` form). -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2BalancedVkHash) :
    verifyEp1ClaimTiling2BalancedPinned bs = false :=
  verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ### Hiding `compact-lb5` and `balanced-lb5` (Reference Verifiers Only) -/

/-- Frame acceptance of `verifyEp1ClaimTiling2ZkCompactPinnedSpec`. -/
theorem verifyEp1ClaimTiling2ZkCompactPinnedSpec_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2ZkCompactPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkCompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest ∧
      outerAcceptsStrict true "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  unfold verifyEp1ClaimTiling2ZkCompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- 123.7-bit soundness of `verifyEp1ClaimTiling2ZkCompactPinnedSpec` (reference hiding verifier;
soundness only, no hiding property proved). -/
theorem verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkCompactPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkCompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict true "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterZkSoundBits123_7 "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2ZkCompactPinnedSpec_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterZkSoundBits123_7_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-- Frame acceptance of `verifyEp1ClaimTiling2ZkBalancedPinnedSpec`. -/
theorem verifyEp1ClaimTiling2ZkBalancedPinnedSpec_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2ZkBalancedPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest ∧
      outerAcceptsStrict true "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  unfold verifyEp1ClaimTiling2ZkBalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- 123.7-bit soundness of `verifyEp1ClaimTiling2ZkBalancedPinnedSpec` (reference hiding verifier;
soundness only, no hiding property proved). -/
theorem verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkBalancedPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict true "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterZkSoundBits123_7 "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2ZkBalancedPinnedSpec_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterZkSoundBits123_7_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-! ### `outerClaimOkTiling2Checked` Compatibility -/

section ClaimOk

private theorem u64leBytes_toList_eq_encU64 (n : Nat) :
    (u64leBytes n).data.toList = encU64 n := by
  have h1 : (u64leBytes n).data.toList =
      [UInt8.ofNat ((n >>> 0) % 256), UInt8.ofNat ((n >>> 8) % 256),
       UInt8.ofNat ((n >>> 16) % 256), UInt8.ofNat ((n >>> 24) % 256),
       UInt8.ofNat ((n >>> 32) % 256), UInt8.ofNat ((n >>> 40) % 256),
       UInt8.ofNat ((n >>> 48) % 256), UInt8.ofNat ((n >>> 56) % 256)] := by
    simp [u64leBytes, List.range_succ]
  have hmod : ∀ k, UInt8.ofNat ((n >>> k) % 256) = UInt8.ofNat (n / 2 ^ k) := by
    intro k
    apply UInt8.toNat_inj.mp
    simp [UInt8.ofNat, UInt8.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have h16 : (2 : Nat) ^ 16 = 256 * 256 := by decide
  have h24 : (2 : Nat) ^ 24 = 256 * 256 * 256 := by decide
  have h32 : (2 : Nat) ^ 32 = 256 * 256 * 256 * 256 := by decide
  have h40 : (2 : Nat) ^ 40 = 256 * 256 * 256 * 256 * 256 := by decide
  have h48 : (2 : Nat) ^ 48 = 256 * 256 * 256 * 256 * 256 * 256 := by decide
  have h56 : (2 : Nat) ^ 56 = 256 * 256 * 256 * 256 * 256 * 256 * 256 := by decide
  rw [h1]
  simp only [hmod, encU64, encLE, Nat.div_div_eq_div_mul, Nat.pow_zero, Nat.div_one,
    h8, h16, h24, h32, h40, h48, h56]

private theorem foldl_append_u64le_toList (init : ByteArray) (ws : List Nat) :
    (ws.foldl (fun a w => a ++ u64leBytes w) init).data.toList =
      init.data.toList ++ ws.flatMap encU64 := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, ByteArray.toList_data_append, u64leBytes_toList_eq_encU64,
      List.flatMap_cons, List.append_assoc]

private theorem serializeMultiClaimWords_toList (rows : Array (Array Nat)) :
    (serializeMultiClaimWords rows).data.toList =
      encVec (encVec encU64) rows := by
  change (rows.foldl (fun acc row =>
      row.foldl (fun a w => a ++ u64leBytes w) (acc ++ u64leBytes row.size))
      (u64leBytes rows.size)).data.toList =
    encU64 rows.size ++ rows.toList.flatMap (fun row => encU64 row.size ++ row.toList.flatMap encU64)
  rw [← Array.foldl_toList]
  have hrow : ∀ (acc : ByteArray) (rs : List (Array Nat)),
      (rs.foldl (fun a row =>
        row.foldl (fun b w => b ++ u64leBytes w) (a ++ u64leBytes row.size)) acc).data.toList =
      acc.data.toList ++ rs.flatMap (fun row => encU64 row.size ++ row.toList.flatMap encU64) := by
    intro acc rs
    induction rs generalizing acc with
    | nil => simp
    | cons r rs ih =>
      rw [List.foldl_cons, ih, ← Array.foldl_toList, foldl_append_u64le_toList,
        ByteArray.toList_data_append, u64leBytes_toList_eq_encU64, List.flatMap_cons]
      simp only [List.append_assoc]
  rw [hrow, u64leBytes_toList_eq_encU64]

private theorem goldilocks_ofNat_val_toNat {w : Nat} (hw : w < Goldilocks.order) :
    (Goldilocks.ofNat w).val.toNat = w := by
  have hp : Goldilocks.order < UInt64.size := by decide
  have hlt64 : w < UInt64.size := Nat.lt_trans hw hp
  have hmod : w % Goldilocks.order = w := Nat.mod_eq_of_lt hw
  have hto : (UInt64.ofNat w).toNat = w := UInt64.toNat_ofNat_of_lt hlt64
  have hltP : UInt64.ofNat w < 0xFFFFFFFF00000001 := by
    rw [UInt64.lt_iff_toNat_lt, hto]
    exact hw
  unfold Goldilocks.ofNat Goldilocks.ofUInt64
  simp only [Nat.toUInt64, hmod]
  split
  · exact hto
  · rename_i hge
    exact absurd hltP hge

private theorem decodeClaims_serializeMultiClaimWords (rows : Array (Array Nat))
    (hsz : rows.size < UInt64.size)
    (hrsz : ∀ r ∈ rows, r.size < UInt64.size)
    (hcanon : ∀ r ∈ rows, ∀ w ∈ r, w < Goldilocks.order) :
    decodeClaims (serializeMultiClaimWords rows) =
      some (rows.map fun r => r.map Goldilocks.ofNat) := by
  let cs : Array (Array Goldilocks) := rows.map fun r => r.map Goldilocks.ofNat
  have henc : serializeMultiClaimWords rows = encodeClaims cs := by
    apply ByteArray.ext
    apply Array.ext'
    rw [serializeMultiClaimWords_toList]
    change encU64 rows.size ++
        rows.toList.flatMap (fun row => encU64 row.size ++ row.toList.flatMap encU64) =
      encU64 cs.size ++
        cs.toList.flatMap (fun row => encU64 row.size ++ row.toList.flatMap encFelt)
    have hcs_sz : cs.size = rows.size := Array.size_map ..
    rw [hcs_sz]
    congr 1
    simp only [cs, Array.toList_map, List.flatMap_map]
    apply List.flatMap_congr
    intro r hr
    have hr' : r ∈ rows := Array.mem_toList_iff.mp hr
    simp only [Array.size_map]
    congr 1
    apply List.flatMap_congr
    intro w hw
    have hw' : w ∈ r := Array.mem_toList_iff.mp hw
    simp only [encFelt, goldilocks_ofNat_val_toNat (hcanon r hr' w hw')]
  have hwire : Cryptix.CertiFRI.P3.Wire.ClaimsWireOk cs := by
    refine ⟨by simpa [cs] using hsz, ?_⟩
    intro c hc
    simp only [cs, Array.mem_map] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simpa using hrsz r hr
  rw [henc]
  exact Cryptix.CertiFRI.P3.Wire.decodeClaims_encodeClaims cs hwire

private theorem tiling2EncodeClaims_terminal_props {args : List Nat} {rows : Array (Array Nat)}
    (henc : tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows)
    (hlen : args.length = 16)
    (hcanon : ∀ w ∈ args, w < Goldilocks.order) :
    rows.size = 1 ∧ (∀ r ∈ rows, r.size = 20 ∧ ∀ w ∈ r, w < Goldilocks.order) := by
  obtain ⟨-, h1 | hnot1⟩ := tiling2EncodeClaims_spec henc
  · obtain ⟨-, -, -, rfl⟩ := h1
    refine ⟨rfl, ?_⟩
    intro r hr
    have h0 : (ep1Tiling2TerminalSpec.requestTemplate.getD 0 #[]).getD 0 0 = 1 := rfl
    have hsz : (ep1Tiling2TerminalSpec.requestTemplate.getD 0 #[]).size = 20 := rfl
    rw [h0, hsz] at hr
    simp only [Array.mem_singleton] at hr
    subst hr
    refine ⟨by simp [hlen], ?_⟩
    intro w hw
    simp only [Array.mem_append, List.mem_toArray, Array.mem_replicate] at hw
    rcases hw with (hw | hw) | ⟨-, rfl⟩
    · have hw1 : w = 1 := by simpa using hw
      subst hw1; decide
    · exact hcanon w hw
    · decide
  · exfalso
    exact hnot1.1 ⟨rfl, by simp [ep1Tiling2TerminalSpec, hlen]⟩

private theorem outerClaimOkTiling2Checked_of_spec
    {statementRoot : Bool} {hopPins : List OuterHopPin}
    {claims innerVk stmt : ByteArray} {args : List Nat} {rows : Array (Array Nat)}
    (hargs : tiling2ExpectedArgs statementRoot hopPins innerVk stmt = some args)
    (henc : tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows)
    (hser : claims = serializeMultiClaimWords rows) :
    outerClaimOkTiling2Checked ep1Tiling2TerminalSpec statementRoot hopPins
      claims innerVk stmt = true := by
  obtain ⟨-, -, -, -, hlen, hcanonArgs, -⟩ := tiling2ExpectedArgs_spec hargs
  obtain ⟨hrlen, hrprops⟩ := tiling2EncodeClaims_terminal_props henc hlen hcanonArgs
  have hdec : decodeClaims (serializeMultiClaimWords rows) =
      some (rows.map fun r => r.map Goldilocks.ofNat) :=
    decodeClaims_serializeMultiClaimWords rows
      (by rw [hrlen]; decide)
      (fun r hr => by rw [(hrprops r hr).1]; decide)
      (fun r hr w hw => (hrprops r hr).2 w hw)
  have hround : (rows.map fun r => r.map Goldilocks.ofNat).map
      (fun r => r.map fun x => x.val.toNat) = rows := by
    apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    conv_rhs => rw [← List.map_id rows.toList]
    apply List.map_congr_left
    intro r hr
    have hr' : r ∈ rows := Array.mem_toList_iff.mp hr
    apply Array.ext'
    simp only [Function.comp_apply, id_eq, Array.toList_map, List.map_map]
    conv_rhs => rw [← List.map_id r.toList]
    apply List.map_congr_left
    intro w hw
    exact goldilocks_ofNat_val_toNat ((hrprops r hr').2 w (Array.mem_toList_iff.mp hw))
  unfold outerClaimOkTiling2Checked
  rw [hargs]
  dsimp only
  rw [henc, hser, hdec]
  dsimp only
  rw [hround]
  exact beq_self_eq_true rows

end ClaimOk

/-- The terminal outer claim bytes `ep1Tiling2OuterClaims claimBytes` satisfy
`OuterCompact.outerClaimOkTiling2Checked` against `ep1Tiling2TerminalSpec`, `statementRoot = true`,
`ep1Tiling2HopPins`, `digestBytes pinnedAggrCVkDigest`, and
`Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)` for every `claimBytes`. -/
theorem ep1Tiling2OuterClaims_ok (claimBytes : ByteArray) :
    outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
      (ep1Tiling2OuterClaims claimBytes)
      (digestBytes pinnedAggrCVkDigest)
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true := by
  obtain ⟨_, _, hargs, henc, hser⟩ := ep1Tiling2OuterClaims_spec claimBytes
  exact outerClaimOkTiling2Checked_of_spec hargs henc hser

/-! ### Pinned-VK-Discharged 4-Hop Claim-Binding Soundness (Only `hT` + `hRoot` Remain) -/

/-- **Pinned-VK-discharged 124-bit soundness of `verifyEp1ClaimTiling2CompactPinned`** (`R80`):
discharges `outerKeyCheckPinnedVk "compact-lb5"`, `decodeKey`, `toSystem`, and `Blake3.hash`
in-kernel on the committed `tools/ep1-tiling2/outer-stark-compact-lb5.vk` bytes, leaving ONLY
`(T, hT, hRoot)` and the BLAKE3 collision disjunct. -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2CompactSys T = true)
    (hRoot : pinnedTiling2CompactKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2CompactSys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      ((vkBytes = pinnedTiling2CompactVkBytes ∧
        ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes pinnedTiling2CompactVkBytes
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P pinnedTiling2CompactVkBytes
            pinnedTiling2CompactKey pinnedTiling2CompactSys T) ∨
        (vkBytes ≠ pinnedTiling2CompactVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2CompactVkBytes)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, -⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hcl, ep1Tiling2OuterClaims_ok claimBytes,
    outerVerify_strict_sound_pinnedTiling2Compact_discharged hacc hdig T hT hRoot⟩

/-- **Pinned-VK-discharged 124-bit soundness of `verifyEp1ClaimTiling2BalancedPinned`** (`R80`):
discharges `outerKeyCheckPinnedVk "balanced-lb5"`, `decodeKey`, `toSystem`, and `Blake3.hash`
in-kernel on the committed `tools/ep1-tiling2/outer-stark-balanced-lb5.vk` bytes. -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2BalancedSys T = true)
    (hRoot : pinnedTiling2BalancedKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2BalancedSys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      ((vkBytes = pinnedTiling2BalancedVkBytes ∧
        ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes pinnedTiling2BalancedVkBytes
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P pinnedTiling2BalancedVkBytes
            pinnedTiling2BalancedKey pinnedTiling2BalancedSys T) ∨
        (vkBytes ≠ pinnedTiling2BalancedVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2BalancedVkBytes)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, -⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hcl, ep1Tiling2OuterClaims_ok claimBytes,
    outerVerify_strict_sound_pinnedTiling2Balanced_discharged hacc hdig T hT hRoot⟩

/-- **Pinned-VK-discharged 123.7-bit soundness of `verifyEp1ClaimTiling2ZkCompactPinnedSpec`** (`R30`):
discharges `outerZkKeyCheckPinnedVk "compact-lb5"`, `decodeZkKey`, `toSystem`, and `Blake3.hash`
in-kernel on the committed `tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk` bytes. -/
theorem verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkCompactPinnedSpec bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk pinnedTiling2ZkCompactSys T = true)
    (hRoot : pinnedTiling2ZkCompactKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkCompactSys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      ((vkBytes = pinnedTiling2ZkCompactVkBytes ∧
        ∃ P, outerProfileStrict true "compact-lb5" = some P ∧
          P.verifyCompactZkBytes pinnedTiling2ZkCompactVkBytes
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkCompactVkBytes
            pinnedTiling2ZkCompactKey pinnedTiling2ZkCompactSys T) ∨
        (vkBytes ≠ pinnedTiling2ZkCompactVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkCompactVkBytes)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, -⟩ :=
    verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hcl, ep1Tiling2OuterClaims_ok claimBytes,
    outerVerify_zk_strict_sound_pinnedTiling2Compact_discharged hacc hdig T hT hRoot⟩

/-- **Pinned-VK-discharged 123.7-bit soundness of `verifyEp1ClaimTiling2ZkBalancedPinnedSpec`** (`R30`):
discharges `outerZkKeyCheckPinnedVk "balanced-lb5"`, `decodeZkKey`, `toSystem`, and `Blake3.hash`
in-kernel on the committed `tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk` bytes. -/
theorem verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_pinnedVk_discharged
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkBalancedPinnedSpec bs = true)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk pinnedTiling2ZkBalancedSys T = true)
    (hRoot : pinnedTiling2ZkBalancedKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkBalancedSys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      ((vkBytes = pinnedTiling2ZkBalancedVkBytes ∧
        ∃ P, outerProfileStrict true "balanced-lb5" = some P ∧
          P.verifyCompactZkBytes pinnedTiling2ZkBalancedVkBytes
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkBalancedVkBytes
            pinnedTiling2ZkBalancedKey pinnedTiling2ZkBalancedSys T) ∨
        (vkBytes ≠ pinnedTiling2ZkBalancedVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkBalancedVkBytes)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, -, hdig, hcl, hacc, -⟩ :=
    verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hcl, ep1Tiling2OuterClaims_ok claimBytes,
    outerVerify_zk_strict_sound_pinnedTiling2Balanced_discharged hacc hdig T hT hRoot⟩

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims_ok

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_pinnedVk_discharged

end Ix.Cert.MultiStark.OuterCompiled
