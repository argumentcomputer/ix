import Ix.Cert.MultiStark.OuterClaimTiling2Pinned
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound

/-! # Certified 124-Bit Soundness of the Claim-Binding 4-Hop `lean-tiling2-v1` EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound`)

Claim-binding counterpart of `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound` for the two
transparent 4-hop `lean-tiling2-v1` verifiers in `Ix.Cert.MultiStark.OuterClaimTiling2Pinned`
(`logBlowup = 5`, blowup `32`):

| verifier | profile | theorem | bound |
|---|---|---|---|
| `verifyEp1ClaimTiling2CompactPinned` | `"compact-lb5"` (`lb=5`, blowup `32`, `q=44`, `qpow=30`) | `verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` | `2^-124` per unit of work |
| `verifyEp1ClaimTiling2BalancedPinned` | `"balanced-lb5"` (`lb=5`, blowup `32`, `q=45`, `qpow=28`) | `verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` | `2^-124` |

## Route D `Ep1Bridge` shape (`*_ep1`)
Both capstone theorems have the exact top-level Pi type expected by `IxCC.Correct.Ep1Bridge.verify`:
`∀ (bs : ByteArray), @Eq.{1} Bool (verifyEp1ClaimTiling2...Pinned bs) Bool.true → P`, with no
section variables or implicit arguments.

## What an accepted frame gives
Unconditionally:
1. `bs` decodes via `decodeEp1Frame` to `(vkBytes, claimBytes, compactBytes)`.
2. `vkBytes` hashes (under both `Blake3.Pure.hash` and `CertiFri.P3.Blake3.hash`) to the pin of the
   committed `tools/ep1-tiling2/outer-stark-compact-lb5.vk` or
   `tools/ep1-tiling2/outer-stark-balanced-lb5.vk`.
3. `ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes)`, matching the
   deterministic 4-hop `FixedHop::verify_root` chaining (`ep1Tiling2HopPins`, `statementRoot = true`,
   `ep1Tiling2TerminalSpec`) of `(digestBytes pinnedAggrCVkDigest, CertiFri.P3.blake3 (ep1Statement claimBytes))`,
   and passing `OuterCompact.outerClaimOkTiling2Checked`.
4. CertiFRI's strict reference verifier accepts (`outerAcceptsStrict false "<profile>" vkBytes
   (ep1Tiling2OuterClaims claimBytes) compactBytes = true`).

Conditionally on the key checks (`TerminalOuterSoundBits124` from
`Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`): CertiFRI's 124-bit random-oracle soundness
bound (`OuterSoundImportedBits124` / `OuterSoundNoFixedBits124`) holds for the terminal outer
circuit on `ep1Tiling2OuterClaims claimBytes`.

## What these theorems do not cover
- **The fixed-root hypothesis** inside `TerminalOuterSoundBits124` (evaluated offline when fixed
  traces are supplied at blowup `32`, not evaluated inside the compiled verifier; without fixed
  traces only `outerKeyCheckPinnedVk` is evaluated on the committed key bytes).
- **The meaning of the terminal circuit and predecessor hops 1 to 3.** Proving that the terminal
  `FixedHop::verify_root` circuit and the fixed tables of hops 1 to 3 bind the pinned predecessor
  keys down to an `ix_aggr` execution on `ep1Statement claimBytes` requires the semantic hop links
  and the fixed-table key-binding check for the shipped 4-hop ladder.
- **Claim decoding and policy.** `claimBytes` is treated as raw bytes (typically `Ix.Claim.ser`);
  the relying party matches `claimBytes` against the claim of interest and applies `ClaimPolicy`
  independently.
- **The `IXSTARK6\0` envelope header.** The verifier reads only the decoded
  `(vkBytes, claimBytes, compactBytes)` frame.

Axioms: `[propext, Classical.choice, Quot.sound]`, fenced at the end of the file. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.P3.Wire
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-! ## Section 1: `outerClaimOkTiling2Checked` Compatibility -/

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
    (hsz : rows.size < 18446744073709551616)
    (hrsz : ∀ r ∈ rows, r.size < 18446744073709551616)
    (hcanon : ∀ r ∈ rows, ∀ w ∈ r, w < Goldilocks.order) :
    decodeClaims (serializeMultiClaimWords rows) =
      some (rows.map fun r => r.map Goldilocks.ofNat) := by
  let cs := rows.map fun r => r.map Goldilocks.ofNat
  have henc : serializeMultiClaimWords rows = encodeClaims cs := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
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
  have hwire : CertiFri.P3.Wire.ClaimsWireOk cs := by
    refine ⟨by simpa [cs] using hsz, ?_⟩
    intro c hc
    simp only [cs, Array.mem_map] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simpa using hrsz r hr
  rw [henc]
  exact CertiFri.P3.Wire.decodeClaims_encodeClaims cs hwire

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
`CertiFri.P3.blake3 (ep1Statement claimBytes)` for every `claimBytes`. -/
theorem ep1Tiling2OuterClaims_ok (claimBytes : ByteArray) :
    outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
      (ep1Tiling2OuterClaims claimBytes)
      (digestBytes pinnedAggrCVkDigest)
      (CertiFri.P3.blake3 (ep1Statement claimBytes)) = true := by
  obtain ⟨_, _, hargs, henc, hser⟩ := ep1Tiling2OuterClaims_spec claimBytes
  exact outerClaimOkTiling2Checked_of_spec hargs henc hser

/-! ## Section 2: `compact-lb5` (`logBlowup = 5`, blowup `32`) -/

/-- Negative control (`compact-lb5`, 4-hop claim-binding, `Blake3.Pure.hash` form): a frame whose
`vkBytes` does not hash under `Blake3.Pure.hash` to `pinnedTiling2CompactVkHash` is rejected. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2CompactVkHash) :
    verifyEp1ClaimTiling2CompactPinned bs = false :=
  verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of `verifyEp1ClaimTiling2CompactPinned`**:
exact top-level Pi type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2CompactPinned bs = true → P`.

An accepted input decodes to `(vkBytes, claimBytes, compactBytes)` whose `vkBytes` hashes to the
pin of `tools/ep1-tiling2/outer-stark-compact-lb5.vk` (`"compact-lb5"`, `logBlowup = 5`,
blowup `32`), whose computed terminal claim bytes `ep1Tiling2OuterClaims claimBytes` equal the
deterministic 4-hop chaining of `(digestBytes pinnedAggrCVkDigest, CertiFri.P3.blake3 (ep1Statement claimBytes))`
through `ep1Tiling2HopPins` and `ep1Tiling2TerminalSpec` (and pass `outerClaimOkTiling2Checked`),
which `outerAcceptsStrict false "compact-lb5"` accepts, and for which
`TerminalOuterSoundBits124 "compact-lb5"` holds.

Not covered: the fixed-root hypothesis inside `TerminalOuterSoundBits124`, the semantic link of the
terminal circuit and hops 1 to 3, claim decoding / `ClaimPolicy`, and the `IXSTARK6\0` envelope
header. See the module docstring. -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (CertiFri.P3.blake3 (ep1Statement claimBytes)) = true ∧
      (∃ args rows,
        tiling2ExpectedArgs true ep1Tiling2HopPins
          (digestBytes pinnedAggrCVkDigest)
          (CertiFri.P3.blake3 (ep1Statement claimBytes)) = some args ∧
        tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows ∧
        ep1Tiling2OuterClaims claimBytes = serializeMultiClaimWords rows) ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2CompactPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec,
    blake3_pure_hash_eq_of_digest_eq hdig, hdig, hacc,
    ep1Tiling2OuterClaims?_eq_some_claims claimBytes,
    ep1Tiling2OuterClaims_ok claimBytes,
    ep1Tiling2OuterClaims_spec claimBytes,
    terminalOuterSoundBits124_of_accepts hacc⟩

/-! ## Section 3: `balanced-lb5` (`logBlowup = 5`, blowup `32`) -/

/-- Negative control (`balanced-lb5`, 4-hop claim-binding, `Blake3.Pure.hash` form): a frame whose
`vkBytes` does not hash under `Blake3.Pure.hash` to `pinnedTiling2BalancedVkHash` is rejected. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2BalancedVkHash) :
    verifyEp1ClaimTiling2BalancedPinned bs = false :=
  verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of `verifyEp1ClaimTiling2BalancedPinned`**:
exact top-level Pi type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2BalancedPinned bs = true → P`.

An accepted input decodes to `(vkBytes, claimBytes, compactBytes)` whose `vkBytes` hashes to the
pin of `tools/ep1-tiling2/outer-stark-balanced-lb5.vk` (`"balanced-lb5"`, `logBlowup = 5`,
blowup `32`), whose computed terminal claim bytes `ep1Tiling2OuterClaims claimBytes` equal the
deterministic 4-hop chaining of `(digestBytes pinnedAggrCVkDigest, CertiFri.P3.blake3 (ep1Statement claimBytes))`
through `ep1Tiling2HopPins` and `ep1Tiling2TerminalSpec` (and pass `outerClaimOkTiling2Checked`),
which `outerAcceptsStrict false "balanced-lb5"` accepts, and for which
`TerminalOuterSoundBits124 "balanced-lb5"` holds.

Not covered: the fixed-root hypothesis inside `TerminalOuterSoundBits124`, the semantic link of the
terminal circuit and hops 1 to 3, claim decoding / `ClaimPolicy`, and the `IXSTARK6\0` envelope
header. See the module docstring. -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (CertiFri.P3.blake3 (ep1Statement claimBytes)) = true ∧
      (∃ args rows,
        tiling2ExpectedArgs true ep1Tiling2HopPins
          (digestBytes pinnedAggrCVkDigest)
          (CertiFri.P3.blake3 (ep1Statement claimBytes)) = some args ∧
        tiling2EncodeClaims ep1Tiling2TerminalSpec args = some rows ∧
        ep1Tiling2OuterClaims claimBytes = serializeMultiClaimWords rows) ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec,
    blake3_pure_hash_eq_of_digest_eq hdig, hdig, hacc,
    ep1Tiling2OuterClaims?_eq_some_claims claimBytes,
    ep1Tiling2OuterClaims_ok claimBytes,
    ep1Tiling2OuterClaims_spec claimBytes,
    terminalOuterSoundBits124_of_accepts hacc⟩

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.ep1Tiling2OuterClaims_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Tiling2OuterClaims_ok

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1

end Ix.Cert.MultiStark.OuterCompiled
