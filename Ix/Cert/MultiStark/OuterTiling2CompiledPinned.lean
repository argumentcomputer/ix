import Ix.Cert.MultiStark.OuterCompiledPinned

/-! # Key-Pinning Endpoint 1 Verifiers for 4-Hop `lean-tiling2-v1` Frames (`Ix.Cert.MultiStark.OuterTiling2CompiledPinned`)

The 4-hop `lean-tiling2-v1` ladder ends in a tiling2 outer circuit (`FixedHop::verify_root`) whose
verifying keys are committed as `tools/ep1-tiling2/outer-<mode>-<profile>.vk` and pinned by the six
`shrinker <mode> <profile> 4 lean-tiling2-v1` lines of `tools/formal-aiur.keys`. This module is the
4-hop counterpart of `Ix.Cert.MultiStark.OuterCompiledPinned` (1-hop `compiled-trace-v1`): for each
of the four `compact` / `balanced` keys it hard-codes the plain BLAKE3 digest of the committed key
bytes and defines the verifier that accepts a frame only under that key.

## The frame
The frame is the one `OuterCompiled.decodeEp1Frame` reads,
`[u32 vkLen][vkBytes][u32 claimsLen][claimsBytes][u32 compactLen][compactBytes]`, with
- `vkBytes`: the committed `outer-<mode>-<profile>.vk` (3,414 bytes transparent, 3,416 hiding);
- `claimsBytes`: the claims of the terminal hop in CertiFRI's claim encoding, which `ix verify`
  recomputes as `serializeMultiClaimWords` of `tiling2EncodeClaims` of `tiling2ExpectedArgs`
  (`OuterCompact.outerClaimOkTiling2Checked` against `tools/ep1-tiling2/outer-meta.json`);
- `compactBytes`: the payload of the `IXSTARK6\0` v3 envelope (after its 143-byte header).

## The two transparent verifiers (`--stark`)
`verifyEp1Tiling2CompactPinned` and `verifyEp1Tiling2BalancedPinned` are the 1-hop pinned
verifiers with another pin: they decode the frame, compare `blake3KeyDigest32 vkBytes` with the
pin, and run the monomorphized strict verifier of the profile (`verifyCompactCompact32Strict`,
`verifyCompactBalanced32Strict`). Those verifiers read the key from its bytes, so they are the
verifier of the tiling2 outer keys as much as of the wide ones (`verifyCompact*32Strict_eq` holds
for every input). No construct is used that the 1-hop verifiers do not use, so IxCC's grounded
`--stdin --rc on --opt` path has nothing new to refuse (inferred from the source; no IxCC compile
of these roots has been run).

## The two hiding verifiers (`--stark-zk`): reference only
`verifyEp1Tiling2ZkCompactPinnedSpec` and `verifyEp1Tiling2ZkBalancedPinnedSpec` are stated over
CertiFRI's reference verifier (`OuterCompact.outerAcceptsStrict true`, that is
`Profile.verifyCompactZkBytes`). They are pure Lean and Lean's own compiler runs them, but they are
**not** IxCC-compilable: no monomorphized twin of the hiding verifier exists (`OuterCompiled` has
none). On the path of `outerAcceptsStrict true profile` the x86 backend's grounded level refuses,
in the order the 1-hop twin had to remove them (`OuterCompiled`, header points 1 to 7):
1. the `String` profile name matched by `outerProfile` (`rt.string`);
2. `Goldilocks` and `UInt64` values of `2^63` or more in heap objects and big `Nat`s in the wire
   decoders (`uLE`, `u64`, `felt`, `sampleBits`), which need `--bignat` (refused at the grounded
   level) or trap as `natOverflow`;
3. well-founded recursion (`Nat.nextPowerOfTwo` in `ZkKey.compactShape`, `Nat.log2`,
   `Goldilocks.invLoop`, `Array.ofFn`, `List.mergeSort`);
4. `Id.run do` / `for` loops and the `Decoder` monad with its `many` combinator (`compactHiding`,
   `decodeCompactWith`, `decodeZkKey`);
5. closures and type-class dictionaries: the hash `G : DomainSep.KeyedInput → Digest` passed to
   `verifyBytesZkSingleOf`, the `Mmcs` records of functions, `FieldOps` instances.
A hiding ELF therefore needs a first-order twin of `Profile.verifyCompactZkBytes` (hiding key and
compact-proof decoders, salted Merkle openings, the hiding verifier with mask and randomizer
columns) with its equality theorem, as `OuterCompiled` supplies for the transparent verifier. The
specifications below fix what that twin has to equal; the soundness theorems in
`OuterTiling2CompiledPinnedSound` are stated over them.

## Relationship to the committed keys
- `tools/ep1-tiling2/manifest.json` records `vk_blake3` of each key file; the pins below are those
  values (`stark-compact`, `stark-balanced`, `stark-zk-compact`, `stark-zk-balanced`).
- `tools/formal-aiur.keys` pins the `shrinker_vk_digest` of the same keys
  (`Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest` / `outerZkTiling2ShrinkerVkDigest` of the
  decoded key, the hop pins and the outer binding of `outer-meta.json`).
- `Scripts/CheckEp1Tiling2PinnedKeys.lean` recomputes both from the committed files, compares them
  with the literals here and with the keys file, and prints the `Digest` literal to paste on a
  mismatch, so a key rotation is re-pinned mechanically.

The `fast` profile has committed keys and no pinned verifier here, as in the 1-hop module.

This module stays Mathlib-free (it imports only `OuterCompiledPinned`). The soundness theorems
live in `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire

/-! ## Section 1: Pinned 4-hop `lean-tiling2-v1` outer VK digests -/

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-compact.vk` (3,414 bytes), the
terminal outer key of `shrinker stark compact 4 lean-tiling2-v1`.
Hex: `cde5d905d8fb15367368ce831b12b03ef9b4c56205d6ca398afbce42d9352889`
(`manifest.json` `entries.stark-compact.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`9f3a4b48cf587d1fb31fe75a7c16e0554f679d4db466a389955a69a41e4a0698`. -/
def pinnedTiling2CompactVkDigest : Digest :=
  ⟨0x05d9e5cd, 0x3615fbd8, 0x83ce6873, 0x3eb0121b,
   0x62c5b4f9, 0x39cad605, 0x42cefb8a, 0x892835d9⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-balanced.vk` (3,414 bytes), the
terminal outer key of `shrinker stark balanced 4 lean-tiling2-v1`.
Hex: `5337669562e0111f4e2844461e00de9d265556ad35b2e328a462050d472d2077`
(`manifest.json` `entries.stark-balanced.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`c9ae3fe119493d797ddf11bbce88652d4ca6493b9b9fb2cc0a536df39d9402c8`. -/
def pinnedTiling2BalancedVkDigest : Digest :=
  ⟨0x95663753, 0x1f11e062, 0x4644284e, 0x9dde001e,
   0xad565526, 0x28e3b235, 0x0d0562a4, 0x77202d47⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-zk-compact.vk` (3,416 bytes), the
terminal outer key of `shrinker stark-zk compact 4 lean-tiling2-v1`.
Hex: `fdab50dea977fcf8e91d8fa2eb51cdcab93c7d19132e2c5e2cbc9d26455d20b6`
(`manifest.json` `entries.stark-zk-compact.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`309b3e89e8bbd1e7c6b87bd4bce420e034e5fc0ef0f880ba5019173ee5570fa3`. -/
def pinnedTiling2ZkCompactVkDigest : Digest :=
  ⟨0xde50abfd, 0xf8fc77a9, 0xa28f1de9, 0xcacd51eb,
   0x197d3cb9, 0x5e2c2e13, 0x269dbc2c, 0xb6205d45⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-zk-balanced.vk` (3,416 bytes),
the terminal outer key of `shrinker stark-zk balanced 4 lean-tiling2-v1`.
Hex: `d83c0a1d3a912305ac58ace6df33821bf2c3f19deedec3a80c3261df061daeb3`
(`manifest.json` `entries.stark-zk-balanced.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`312c66f2c53b2d4ca3e0fbed2350924f8afd8cd2693f4cfa312f85442ea88b07`. -/
def pinnedTiling2ZkBalancedVkDigest : Digest :=
  ⟨0x1d0a3cd8, 0x0523913a, 0xe6ac58ac, 0x1b8233df,
   0x9df1c3f2, 0xa8c3deee, 0xdf61320c, 0xb3ae1d06⟩

/-! ## Section 2: Transparent key-pinning entry points (IxCC style) -/

/-- **Key-pinning compiled Endpoint 1 transparent `"compact"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the length-prefixed `(vkBytes, claimsBytes, compactBytes)`
frame, requires `blake3KeyDigest32 vkBytes == pinnedTiling2CompactVkDigest`, and runs
`verifyCompactCompact32Strict` (`rejectInactivePreprocessed := true`). -/
def verifyEp1Tiling2CompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2CompactVkDigest then false
    else verifyCompactCompact32Strict vkBytes claimsBytes compactBytes

/-- **Key-pinning compiled Endpoint 1 transparent `"balanced"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the frame, requires
`blake3KeyDigest32 vkBytes == pinnedTiling2BalancedVkDigest`, and runs
`verifyCompactBalanced32Strict` (`rejectInactivePreprocessed := true`). -/
def verifyEp1Tiling2BalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2BalancedVkDigest then false
    else verifyCompactBalanced32Strict vkBytes claimsBytes compactBytes

/-- Reference specification for `verifyEp1Tiling2CompactPinned`. -/
def verifyEp1Tiling2CompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes

/-- Reference specification for `verifyEp1Tiling2BalancedPinned`. -/
def verifyEp1Tiling2BalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes

/-! ## Section 3: Hiding key-pinning verifiers (reference specifications only) -/

/-- **Reference key-pinning Endpoint 1 hiding (`--stark-zk`) `"compact"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the frame, requires
`Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest`, and runs CertiFRI's strict hiding verifier
`OuterCompact.outerAcceptsStrict true "compact"`. Not IxCC-compilable (module docstring); a
compiled twin has to equal this function. -/
def verifyEp1Tiling2ZkCompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2ZkCompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true "compact" vkBytes claimsBytes compactBytes

/-- **Reference key-pinning Endpoint 1 hiding (`--stark-zk`) `"balanced"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the frame, requires
`Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest`, and runs
`OuterCompact.outerAcceptsStrict true "balanced"`. Not IxCC-compilable (module docstring). -/
def verifyEp1Tiling2ZkBalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2ZkBalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true "balanced" vkBytes claimsBytes compactBytes

/-! ## Section 4: Exact semantic equality and negative controls -/

/-- **Exact semantic equality (`compact`, 4-hop key-pinned and strict)**:
`verifyEp1Tiling2CompactPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` with
`CertiFri.P3.Blake3.hash vkBytes = pinnedTiling2CompactVkDigest` and
`OuterCompact.outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes = true`. -/
theorem verifyEp1Tiling2CompactPinned_eq :
    ∀ bs : ByteArray, verifyEp1Tiling2CompactPinned bs = verifyEp1Tiling2CompactPinnedSpec bs := by
  intro bs
  unfold verifyEp1Tiling2CompactPinned verifyEp1Tiling2CompactPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, verifyCompactCompact32Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) <;> rfl

/-- **Exact semantic equality (`balanced`, 4-hop key-pinned and strict)**:
`verifyEp1Tiling2BalancedPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` with
`CertiFri.P3.Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest` and
`OuterCompact.outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true`. -/
theorem verifyEp1Tiling2BalancedPinned_eq :
    ∀ bs : ByteArray, verifyEp1Tiling2BalancedPinned bs = verifyEp1Tiling2BalancedPinnedSpec bs := by
  intro bs
  unfold verifyEp1Tiling2BalancedPinned verifyEp1Tiling2BalancedPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, verifyCompactBalanced32Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) <;> rfl

/-- **Negative control (`compact`, 4-hop)**: a frame whose `vkBytes` has a BLAKE3 digest other
than `pinnedTiling2CompactVkDigest` is rejected by `verifyEp1Tiling2CompactPinned`. -/
theorem verifyEp1Tiling2CompactPinned_rejects_wrong_vk
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2CompactVkDigest) :
    verifyEp1Tiling2CompactPinned bs = false := by
  rw [verifyEp1Tiling2CompactPinned_eq]
  unfold verifyEp1Tiling2CompactPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`balanced`, 4-hop)**: a frame whose `vkBytes` has a BLAKE3 digest other
than `pinnedTiling2BalancedVkDigest` is rejected by `verifyEp1Tiling2BalancedPinned`. -/
theorem verifyEp1Tiling2BalancedPinned_rejects_wrong_vk
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2BalancedVkDigest) :
    verifyEp1Tiling2BalancedPinned bs = false := by
  rw [verifyEp1Tiling2BalancedPinned_eq]
  unfold verifyEp1Tiling2BalancedPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (hiding `compact`, 4-hop)**: a frame whose `vkBytes` has a BLAKE3 digest
other than `pinnedTiling2ZkCompactVkDigest` is rejected by `verifyEp1Tiling2ZkCompactPinnedSpec`. -/
theorem verifyEp1Tiling2ZkCompactPinnedSpec_rejects_wrong_vk
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2ZkCompactVkDigest) :
    verifyEp1Tiling2ZkCompactPinnedSpec bs = false := by
  unfold verifyEp1Tiling2ZkCompactPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2ZkCompactVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (hiding `balanced`, 4-hop)**: a frame whose `vkBytes` has a BLAKE3 digest
other than `pinnedTiling2ZkBalancedVkDigest` is rejected by
`verifyEp1Tiling2ZkBalancedPinnedSpec`. -/
theorem verifyEp1Tiling2ZkBalancedPinnedSpec_rejects_wrong_vk
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2ZkBalancedVkDigest) :
    verifyEp1Tiling2ZkBalancedPinnedSpec bs = false := by
  unfold verifyEp1Tiling2ZkBalancedPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2ZkBalancedVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Isolation of the pins: the four 4-hop pins are pairwise distinct, and each transparent 4-hop
pin differs from both 1-hop pins. So no pinned verifier of this module or of `OuterCompiledPinned`
accepts a frame that carries another verifier's key. -/
theorem pinnedTiling2VkDigests_distinct :
    pinnedTiling2CompactVkDigest ≠ pinnedTiling2BalancedVkDigest ∧
    pinnedTiling2CompactVkDigest ≠ pinnedTiling2ZkCompactVkDigest ∧
    pinnedTiling2CompactVkDigest ≠ pinnedTiling2ZkBalancedVkDigest ∧
    pinnedTiling2BalancedVkDigest ≠ pinnedTiling2ZkCompactVkDigest ∧
    pinnedTiling2BalancedVkDigest ≠ pinnedTiling2ZkBalancedVkDigest ∧
    pinnedTiling2ZkCompactVkDigest ≠ pinnedTiling2ZkBalancedVkDigest ∧
    pinnedTiling2CompactVkDigest ≠ pinnedCompactVkDigest ∧
    pinnedTiling2CompactVkDigest ≠ pinnedBalancedVkDigest ∧
    pinnedTiling2BalancedVkDigest ≠ pinnedCompactVkDigest ∧
    pinnedTiling2BalancedVkDigest ≠ pinnedBalancedVkDigest := by
  decide

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_rejects_wrong_vk

end Ix.Cert.MultiStark.OuterCompiled
