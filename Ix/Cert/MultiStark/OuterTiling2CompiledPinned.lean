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
pin, and run the monomorphized strict verifier of the profile (`verifyCompactCompactLb532Strict`,
`verifyCompactBalancedLb532Strict`). Those verifiers read the key from its bytes, so they are the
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
  values (`stark-compact-lb5`, `stark-balanced-lb5`, `stark-zk-compact-lb5`, `stark-zk-balanced-lb5`).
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

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Section 1: Pinned 4-hop `lean-tiling2-v1` outer VK digests -/

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-compact-lb5.vk` (3,414 bytes), the
terminal outer key of `shrinker stark compact-lb5 4 lean-tiling2-v1`.
Hex: `4b44be68708334de802facfb0a3e8949d7ea6fc3f5767eb0cbafe48e543a5405`
(`manifest.json` `entries.stark-compact-lb5.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`ff15dc419cd3735a44ea4b01401c40fbd35a52b1f3b2e92029e32f2a37b6d296`. -/
def pinnedTiling2CompactVkDigest : Digest :=
  ⟨0x68be444b, 0xde348370, 0xfbac2f80, 0x49893e0a,
   0xc36fead7, 0xb07e76f5, 0x8ee4afcb, 0x05543a54⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-balanced-lb5.vk` (3,414 bytes), the
terminal outer key of `shrinker stark balanced-lb5 4 lean-tiling2-v1`.
Hex: `f75a0f2218388ce42fa7301af8253f39a65e8e407aacf42072f262b4f0ea6f4a`
(`manifest.json` `entries.stark-balanced-lb5.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`1b9256881e057e19a7764886b488cafa1088d0c8a6578dbb927dc38c5c02fe80`. -/
def pinnedTiling2BalancedVkDigest : Digest :=
  ⟨0x220f5af7, 0xe48c3818, 0x1a30a72f, 0x393f25f8,
   0x408e5ea6, 0x20f4ac7a, 0xb462f272, 0x4a6feaf0⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk` (3,416 bytes), the
terminal outer key of `shrinker stark-zk compact-lb5 4 lean-tiling2-v1`.
Hex: `5925553b1fff03e5aa553645e378e3cd56e5d8c0ce5040810e489bc406851ef1`
(`manifest.json` `entries.stark-zk-compact-lb5.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`43d97ff0bc20e791a8329ca48829bb40323dbc78d629846398358999d18be5e3`. -/
def pinnedTiling2ZkCompactVkDigest : Digest :=
  ⟨0x3b552559, 0xe503ff1f, 0x453655aa, 0xcde378e3,
   0xc0d8e556, 0x814050ce, 0xc49b480e, 0xf11e8506⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk` (3,416 bytes),
the terminal outer key of `shrinker stark-zk balanced-lb5 4 lean-tiling2-v1`.
Hex: `f6b0c9e7dd4be17a7a62f6a51489b5257189d2079866a5556a234b5737616620`
(`manifest.json` `entries.stark-zk-balanced-lb5.vk_blake3`).
Keys-file `shrinker_vk_digest`:
`a5610a83b31badd328d8e0149ddf69d5352c90a1a2fdfcac009afbde9d9438b2`. -/
def pinnedTiling2ZkBalancedVkDigest : Digest :=
  ⟨0xe7c9b0f6, 0x7ae14bdd, 0xa5f6627a, 0x25b58914,
   0x07d28971, 0x55a56698, 0x574b236a, 0x20666137⟩

/-! ## Section 2: Transparent key-pinning entry points (IxCC style) -/

/-- **Key-pinning compiled Endpoint 1 transparent `"compact"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the length-prefixed `(vkBytes, claimsBytes, compactBytes)`
frame, requires `blake3KeyDigest32 vkBytes == pinnedTiling2CompactVkDigest`, and runs
`verifyCompactCompactLb532Strict` (`rejectInactivePreprocessed := true`). -/
def verifyEp1Tiling2CompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2CompactVkDigest then false
    else verifyCompactCompactLb532Strict vkBytes claimsBytes compactBytes

/-- **Key-pinning compiled Endpoint 1 transparent `"balanced"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the frame, requires
`blake3KeyDigest32 vkBytes == pinnedTiling2BalancedVkDigest`, and runs
`verifyCompactBalancedLb532Strict` (`rejectInactivePreprocessed := true`). -/
def verifyEp1Tiling2BalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2BalancedVkDigest then false
    else verifyCompactBalancedLb532Strict vkBytes claimsBytes compactBytes

/-- Reference specification for `verifyEp1Tiling2CompactPinned`. -/
def verifyEp1Tiling2CompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact-lb5" vkBytes claimsBytes compactBytes

/-- Reference specification for `verifyEp1Tiling2BalancedPinned`. -/
def verifyEp1Tiling2BalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced-lb5" vkBytes claimsBytes compactBytes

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
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true "compact-lb5" vkBytes claimsBytes compactBytes

/-- **Reference key-pinning Endpoint 1 hiding (`--stark-zk`) `"balanced"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes the frame, requires
`Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest`, and runs
`OuterCompact.outerAcceptsStrict true "balanced"`. Not IxCC-compilable (module docstring). -/
def verifyEp1Tiling2ZkBalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2ZkBalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true "balanced-lb5" vkBytes claimsBytes compactBytes

/-! ## Section 4: Exact semantic equality and negative controls -/

/-- **Exact semantic equality (`compact`, 4-hop key-pinned and strict)**:
`verifyEp1Tiling2CompactPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` with
`Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2CompactVkDigest` and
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
    rw [digestBeq_eq, blake3KeyDigest32_eq, verifyCompactCompactLb532Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) <;> rfl

/-- **Exact semantic equality (`balanced`, 4-hop key-pinned and strict)**:
`verifyEp1Tiling2BalancedPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` with
`Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest` and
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
    rw [digestBeq_eq, blake3KeyDigest32_eq, verifyCompactBalancedLb532Strict_eq]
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
