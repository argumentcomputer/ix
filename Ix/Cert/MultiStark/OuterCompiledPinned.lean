import Ix.Cert.MultiStark.OuterCompiled

/-! # Key-Pinning Standalone Endpoint 1 Verifiers (`Ix.Cert.MultiStark.OuterCompiledPinned`)

Self-contained, Mathlib-free, IxCC-compilable **key-pinning** strict outer verifiers for the
shipped 1-hop `compiled-trace-v1` transparent Endpoint 1 presets:
- `"balanced"` (`OuterFriParams::COMPACT_400KB_BALANCED`: `lb=4, q=58, qpow=28, mla=3, lfp=8`),
- `"compact"` (`OuterFriParams::ULTRA_COMPACT_400KB_ZK`: `lb=4, q=55, qpow=30, mla=3, lfp=8`, CLI default).

Every entry point (`verifyEp1BalancedPinned`, `verifyEp1CompactPinned`):
1. Decodes the length-prefixed `(vkBytes, claimsBytes, compactBytes)` frame (`decodeEp1Frame`).
2. Computes the pure-Lean monomorphized plain 32-byte BLAKE3 digest of `vkBytes`
   (`blake3KeyDigest32 vkBytes`, reusing `OuterCompiled.b3HashWith` with zero `UInt64` heap objects
   and zero closures) and rejects any frame whose `vkBytes` does not match the pinned digest
   (`pinnedBalancedVkDigest` / `pinnedCompactVkDigest`).
3. Runs the monomorphized strict outer STARK verifier (`verifyCompactBalanced32Strict` /
   `verifyCompactCompact32Strict`), enforcing `rejectInactivePreprocessed := true`
   (`fixedActiveOk32`) directly inside the compiled binary.

## Relationship to `tools/formal-aiur.keys`
`tools/formal-aiur.keys` commits `shrinker_vk_digest` (`outerShrinkerVkDigest k 0` in
`Ix.Cert.ProgramBridge.ShrinkerVk`), which hashes envelope/policy framing together with
`k.vkDigest` and `k.preprocessedCommit` under `BLAKE3::derive_key("ix/stark-shrinker/aiur-wide/v3/vk")`.
The pinned digests below are the plain 32-byte BLAKE3 digests (`Cryptix.CertiFRI.P3.Blake3.hash` =
`Blake3.Pure.hash`) of the serialized verifying keys `vkBytes = encodeKey k`, where `k` is the outer
key `outerKeyOfCertOf` derives from `Ix.Cert.ProgramBridge.recursionSpec` at entry `0`, and
`outerShrinkerVkDigest k 0` (also recomputed from `decodeKey vkBytes`) is the keys-file line.
`lake exe ep1-pinned-keys` (`Scripts/CheckEp1PinnedKeys.lean`) re-derives both and fails when either
differs, so a rotation of the 1-hop keys fails there until these pins are updated:
- `stark balanced 1 compiled-trace-v1` (558,843 key bytes):
  - `tools/formal-aiur.keys` `shrinker_vk_digest`: `fdac62e509981452a003ee62f1244484bceaf1ff7dd3a74c75b7c1aac25b1c1c`
  - `blake3(vkBytes)` (`pinnedBalancedVkDigest`): `9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a`
- `stark compact 1 compiled-trace-v1` (558,843 key bytes):
  - `tools/formal-aiur.keys` `shrinker_vk_digest`: `62da05ac2f96fe9d98332222f2557c591cfc2a5e0d51bcfcbba1a9f4c235559a`
  - `blake3(vkBytes)` (`pinnedCompactVkDigest`): `e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484`

This module deliberately stays Mathlib-free (importing only `Ix.Cert.MultiStark.OuterCompiled`) so
`ix compile` closure freezing and IxCC grounded ELF compilation remain fast and zero-trust.
Full Route D 124-bit soundness certificates (`verifyEp1BalancedPinned_sound_bits_124_ep1`,
`verifyEp1CompactPinned_sound_bits_124_ep1`) live in `Ix.Cert.MultiStark.OuterCompiledPinnedSound`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Section 1: Pure-Lean Monomorphized Plain BLAKE3 (`blake3KeyDigest32`) -/

/-- Pure-Lean monomorphized plain 32-byte BLAKE3 over `ByteArray` (`iv`, `flags = 0`),
reusing `OuterCompiled.b3HashWith` (zero `UInt64` in heap, zero closures, zero externs). -/
def blake3KeyDigest32 (vkBytes : ByteArray) : Digest :=
  b3HashWith Blake3.iv 0 vkBytes.size (.bytes vkBytes)

/-! ## Section 2: Pinned 1-Hop `compiled-trace-v1` Outer VK Digests & `compactKeyParams` -/

/-- Pinned 32-byte plain BLAKE3 digest of `vkBytes = encodeKey k` (`558,843` bytes) for the
shipped 1-hop `compiled-trace-v1` transparent `"balanced"` (`COMPACT_400KB_BALANCED`) outer VK.
Hex: `9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a`.
Corresponding `tools/formal-aiur.keys` `shrinker_vk_digest`:
`fdac62e509981452a003ee62f1244484bceaf1ff7dd3a74c75b7c1aac25b1c1c`
(checked by `lake exe ep1-pinned-keys`). -/
def pinnedBalancedVkDigest : Digest :=
  ⟨0x7724479f, 0x74e9ec11, 0x8b622873, 0xe5e08b01,
   0x0cfd2547, 0x4e5baae7, 0xfe6d8e9e, 0x2a8e586e⟩

/-- Pinned 32-byte plain BLAKE3 digest of `vkBytes = encodeKey k` (`558,843` bytes) for the
shipped 1-hop `compiled-trace-v1` transparent `"compact"` (`ULTRA_COMPACT_400KB_ZK`) outer VK.
Hex: `e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484`.
Corresponding `tools/formal-aiur.keys` `shrinker_vk_digest`:
`62da05ac2f96fe9d98332222f2557c591cfc2a5e0d51bcfcbba1a9f4c235559a`
(checked by `lake exe ep1-pinned-keys`). -/
def pinnedCompactVkDigest : Digest :=
  ⟨0xdeeab0e7, 0x36894b7a, 0xc709abde, 0x71fc37a2,
   0xc573499e, 0x534570c0, 0x70e325b5, 0x84843baf⟩

/-- Exact key parameters admitted by `OuterCompact.outerAccepts false "compact"`
(`OuterFriParams::ULTRA_COMPACT_400KB_ZK`: `lb=4, q=55, qpow=30, mla=3, lfp=8, stage1Pinning=false`). -/
def compactKeyParams : KeyParams where
  logBlowup := 4
  capHeight := 0
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 55
  commitPowBits := 0
  queryPowBits := 30
  stage1Pinning := false

/-- Exact key parameters admitted by `OuterCompact.outerAccepts false "balanced-lb5"`
(`OuterFriParams::COMPACT_400KB_BALANCED_LB5`: `lb=5, q=45, qpow=28, mla=3, lfp=8, stage1Pinning=false`). -/
def balancedLb5KeyParams : KeyParams where
  logBlowup := 5
  capHeight := 0
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 45
  commitPowBits := 0
  queryPowBits := 28
  stage1Pinning := false

/-- Exact key parameters admitted by `OuterCompact.outerAccepts false "compact-lb5"`
(`OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5`: `lb=5, q=44, qpow=30, mla=3, lfp=8, stage1Pinning=false`). -/
def compactLb5KeyParams : KeyParams where
  logBlowup := 5
  capHeight := 0
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 44
  commitPowBits := 0
  queryPowBits := 30
  stage1Pinning := false

/-! ## Section 3: Strict (`rejectInactivePreprocessed := true`) & Key-Pinning Entry Points -/

/-- Structural-recursion check of `Admissible.fixedActiveOk` for a single shard proof:
every circuit `ci < sys.circuits.size` with a preprocessed commitment index or nonzero
`preprocessedHeight` must be marked active (`active[ci] = true`). -/
def fixedActiveOkLoop32 (sys : System F32 Digest) (active : Array Bool) : Nat → Nat → Bool
  | _, 0 => true
  | ci, rem + 1 =>
    let act := if h : ci < active.size then active[ci] else false
    if act then fixedActiveOkLoop32 sys active (ci + 1) rem
    else
      let hasPrepIdx :=
        if h : ci < sys.preprocessedIndices.size then sys.preprocessedIndices[ci].isSome else false
      let hasPrepH :=
        if h : ci < sys.circuits.size then sys.circuits[ci].preprocessedHeight != 0 else false
      if hasPrepIdx || hasPrepH then false
      else fixedActiveOkLoop32 sys active (ci + 1) rem

/-- Single-shard strict preprocessed-circuit activation check (`Admissible.fixedActiveOk`). -/
def fixedActiveOk32 (sys : System F32 Digest) (p : ShardProof32) : Bool :=
  fixedActiveOkLoop32 sys p.active 0 sys.circuits.size

/-- Shared monomorphized strict transparent Endpoint 1 outer verifier parameterized by the
expected `KeyParams`, enforcing `rejectInactivePreprocessed := true` (`fixedActiveOk32`)
directly inside the compiled binary. -/
def verifyCompactWithParams32Strict (wantParams : KeyParams)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  match readKeyRaw32 vkBytes with
  | none => false
  | some key =>
    if !keyParamsBeq key.params wantParams then false
    else if !keyCheck32 key then false
    else
      match keyToSystem32 key with
      | none => false
      | some sys =>
        match decodeClaims32 claimsBytes, decodeCompactV6_32 key compactBytes with
        | some claims, some p =>
          decide (claims.size ≤ 4) &&
            allClaimsLenLe claims 64 0 claims.size &&
            fixedActiveOk32 sys p &&
            allZeroF32Loop p.openingProof.commitPowWitnesses 0 p.openingProof.commitPowWitnesses.size &&
            verifyTensorMultiArity32 (v6SingleInit32 key) sys claims p
        | _, _ => false

/-- Strict transparent Endpoint 1 compact outer verifier for `"balanced"` (`COMPACT_400KB_BALANCED`),
enforcing `rejectInactivePreprocessed := true`. -/
def verifyCompactBalanced32Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict balancedKeyParams vkBytes claimsBytes compactBytes

/-- Strict transparent Endpoint 1 compact outer verifier for `"compact"` (`ULTRA_COMPACT_400KB_ZK`),
enforcing `rejectInactivePreprocessed := true`. -/
def verifyCompactCompact32Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict compactKeyParams vkBytes claimsBytes compactBytes

/-- Strict transparent Endpoint 1 compact outer verifier for `"balanced-lb5"`
(`COMPACT_400KB_BALANCED_LB5`), enforcing `rejectInactivePreprocessed := true`. -/
def verifyCompactBalancedLb532Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict balancedLb5KeyParams vkBytes claimsBytes compactBytes

/-- Strict transparent Endpoint 1 compact outer verifier for `"compact-lb5"`
(`ULTRA_COMPACT_400KB_ZK_LB5`), enforcing `rejectInactivePreprocessed := true`. -/
def verifyCompactCompactLb532Strict (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  verifyCompactWithParams32Strict compactLb5KeyParams vkBytes claimsBytes compactBytes

/-- **Key-pinning compiled Endpoint 1 transparent `"balanced"` strict outer verifier**:
decodes the length-prefixed `(vkBytes, claimsBytes, compactBytes)` frame, verifies
`blake3KeyDigest32 vkBytes == pinnedBalancedVkDigest`, and runs `verifyCompactBalanced32Strict`. -/
def verifyEp1BalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedBalancedVkDigest then false
    else verifyCompactBalanced32Strict vkBytes claimsBytes compactBytes

/-- **Key-pinning compiled Endpoint 1 transparent `"compact"` (`ULTRA_COMPACT_400KB_ZK`) strict
outer verifier**: decodes the length-prefixed `(vkBytes, claimsBytes, compactBytes)` frame,
verifies `blake3KeyDigest32 vkBytes == pinnedCompactVkDigest`, and runs
`verifyCompactCompact32Strict`. -/
def verifyEp1CompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedCompactVkDigest then false
    else verifyCompactCompact32Strict vkBytes claimsBytes compactBytes

/-- Reference specification for `verifyEp1BalancedPinned`. -/
def verifyEp1BalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedBalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes

/-- Reference specification for `verifyEp1CompactPinned`. -/
def verifyEp1CompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedCompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes

/-! ## Section 4: Exact Semantic Equality Proofs & Negative Controls -/

section PinnedProofs

/-! ### 4.1 Plain BLAKE3 Equality (`blake3KeyDigest32_eq`) -/

private theorem u32_zero_or (x : UInt32) : (0 : UInt32) ||| x = x := by
  apply UInt32.toBitVec_inj.mp
  exact BitVec.zero_or

private theorem u32_or_zero (x : UInt32) : x ||| (0 : UInt32) = x := by
  apply UInt32.toBitVec_inj.mp
  exact BitVec.or_zero

private theorem parentNodeWith_iv_zero (l r : Digest) :
    Blake3.parentNodeWith Blake3.iv 0 l r = Blake3.parentNode l r := by
  unfold Blake3.parentNodeWith Blake3.parentNode
  simp only [u32_or_zero]

private theorem chainBlocksWith_zero (block : Nat → Blake3.Block) (first : Nat) (counter : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      Blake3.chainBlocksWith 0 block first counter count j cv =
        Blake3.chainBlocks block first counter count j cv
  | 0, _, _ => rfl
  | count + 1, j, cv => by
    unfold Blake3.chainBlocksWith Blake3.chainBlocks
    rw [u32_zero_or]
    exact chainBlocksWith_zero block first counter count (j + 1) _

private theorem chunkNodeWith_iv_zero (len : Nat) (block : Nat → Blake3.Block) (chunk : Nat) :
    Blake3.chunkNodeWith Blake3.iv 0 len block chunk = Blake3.chunkNode len block chunk := by
  unfold Blake3.chunkNodeWith Blake3.chunkNode
  dsimp only
  rw [chainBlocksWith_zero, u32_zero_or]

private theorem pushChunkWith_iv_zero :
    ∀ (stack : List Digest) (cv : Digest) (total : Nat),
      Blake3.pushChunkWith Blake3.iv 0 stack cv total = Blake3.pushChunk stack cv total
  | [], _, _ => rfl
  | top :: stack, cv, total => by
    unfold Blake3.pushChunkWith Blake3.pushChunk
    by_cases h : total % 2 = 0
    · simp only [h, ↓reduceIte, parentNodeWith_iv_zero]
      exact pushChunkWith_iv_zero stack _ _
    · simp [h]

private theorem pushChunksWith_iv_zero (len : Nat) (block : Nat → Blake3.Block) :
    ∀ (count chunk : Nat) (stack : List Digest),
      Blake3.pushChunksWith Blake3.iv 0 len block count chunk stack =
        Blake3.pushChunks len block count chunk stack
  | 0, _, _ => rfl
  | count + 1, chunk, stack => by
    unfold Blake3.pushChunksWith Blake3.pushChunks
    rw [chunkNodeWith_iv_zero, pushChunkWith_iv_zero]
    exact pushChunksWith_iv_zero len block count (chunk + 1) _

private theorem finishNodeWith_iv_zero :
    ∀ (stack : List Digest) (node : Blake3.Node),
      (Blake3.finishNodeWith Blake3.iv 0 stack node).rootDigest = Blake3.finish stack node
  | [], _ => rfl
  | top :: stack, node => by
    unfold Blake3.finishNodeWith Blake3.finish
    rw [parentNodeWith_iv_zero]
    exact finishNodeWith_iv_zero stack _

private theorem hashBlocksWith_iv_zero (len : Nat) (block : Nat → Blake3.Block) :
    Blake3.hashBlocksWith Blake3.iv 0 len block = Blake3.hashBlocks len block := by
  unfold Blake3.hashBlocksWith Blake3.rootNodeWith Blake3.hashBlocks
  dsimp only
  rw [pushChunksWith_iv_zero, chunkNodeWith_iv_zero, finishNodeWith_iv_zero]

/-- Exact equality of monomorphized `blake3KeyDigest32` against `Cryptix.CertiFRI.P3.Blake3.hash`. -/
theorem blake3KeyDigest32_eq (vkBytes : ByteArray) :
    blake3KeyDigest32 vkBytes = Blake3.hash vkBytes := by
  unfold blake3KeyDigest32 Blake3.hash
  rw [b3HashWith_eq Blake3.iv 0 vkBytes.size (.bytes vkBytes)
      (Blake3.bytesBlock vkBytes) (b3BlockOf_bytes vkBytes)]
  exact hashBlocksWith_iv_zero vkBytes.size (Blake3.bytesBlock vkBytes)

/-- Exact byte-array equality of `blake3KeyDigest32` against `Cryptix.CertiFRI.P3.blake3`. -/
theorem blake3KeyDigest32_toBytes_eq (vkBytes : ByteArray) :
    digestToBytes (blake3KeyDigest32 vkBytes) = Cryptix.CertiFRI.P3.blake3 vkBytes := by
  unfold Cryptix.CertiFRI.P3.blake3
  rw [digestToBytes_eq, blake3KeyDigest32_eq]

/-! ### 4.2 Strict Preprocessed-Activation Check Equality (`fixedActiveOk32_eq`) -/

private theorem fixedActiveOkLoop32_eq (sys : System Goldilocks Digest) (active : Array Bool) :
    ∀ (rem ci : Nat),
      fixedActiveOkLoop32 (ofSystem sys) active ci rem =
        (List.range' ci rem).all fun idx => active.getD idx false || !Admissible.hasFixed sys idx
  | 0, _ => rfl
  | rem + 1, ci => by
    unfold fixedActiveOkLoop32
    rw [List.range'_succ, List.all_cons]
    have hact : (if h : ci < active.size then active[ci] else false) = active.getD ci false := by
      simp [Array.getD]
    have hpi :
        (if h : ci < (ofSystem sys).preprocessedIndices.size then
          (ofSystem sys).preprocessedIndices[ci].isSome else false) =
        (sys.preprocessedIndices.getD ci none).isSome := by
      change (if h : ci < sys.preprocessedIndices.size then
          sys.preprocessedIndices[ci].isSome else false) = _
      by_cases h : ci < sys.preprocessedIndices.size
      · simp [Array.getD, h]
      · simp [Array.getD, h]
    have hph :
        (if h : ci < (ofSystem sys).circuits.size then
          (ofSystem sys).circuits[ci].preprocessedHeight != 0 else false) =
        ((sys.circuits.getD ci default).preprocessedHeight != 0) := by
      change (if h : ci < (sys.circuits.map ofCircuit).size then
          (sys.circuits.map ofCircuit)[ci].preprocessedHeight != 0 else false) = _
      by_cases h : ci < sys.circuits.size
      · have hm : ci < (sys.circuits.map ofCircuit).size := by simpa using h
        simp only [hm, ↓reduceDIte, Array.getElem_map, Array.getD, h]
        rfl
      · have hm : ¬ (ci < (sys.circuits.map ofCircuit).size) := by simpa using h
        simp only [hm, ↓reduceDIte, Array.getD, h]
        rfl
    rw [hact, hpi, hph]
    change (if active.getD ci false = true then
        fixedActiveOkLoop32 (ofSystem sys) active (ci + 1) rem
      else if Admissible.hasFixed sys ci = true then false
      else fixedActiveOkLoop32 (ofSystem sys) active (ci + 1) rem) = _
    rw [fixedActiveOkLoop32_eq sys active rem (ci + 1)]
    cases active.getD ci false <;> cases Admissible.hasFixed sys ci <;> simp

/-- Exact equality of `fixedActiveOk32` against `Admissible.fixedActiveOk` on `oneShardBatch`. -/
theorem fixedActiveOk32_eq (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : ShardProof) :
    fixedActiveOk32 (ofSystem sys) (ofProof p) =
      Admissible.fixedActiveOk sys (Wire.oneShardBatch claims p).preamble := by
  unfold fixedActiveOk32 Admissible.fixedActiveOk Wire.oneShardBatch
  have hsz : (ofSystem sys).circuits.size = sys.circuits.size := Array.size_map ..
  have hact : (ofProof p).active = p.active := rfl
  rw [hsz, hact, fixedActiveOkLoop32_eq sys p.active sys.circuits.size 0]
  rw [← Array.all_toList, List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  rw [List.range_eq_range']

/-! ### 4.3 Strict Verifier Semantic Equality (`balanced` & `compact`) -/

private theorem verifyCompactWithParams32Strict_eq
    (wantParams : KeyParams) (fri : FriParams) (listSize : Nat)
    (hsp : wantParams.stage1Pinning = false)
    (hch : wantParams.capHeight = 0)
    (hlb : 1 ≤ wantParams.logBlowup)
    (hmla : wantParams.maxLogArity < 2 ^ 64)
    (hcpw : fri.commitPowBits = 0)
    (hqpow : fri.queryPowBits ≠ 0)
    (hma : 1 < fri.maxLogArity)
    (hfriOf : wantParams.toFriParams = fri)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactWithParams32Strict wantParams vkBytes claimsBytes compactBytes =
      ({ fri := fri, bounds := Ix.Cert.MultiStark.OuterCompact.outerBounds,
         listSize := listSize, zk := false, rejectInactivePreprocessed := true } : Profile).verifyCompactSingleBytes
        vkBytes claimsBytes compactBytes := by
  unfold verifyCompactWithParams32Strict Profile.verifyCompactSingleBytes decodeKey
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have ⟨hkey, hkeySmall⟩ := readKeyRaw32_eq vkBytes
  rw [hkey]
  cases hk : Decoder.run Wire.key vkBytes with
  | none => rfl
  | some k =>
    dsimp only [Option.map_some]
    have hkp : (ofKey k).params = k.params := rfl
    rw [hkp]
    cases hparB : keyParamsBeq k.params wantParams with
    | true =>
      have hpar : k.params = wantParams := (keyParamsBeq_eq_true_iff _ _).mp hparB
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsmall := hkeySmall k hk
      rw [keyCheck32_eq k hsmall]
      cases hkc : k.check with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [keyToSystem32_eq k]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          dsimp only [Option.map_some]
          have ⟨_, _, _, hfri, _⟩ := key_toSystem_spec hs
          rw [hpar, hfriOf] at hfri
          simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [decodeClaims32_eq, decodeCompactV6_32_eq k hsmall]
          cases hcl : Wire.decodeClaims claimsBytes with
          | none => rfl
          | some claims =>
            cases hp : Wire.decodeCompactV6 k.compactShape compactBytes with
            | none => rfl
            | some p =>
              dsimp only [Option.map_some]
              have hcpwArr : (ofProof p).openingProof.commitPowWitnesses =
                  p.openingProof.commitPowWitnesses.map ofG := rfl
              rw [hcpwArr, fixedActiveOk32_eq sys claims p]
              simp only [Array.size_map, allClaimsLenLe_eq, allZeroF32Loop_eq]
              unfold Profile.singleCheck Profile.preambleChecks Profile.powWitnessesCanonical
                Profile.verifySingle Profile.multiArity Profile.statementAdmitted
                Admissible.batchCoveredOk Admissible.preambleCoveredOk Wire.oneShardBatch
                Ix.Cert.MultiStark.OuterCompact.outerBounds
              have hqpowB : (fri.queryPowBits != 0) = true := bne_iff_ne.mpr hqpow
              have hcpwB : (fri.commitPowBits != 0) = false := by simp [hcpw]
              have hmaB : decide (1 < fri.maxLogArity) = true := decide_eq_true hma
              have h11 : decide (0 + 1 ≤ 1) = true := rfl
              have h00 : decide (0 ≤ 0) = true := rfl
              simp only [← Array.all_toList, List.all_cons, List.all_nil,
                Bool.and_true, Bool.not_true, Bool.not_false, Bool.true_or,
                Bool.false_or, hcpwB, hqpowB, hmaB, ↓reduceIte]
              simp only [List.size_toArray, List.length_cons, List.length_nil, h11, h00,
                Bool.and_true, Bool.true_and]
              cases hcs1 : decide (claims.size ≤ 4) with
              | false => simp only [Bool.false_and]
              | true =>
                simp only [Bool.true_and]
                cases hcl64 : claims.toList.all (fun c => decide (c.size ≤ 64)) with
                | false => simp only [Bool.false_and]
                | true =>
                  simp only [Bool.true_and]
                  cases hfa : Admissible.fixedActiveOk sys
                      ⟨#[⟨p.active, p.stage1Commit, p.logDegrees, claims⟩], #[]⟩ with
                  | false => simp only [Bool.false_and]
                  | true =>
                    simp only [Bool.true_and]
                    cases hcp : p.openingProof.commitPowWitnesses.toList.all (· == 0) with
                    | false => simp only [Bool.false_and]
                    | true =>
                      simp only [Bool.true_and]
                      have hsysSmall := key_run_systemSmall vkBytes k sys hk
                        (by rw [hpar]; exact hlb) (by rw [hpar]; exact hmla) hs
                      have hcsLt : claims.size < 2 ^ 64 := by
                        have := of_decide_eq_true hcs1; omega
                      have hclLt : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64 := by
                        intro cl hmem
                        rw [List.all_eq_true] at hcl64
                        have := of_decide_eq_true (hcl64 cl hmem); omega
                      rw [v6SingleInit32_eq]
                      exact verifyTensorMultiArity32_eq (v6SingleInit k) sys claims p hsysSmall hcsLt hclLt
    | false =>
      have hpar : k.params ≠ wantParams := fun heq => by
        have := (keyParamsBeq_eq_true_iff _ _).mpr heq; rw [hparB] at this; cases this
      simp only [Bool.not_false, ↓reduceIte]
      cases k.check with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          have hne : sys.fri ≠ fri := by
            intro heq
            apply hpar
            have ⟨hspF, hcap0, _, hfri, _⟩ := key_toSystem_spec hs
            rw [hfri, ← hfriOf] at heq
            cases hkp' : k.params with
            | mk lb ch lfp mla nq cpb qpb sp =>
              cases hwp' : wantParams with
              | mk lb' ch' lfp' mla' nq' cpb' qpb' sp' =>
                rw [hkp'] at hspF hcap0 heq
                rw [hwp'] at hsp hch heq
                dsimp only at hspF hcap0 hsp hch
                unfold KeyParams.toFriParams at heq
                injection heq with h1 h2 h3 h4 h5 h6
                subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                rw [hspF, hsp, hcap0, hch]
          dsimp only
          split
          · rfl
          · contradiction

/-- Exact semantic equality of `verifyCompactBalanced32Strict` against
`OuterCompact.outerAcceptsStrict false "balanced"`. -/
theorem verifyCompactBalanced32Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactBalanced32Strict vkBytes claimsBytes compactBytes =
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced"
        vkBytes claimsBytes compactBytes := by
  unfold verifyCompactBalanced32Strict Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfileStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq balancedKeyParams FriParams.compact400KBBalanced
    Preset.balanced.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-- Exact semantic equality of `verifyCompactCompact32Strict` against
`OuterCompact.outerAcceptsStrict false "compact"`. -/
theorem verifyCompactCompact32Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactCompact32Strict vkBytes claimsBytes compactBytes =
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact"
        vkBytes claimsBytes compactBytes := by
  unfold verifyCompactCompact32Strict Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfileStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq compactKeyParams FriParams.ultraCompact400KBZk
    Preset.ultraZk.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-- Exact semantic equality of `verifyCompactBalancedLb532Strict` against
`OuterCompact.outerAcceptsStrict false "balanced-lb5"`. -/
theorem verifyCompactBalancedLb532Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactBalancedLb532Strict vkBytes claimsBytes compactBytes =
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced-lb5"
        vkBytes claimsBytes compactBytes := by
  unfold verifyCompactBalancedLb532Strict Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfileStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq balancedLb5KeyParams FriParams.compact400KBBalancedLb5
    Preset.balancedLb5.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

/-- Exact semantic equality of `verifyCompactCompactLb532Strict` against
`OuterCompact.outerAcceptsStrict false "compact-lb5"`. -/
theorem verifyCompactCompactLb532Strict_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactCompactLb532Strict vkBytes claimsBytes compactBytes =
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact-lb5"
        vkBytes claimsBytes compactBytes := by
  unfold verifyCompactCompactLb532Strict Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfileStrict
    Ix.Cert.MultiStark.OuterCompact.outerProfile
  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
  exact verifyCompactWithParams32Strict_eq compactLb5KeyParams FriParams.ultraCompact400KBZkLb5
    Preset.ultraZkLb5.listBound rfl rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    vkBytes claimsBytes compactBytes

end PinnedProofs

/-! ### 4.4 Top-Level Key-Pinning Semantic Equality & Negative Controls -/

/-- **Exact semantic equality (`balanced`, key-pinned & strict)**: `verifyEp1BalancedPinned`
accepts `bs` iff `bs` decodes to `(vkBytes, claimsBytes, compactBytes)` with
`Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedBalancedVkDigest` AND
`OuterCompact.outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true`. -/
theorem verifyEp1BalancedPinned_eq :
    ∀ bs : ByteArray, verifyEp1BalancedPinned bs = verifyEp1BalancedPinnedSpec bs := by
  intro bs
  unfold verifyEp1BalancedPinned verifyEp1BalancedPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, verifyCompactBalanced32Strict_eq]
    cases (Blake3.hash vkBytes == pinnedBalancedVkDigest) <;> rfl

/-- **Exact semantic equality (`compact`, key-pinned & strict)**: `verifyEp1CompactPinned`
accepts `bs` iff `bs` decodes to `(vkBytes, claimsBytes, compactBytes)` with
`Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedCompactVkDigest` AND
`OuterCompact.outerAcceptsStrict false "compact" vkBytes claimsBytes compactBytes = true`. -/
theorem verifyEp1CompactPinned_eq :
    ∀ bs : ByteArray, verifyEp1CompactPinned bs = verifyEp1CompactPinnedSpec bs := by
  intro bs
  unfold verifyEp1CompactPinned verifyEp1CompactPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, verifyCompactCompact32Strict_eq]
    cases (Blake3.hash vkBytes == pinnedCompactVkDigest) <;> rfl

/-- **Negative control (`balanced`)**: any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedBalancedVkDigest` is unconditionally rejected by `verifyEp1BalancedPinned`. -/
theorem verifyEp1BalancedPinned_rejects_wrong_vk
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedBalancedVkDigest) :
    verifyEp1BalancedPinned bs = false := by
  rw [verifyEp1BalancedPinned_eq]
  unfold verifyEp1BalancedPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedBalancedVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`balanced`, byte-digest form)**: any frame whose `Cryptix.CertiFRI.P3.blake3 vkBytes`
differs from `pinnedBalancedVkDigest.toBytes` is rejected by `verifyEp1BalancedPinned`. -/
theorem verifyEp1BalancedPinned_rejects_wrong_vk_bytes
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Cryptix.CertiFRI.P3.blake3 vkBytes ≠ pinnedBalancedVkDigest.toBytes) :
    verifyEp1BalancedPinned bs = false :=
  verifyEp1BalancedPinned_rejects_wrong_vk hdec fun heq => hne (congrArg Digest.toBytes heq)

/-- **Negative control (`compact`)**: any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedCompactVkDigest` is unconditionally rejected by `verifyEp1CompactPinned`. -/
theorem verifyEp1CompactPinned_rejects_wrong_vk
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedCompactVkDigest) :
    verifyEp1CompactPinned bs = false := by
  rw [verifyEp1CompactPinned_eq]
  unfold verifyEp1CompactPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedCompactVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`compact`, byte-digest form)**: any frame whose `Cryptix.CertiFRI.P3.blake3 vkBytes`
differs from `pinnedCompactVkDigest.toBytes` is rejected by `verifyEp1CompactPinned`. -/
theorem verifyEp1CompactPinned_rejects_wrong_vk_bytes
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Cryptix.CertiFRI.P3.blake3 vkBytes ≠ pinnedCompactVkDigest.toBytes) :
    verifyEp1CompactPinned bs = false :=
  verifyEp1CompactPinned_rejects_wrong_vk hdec fun heq => hne (congrArg Digest.toBytes heq)

/-- Cross-profile isolation: the pinned `"balanced"` and `"compact"` outer VK digests are distinct,
so neither key-pinning verifier can accept a frame carrying the other profile's VK. -/
theorem pinnedBalancedVkDigest_ne_pinnedCompactVkDigest :
    pinnedBalancedVkDigest ≠ pinnedCompactVkDigest := by
  decide

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.blake3KeyDigest32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3KeyDigest32_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyCompactBalanced32Strict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactBalanced32Strict_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyCompactCompact32Strict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactCompact32Strict_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyCompactBalancedLb532Strict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactBalancedLb532Strict_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyCompactCompactLb532Strict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactCompactLb532Strict_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1CompactPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1BalancedPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1CompactPinned_rejects_wrong_vk

end Ix.Cert.MultiStark.OuterCompiled
