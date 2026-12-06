import CertiFriP3.Compact
import CertiFriP3.CompactZk
import CertiFriP3.KeyChecks
import CertiFriP3.ZkKeyChecks

/-! # The Lean verifier of Ix's outer (`IXSTARK6`) proofs (`Ix.Cert.MultiStark.OuterCompact`)

The Endpoint 1 shrinker ships one outer proof per envelope: a single multi-stark proof of the
recursive verifier's execution, under the single-proof transcript
(`System::verify_multiple_claims`) and an outer FRI profile, in the compact encoding of
`crates/stark-shrinker/src/compact_codec.rs`. CertiFRI's `Profile.verifyCompactSingleBytes`
(`CertiFriP3/Compact.lean`) and, for hiding proofs, `Profile.verifyCompactZkBytes`
(`CertiFriP3/CompactZk.lean`) decode those bytes and verify them under the single-proof
transcript. `outerAccepts` runs them under the profile of each outer FRI preset the shrinker
admits, so that `ix verify` decides acceptance of an outer proof with a Lean verifier. This file
and `OuterChecks` state what an accepted proof gives (`outerVerify_hypotheses`,
`outerVerify_compact_hypotheses`); no soundness statement about the outer proof is made here.

The profile of a preset is `outerProfile`: the preset's FRI parameters, its Johnson list bound,
hiding or not, no pinning, and the bounds of one proof of one claim (`outerBounds`). The key, the
claim and the proof bytes are those the Rust verifier of the envelope read
(`Ix.Cli.StarkShrinker.OuterInputs`): the key is derived by the Rust shrinker from the pinned
recursive verifier package, and the claim from the envelope's statement; `ix verify` recomputes the
claim's public arguments from its own digests (`outerClaimOk`).
The hiding key is in the layout of CertiFRI's `decodeZkKey` (`stark_key::try_to_bytes_zk`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire

/-- The bounds of an outer proof: one proof of up to `4` claims of at most `64` field elements
each, no messages. Setting `claims := 4` accommodates both single-claim wide outer proofs and
chunked `W = 8` 3-chunk `LeanTiling2V1` outer proofs; CertiFRI's `KeyChecks.oneShardSysOk`,
`ZkKeyChecks.sysOk`, and `verifyCompactSingleBytes_soundness_ep1*_bits_124` accept `claims = 4`
directly without modifying CertiFRI. The verifier of one proof does not read the row budgets. -/
def outerBounds : BatchBounds where
  shards := 1
  claims := 4
  messages := 0
  len := 64
  rows := 0
  lookupRows := 0

/-- The profile of an outer FRI preset, by the name the shrinker gives it, hiding or not. -/
def outerProfile (zk : Bool) : String → Option Profile
  | "balanced" => some
    { fri := FriParams.compact400KBBalanced, bounds := outerBounds,
      listSize := Preset.balanced.listBound, zk }
  | "fast" => some
    { fri := FriParams.compact400KBFast, bounds := outerBounds,
      listSize := Preset.fast.listBound, zk }
  | "compact" => some
    { fri := FriParams.ultraCompact400KBZk, bounds := outerBounds,
      listSize := Preset.ultraZk.listBound, zk }
  | _ => none

/-- **The Lean acceptance of an outer proof**: under the profile of the named preset,
`Profile.verifyCompactSingleBytes` (transparent) or `Profile.verifyCompactZkBytes` (hiding)
accepts the compact proof bytes for the key and the claim. -/
def outerAccepts (zk : Bool) (profile : String) (key claims proof : ByteArray) : Bool :=
  match outerProfile zk profile with
  | some P =>
    if zk then P.verifyCompactZkBytes key claims proof
    else P.verifyCompactSingleBytes key claims proof
  | none => false

/-- Strict outer FRI profile setting `rejectInactivePreprocessed := true`, required for
multi-circuit Option B (`MixedCompact`) `LeanTiling2V1` outer systems so acceptance automatically
enforces `Admissible.fixedActiveOk` (every preprocessed circuit active).
Option C (`SingleCircuit`) is unconditionally sound even under `outerProfile` via
`trimmed_padded2_request_ne_zero`. -/
def outerProfileStrict (zk : Bool) (profile : String) : Option Profile :=
  (outerProfile zk profile).map fun P => { P with rejectInactivePreprocessed := true }

/-- **Strict Lean acceptance of an outer proof (`rejectInactivePreprocessed := true`)**: fails
closed if any preprocessed circuit is left inactive in the proof (`Admissible.fixedActiveOk`),
discharging Option B (`MixedCompact`) `LeanTiling2V1` soundness unconditionally. -/
def outerAcceptsStrict (zk : Bool) (profile : String) (key claims proof : ByteArray) : Bool :=
  match outerProfileStrict zk profile with
  | some P =>
    if zk then P.verifyCompactZkBytes key claims proof
    else P.verifyCompactSingleBytes key claims proof
  | none => false

/-! ## The claim of an outer proof -/

/-- The eight little-endian `u32` words of a 32-byte digest, as `stark_shrinker::digest_to_vals`
reads them. -/
def digestWords (d : ByteArray) : List Nat :=
  (List.range 8).map fun i =>
    (List.range 4).foldr (fun j acc => acc * 256 + (d.get! (4 * i + j)).toNat) 0

/-- Little-endian 8-byte encoding of a `u64` word. -/
private def encU64Le (n : Nat) : ByteArray :=
  ⟨(List.range 8).toArray.map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩

/-- Serialize a single claim row to bincode `Vec<Vec<Val>>` bytes (`stark_verifier::claims_bytes`). -/
def serializeSingleClaimWords (words : List Nat) : ByteArray :=
  words.foldl (fun acc w => acc ++ encU64Le w) (encU64Le 1 ++ encU64Le words.length)

/-- Serialize multiple claim rows to bincode `Vec<Vec<Val>>` bytes (`stark_verifier::claims_bytes`). -/
def serializeMultiClaimWords (rows : Array (Array Nat)) : ByteArray :=
  rows.foldl (fun acc row =>
    row.foldl (fun a w => a ++ encU64Le w) (acc ++ encU64Le row.size)) (encU64Le rows.size)

/-- Domain separation prefix of `CompressWrap::verify_root` statements
(`crates/stark-verifier/src/compress_wrap.rs::STATEMENT_DOMAIN`). -/
def compressWrapStatementDomain : ByteArray := "ix/compress-wrap/v1\x00".toUTF8

/-- The 16 public Goldilocks arguments of a `CompressWrap` / `FixedHop` statement-root
entrypoint (`Statement::arguments`): `0^8 ++ digestWords(BLAKE3("ix/compress-wrap/v1\0" || vk || claims))`. -/
def compressWrapStatementArgs (vkDigest claimsDigest : ByteArray) : List Nat :=
  let preimage := compressWrapStatementDomain ++ vkDigest ++ claimsDigest
  List.replicate 8 0 ++ digestWords (CertiFri.P3.blake3 preimage)

/-- Pinned narrow claim template for a `LeanTiling2V1` circuit (mirroring
`Tiling2ClaimShape` in `crates/stark-shrinker/src/tiling2_backend.rs`).
Pins the exact shard width `W`, per-chunk `bus_code` (slot 0), `root_key` (slot 1 for chunked
claims), and row count. -/
structure Tiling2ClaimSpec where
  shardWidth : Nat
  requestTemplate : Array (Array Nat)
  deriving BEq, DecidableEq, Repr

private def splitChunksAux (per : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs => xs.take per :: splitChunksAux per fuel (xs.drop per)

/-- Deterministically reconstruct the exact narrow claim rows for `(spec, args)`
(mirroring `Tiling2ClaimShape::encode_claims` in `crates/stark-shrinker/src/tiling2_backend.rs`). -/
def tiling2EncodeClaims (spec : Tiling2ClaimSpec) (args : List Nat) :
    Option (Array (Array Nat)) :=
  if spec.requestTemplate.isEmpty then none
  else if spec.requestTemplate.size == 1 && args.length < spec.shardWidth then
    let tmpl := spec.requestTemplate.getD 0 #[]
    if tmpl.size < 1 + args.length then none
    else
      let padLen := tmpl.size - 1 - args.length
      let row := #[tmpl.getD 0 0] ++ args.toArray ++ Array.replicate padLen 0
      some #[row]
  else if spec.shardWidth < 4 || outerBounds.claims < spec.requestTemplate.size then
    none
  else
    let per := spec.shardWidth - 2
    let chunks := splitChunksAux per (args.length + 1) args
    if chunks.length != spec.requestTemplate.size then none
    else
      let rootKey := (spec.requestTemplate.getD 0 #[]).getD 1 0
      let validTmpls := spec.requestTemplate.all fun tmpl =>
        tmpl.size == spec.shardWidth && tmpl.getD 1 0 == rootKey
      if !validTmpls then none
      else
        let rows := (chunks.toArray.zip spec.requestTemplate).map fun (chunk, tmpl) =>
          let padLen := per - chunk.length
          #[tmpl.getD 0 0, tmpl.getD 1 0] ++ chunk.toArray ++ Array.replicate padLen 0
        some rows

/-- A pinned predecessor hop for multi-hop (`hops ∈ 2..=4`) `LeanTiling2V1` statement chaining
(mirroring `HopPin` in `crates/stark-shrinker/src/aiur_shrinker.rs`). When `tiling2Spec?` is
`none`, the hop emits a standard 18-word wide `CompressWrap` claim; when `some spec`, the hop
is an intermediate `LeanTiling2V1` prover emitting `tiling2EncodeClaims spec args`. -/
structure OuterHopPin where
  vkDigest : ByteArray
  entryCallChannel : Nat
  entryFnIndex : Nat
  tiling2Spec? : Option Tiling2ClaimSpec := none
  deriving BEq

/-- Fail-closed multi-hop statement chaining (`1..=4` hops, exact byte-for-byte Lean mirror of
`stark_shrinker::chain_hop_statements_checked`):
* checks canonical Goldilocks word bounds (`< Goldilocks.order`) on every wide header and every
  `tiling2Spec?` template entry;
* when `tiling2Spec? = some spec`, verifies `spec.requestTemplate` is non-empty, its primary header
  words `(row0[0], row0[1])` match `(pin.entryCallChannel, pin.entryFnIndex)`, and
  `tiling2EncodeClaims spec args` succeeds before hashing `serializeMultiClaimWords`. -/
def chainHopStatementsChecked (hopPins : List OuterHopPin) (rootVk rootClaims : ByteArray) :
    Option (ByteArray × ByteArray) :=
  hopPins.foldlM (fun (curVk, curClaims) pin =>
    let args := compressWrapStatementArgs curVk curClaims
    match pin.tiling2Spec? with
    | none =>
      if Goldilocks.order ≤ pin.entryCallChannel || Goldilocks.order ≤ pin.entryFnIndex then none
      else
        let claimBytes := serializeSingleClaimWords ([pin.entryCallChannel, pin.entryFnIndex] ++ args)
        some (pin.vkDigest, CertiFri.P3.blake3 claimBytes)
    | some spec =>
      if spec.requestTemplate.isEmpty then none
      else
        let row0 := spec.requestTemplate.getD 0 #[]
        let w0 := row0.getD 0 0
        let w1 := row0.getD 1 0
        let wordsCanonical := spec.requestTemplate.all fun row =>
          row.all fun w => w < Goldilocks.order
        if !wordsCanonical || pin.entryCallChannel != w0 || pin.entryFnIndex != w1 then none
        else
          (tiling2EncodeClaims spec args).map fun rows =>
            (pin.vkDigest, CertiFri.P3.blake3 (serializeMultiClaimWords rows))) (rootVk, rootClaims)

/-- Expected 16 public Goldilocks arguments for a `LeanTiling2V1` outer circuit across `1..=4`
hops. Multi-hop (`!hopPins.isEmpty`) requires `statementRoot = true`, matching
`AiurTiling2Verifier::from_pinned_vk` (`aiur_shrinker.rs:3013`). -/
def tiling2ExpectedArgs (statementRoot : Bool) (hopPins : List OuterHopPin)
    (innerVk stmt : ByteArray) : Option (List Nat) :=
  if innerVk.size != 32 || stmt.size != 32 then none
  else if !hopPins.all (fun p => p.vkDigest.size == 32) then none
  else if !hopPins.isEmpty && !statementRoot then none
  else
    (chainHopStatementsChecked hopPins innerVk stmt).map fun (effVk, effStmt) =>
      if statementRoot then compressWrapStatementArgs effVk effStmt
      else digestWords effVk ++ digestWords effStmt

/-- **Full checked `LeanTiling2V1` outer claim check (1..4 hops, chunked or unchunked):**
deterministically chains `(innerVk, stmt)` through `hopPins`, encodes the exact expected narrow
claim rows from the pinned `Tiling2ClaimSpec` (pinning `bus_code` in slot 0, `root_key` in slot 1,
all 16 public argument words, and exact zero padding on every trailing slot), and requires
exact equality with `decodeClaims claims`. -/
def outerClaimOkTiling2Checked (spec : Tiling2ClaimSpec) (statementRoot : Bool)
    (hopPins : List OuterHopPin) (claims innerVk stmt : ByteArray) : Bool :=
  match tiling2ExpectedArgs statementRoot hopPins innerVk stmt with
  | none => false
  | some expectedArgs =>
    match tiling2EncodeClaims spec expectedArgs, CertiFri.P3.Wire.decodeClaims claims with
    | some expectedRows, some decoded =>
      decoded.map (fun r => r.map fun x => x.val.toNat) == expectedRows
    | _, _ => false

/-- Standard single-claim wide outer claim check: one claim of 18 or 19 words with call channel
word `0` equal to `1` (`Aiur.functionChannel.n`) and public arguments (words `2` to `17`)
matching `digestWords innerVk ++ digestWords stmt`. -/
def outerClaimOkWide (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    match CertiFri.P3.Wire.decodeClaims claims with
    | some #[c] =>
      (c.size == 18 || c.size == 19) &&
        ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
        ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
          digestWords innerVk ++ digestWords stmt
    | _ => false

/-- Extract concatenated payload words from a chunked `LeanTiling2V1` multi-claim
(e.g. 3 chunks of width `W = 8`: `[bus_code_c, root_key, chunk_words...]`). Every chunk must
have uniform width `w ≥ 4`, nonzero pairwise-distinct `bus_code`s in slot 0, and identical
`root_key` in slot 1, with `2 ≤ cs.size ≤ outerBounds.claims`. -/
def tiling2ChunkedPayloadWords (cs : Array (Array Goldilocks)) : Option (List Nat) :=
  if cs.size < 2 ∨ outerBounds.claims < cs.size then none
  else
    let w := (cs.getD 0 #[]).size
    if w < 4 then none
    else
      let zero := Goldilocks.ofNat 0
      let rootKey := ((cs.getD 0 #[]).getD 1 zero).val.toNat
      let busCodes := cs.toList.map fun c => (c.getD 0 zero).val.toNat
      let busCodesDistinct := busCodes.eraseDups.length == busCodes.length
      let busCodesNonzero := busCodes.all (· != 0)
      if busCodesNonzero && busCodesDistinct &&
          (cs.all fun c => c.size == w && (c.getD 1 zero).val.toNat == rootKey) then
        some (cs.toList.flatMap fun c => (c.extract 2 w).toList.map fun x => x.val.toNat)
      else none

/-- **3-argument fallback claim check for 1-hop chunked `LeanTiling2V1` outer claims**
(`2 ≤ cs.size ≤ 4`, e.g. `W = 8` 3-chunk Option B / Option C): checks uniform width, nonzero
distinct chunk `bus_code`s, consistent `root_key` across chunks, exact 16-word payload prefix
`digestWords innerVk ++ digestWords stmt`, and exact zero padding on ALL trailing words
(`words.drop 16`).

**Trusted-reconstructor invariant:** this 3-argument check does not receive a `Tiling2ClaimSpec`
or `OuterHopPin` list, so it relies on `claims` having been deterministically reconstructed by the
pinned Rust verifier (`Tiling2ClaimShape::encode_claims`) against a pinned outer VK. It NEVER
accepts single-claim `#[c]` proofs (avoiding offset ambiguity with `outerClaimOkWide`). Callers
with a pinned `Tiling2ClaimSpec` or multi-hop (`hops ≥ 2`) chains MUST use
`outerClaimOkTiling2Checked`. -/
def outerClaimOkTiling2 (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    let expected := digestWords innerVk ++ digestWords stmt
    match CertiFri.P3.Wire.decodeClaims claims with
    | some cs =>
      match tiling2ChunkedPayloadWords cs with
      | some words =>
        decide (16 ≤ words.length) && words.take 16 == expected &&
          (words.drop 16).all (· == 0)
      | none => false
    | none => false

/-- **The 3-argument claim check of an outer proof**: dispatches disjointly by claim count —
single-claim (`#[c]`) proofs are checked ONLY by `outerClaimOkWide` (never shifting offsets
`2..17` vs `1..16`), and chunked multi-claim (`2 ≤ cs.size ≤ 4`) proofs are checked ONLY by
`outerClaimOkTiling2`. For pinned `LeanTiling2V1` claim-shape/entrypoint binding and multi-hop
(`2..=4`) statement chaining, use `outerClaimOkTiling2Checked`. -/
def outerClaimOk (claims innerVk stmt : ByteArray) : Bool :=
  match CertiFri.P3.Wire.decodeClaims claims with
  | some #[_] => outerClaimOkWide claims innerVk stmt
  | some cs =>
    if 2 ≤ cs.size then outerClaimOkTiling2 claims innerVk stmt else false
  | none => false

/-! ## The key check of an outer key -/

/-- The preset of the bundled key checkers an outer FRI preset is proved at. -/
def outerPreset : String → Option Preset
  | "balanced" => some .balanced
  | "fast" => some .fast
  | "compact" => some .ultraZk
  | _ => none

/-- The `u32` at byte `pos`, little-endian. -/
private def readU32 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 4 ≤ b.size then
    some ((List.range 4).foldr (fun i acc => acc * 256 + (b.get! (pos + i)).toNat) 0)
  else none

/-- The `u64` at byte `pos`, little-endian. -/
private def readU64 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 8 ≤ b.size then
    some ((List.range 8).foldr (fun i acc => acc * 256 + (b.get! (pos + i)).toNat) 0)
  else none

/-- The rows of one fixed trace from byte `pos`: `rows` rows of `width` canonical values. -/
private def readRows (b : ByteArray) (rows width : Nat) (pos : Nat) :
    Option (Array (Array Goldilocks) × Nat) := do
  let mut out : Array (Array Goldilocks) := Array.mkEmpty rows
  let mut p := pos
  for _ in [0:rows] do
    let mut row : Array Goldilocks := Array.mkEmpty width
    for _ in [0:width] do
      let v ← readU64 b p
      if Goldilocks.order ≤ v then none
      row := row.push (Goldilocks.ofNat v)
      p := p + 8
    out := out.push row
  return (out, p)

/-- **The fixed traces of an outer system** from their bytes (`stark_shrinker::fixed_trace_bytes`):
the circuit count, then per circuit its row count, its width and its rows of canonical values. -/
def fixedTraceOfBytes (b : ByteArray) : Option (FixedKeygen.FixedTrace Goldilocks) := do
  let n ← readU32 b 0
  let mut T : FixedKeygen.FixedTrace Goldilocks := Array.mkEmpty n
  let mut p := 4
  for _ in [0:n] do
    let rows ← readU32 b p
    let width ← readU32 b (p + 4)
    let (t, p') ← readRows b rows width (p + 8)
    T := T.push t
    p := p'
  if p != b.size then none
  return T

/-- **The key check of an outer key**: CertiFRI's bundled checker of the one-shard theorems
under the profile of the named preset, with balance in the field and plain constraints:
`Profile.keyChecksOneShardImported` on the key bytes and the outer system's fixed traces, which
recomputes the key's root from them, or `keyChecksOneShardNoFixed` for a key without a commitment
to fixed traces. Hiding keys fail it; theirs is
`outerZkKeyCheck` (`OuterZkCompact`). -/
def outerKeyCheck (zk : Bool) (profile : String) (key fixed : ByteArray) : Bool :=
  !zk &&
    match outerProfile false profile, outerPreset profile, decodeKey key with
    | some P, some pre, some k =>
      if k.preprocessedCommit.isNone then P.keyChecksOneShardNoFixed pre k true
      else
        match fixedTraceOfBytes fixed with
        | some T => P.keyChecksOneShardImported pre key T false true
        | none => false
    | _, _, _ => false

/-- **What `ix verify` establishes of a transparent outer proof**: when the Lean verifier accepts
it (`outerAccepts`) and the outer key passes `outerKeyCheck`, the profile is that of a preset,
`Profile.verifyCompactSingleBytes` accepts, and CertiFRI's bundled checker returns `true` on the
key, either `keyChecksOneShardImported` on the fixed traces the Rust shrinker handed over or
`keyChecksOneShardNoFixed`. CertiFRI's `keyChecksOneShardImported_spec` turns the checker into the
key hypotheses of its compact single-proof theorems. -/
theorem outerVerify_hypotheses {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P pre k, outerProfile false profile = some P ∧ outerPreset profile = some pre ∧
      decodeKey key = some k ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      (P.keyChecksOneShardNoFixed pre k true = true ∨
        ∃ T, fixedTraceOfBytes fixed = some T ∧
          P.keyChecksOneShardImported pre key T false true = true) := by
  unfold outerAccepts at h
  unfold outerKeyCheck at hk
  simp only [Bool.not_false, Bool.true_and] at hk
  cases hP : outerProfile false profile with
  | none => simp [hP] at h
  | some P =>
    simp only [hP, Bool.false_eq_true, ↓reduceIte] at h
    cases hpre : outerPreset profile with
    | none => simp [hP, hpre] at hk
    | some pre =>
      cases hd : decodeKey key with
      | none => simp [hP, hpre, hd] at hk
      | some k =>
        simp only [hP, hpre, hd] at hk
        refine ⟨P, pre, k, rfl, rfl, rfl, h, ?_⟩
        split at hk
        · exact Or.inl hk
        · cases hT : fixedTraceOfBytes fixed with
          | none => simp [hT] at hk
          | some T =>
            simp only [hT] at hk
            exact Or.inr ⟨T, rfl, hk⟩

/-! ## Pinned-VK structural outer key checks (Decision #7)

For large (`~2^23`-row) `LeanTiling2V1` outer systems, recomputing `FixedKeygen.fixedRoot` or
`KeygenZk.fixedRootZk` in pure Lean at verify time is infeasible. The pinned-VK structural
checkers below run every structural, wire, admissibility, numeric-bound, preset, and gate check
(`decodeKey`/`decodeZkKey`, `toSystem`, `wireOk`, `check`, `oneShardSysOk`/`ZkKeyChecks.sysOk`,
`oneShardGateOk`/`ZkKeyChecks.gateOk`, and fixed-trace metadata bounds) on the compact pinned
verifying key WITHOUT live pure-Lean `fixedRoot` recomputation; the fixed-trace Merkle root in
the pinned VK is certified offline. -/

/-- Structural fixed-trace metadata check for a pinned outer key, without requiring the full
fixed-trace matrix bytes or live `FixedKeygen.fixedRoot` recomputation. -/
def pinnedFixedMetaOk {D : Type} (sys : System Goldilocks D) (commit : Option (Array Digest)) :
    Bool :=
  decide (sys.preprocessedIndices.size ≤ sys.circuits.size)
    && (List.range sys.circuits.size).all (fun ci =>
      if (sys.preprocessedIndices.getD ci none).isSome then
        let h := (sys.circuits.getD ci default).preprocessedHeight
        decide (0 < h) && h == 2 ^ Nat.log2 h
          && decide (Nat.log2 h + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
      else true)
    && match commit with
       | none => sys.preprocessedIndices.all Option.isNone
       | some cap => cap.size == 1 && ZkKeyChecks.hasFixed sys

/-- **Pinned-VK structural key check for a transparent outer key**: runs `decodeKey`, `toSystem`,
`k.wireOk`, `k.check`, `pinnedFixedMetaOk`, `KeyChecks.oneShardSysOk`, and
`KeyChecks.oneShardGateOk` without live pure-Lean `FixedKeygen.fixedRoot` recomputation. -/
def outerKeyCheckPinnedVk (profile : String) (key : ByteArray) : Bool :=
  match outerProfile false profile, outerPreset profile, decodeKey key with
  | some P, some pre, some k =>
    match k.toSystem with
    | none => false
    | some sys =>
      k.wireOk && k.check && pinnedFixedMetaOk sys k.preprocessedCommit
        && KeyChecks.oneShardSysOk P pre sys false true
        && KeyChecks.oneShardGateOk P sys
  | _, _, _ => false

/-- **Pinned-VK structural key check for a hiding (`--stark-zk`) outer key**: runs `decodeZkKey`,
`toSystem`, wire/range checks, `k.check`, `ZkKeyChecks.hasFixed`,
`pinnedFixedMetaOk (ZkKeyChecks.zkFixedView sys)`, `ZkKeyChecks.sysOk`, and `ZkKeyChecks.gateOk`
without live pure-Lean `KeygenZk.fixedRootZk` recomputation. -/
def outerZkKeyCheckPinnedVk (profile : String) (key : ByteArray) : Bool :=
  let pre? : Option HidingPreset := match profile with
    | "balanced" => some .balanced
    | "fast" => some .fast
    | "compact" => some .ultra
    | _ => none
  match outerProfile true profile, pre?, decodeZkKey key with
  | some P, some pre, some k =>
    match k.toSystem with
    | none => false
    | some sys =>
      k.key.wireOk && decide (k.randomizerWidth < 65536) && decide (k.minLogDegree < 65536)
        && k.check && ZkKeyChecks.hasFixed sys
        && pinnedFixedMetaOk (ZkKeyChecks.zkFixedView sys) k.key.preprocessedCommit
        && ZkKeyChecks.sysOk P pre k sys false true
        && ZkKeyChecks.gateOk P sys
  | _, _, _ => false

/-- Pinned-VK structural outer key check dispatching by hiding mode. -/
def outerKeyChecksPinnedVk (zk : Bool) (profile : String) (key : ByteArray) : Bool :=
  if zk then outerZkKeyCheckPinnedVk profile key else outerKeyCheckPinnedVk profile key

/-- Specification of `outerKeyCheckPinnedVk`: every structural, wire, preset, admissibility,
numeric-bound, and gate check holds of the decoded key and system (with fixed-trace root
certification performed offline for the pinned VK). -/
theorem outerKeyCheckPinnedVk_spec {profile : String} {key : ByteArray}
    (hk : outerKeyCheckPinnedVk profile key = true) :
    ∃ P pre k sys, outerProfile false profile = some P ∧ outerPreset profile = some pre ∧
      decodeKey key = some k ∧ k.toSystem = some sys ∧
      k.wireOk = true ∧ k.check = true ∧ pinnedFixedMetaOk sys k.preprocessedCommit = true ∧
      KeyChecks.oneShardSysOk P pre sys false true = true ∧
      KeyChecks.oneShardGateOk P sys = true := by
  unfold outerKeyCheckPinnedVk at hk
  cases hP : outerProfile false profile with
  | none => simp [hP] at hk
  | some P =>
    cases hpre : outerPreset profile with
    | none => simp [hP, hpre] at hk
    | some pre =>
      cases hd : decodeKey key with
      | none => simp [hP, hpre, hd] at hk
      | some k =>
        simp only [hP, hpre, hd] at hk
        cases hs : k.toSystem with
        | none => simp [hs] at hk
        | some sys =>
          simp only [hs, Bool.and_eq_true] at hk
          obtain ⟨⟨⟨⟨hw, hck⟩, hmeta⟩, hsys⟩, hgate⟩ := hk
          exact ⟨P, pre, k, sys, rfl, rfl, rfl, hs, hw, hck, hmeta, hsys, hgate⟩

/-- Specification of `outerZkKeyCheckPinnedVk`: every structural, wire, hiding-preset,
admissibility, numeric-bound, and gate check holds of the decoded hiding key and system (with
hiding fixed-trace root certification performed offline for the pinned VK). -/
theorem outerZkKeyCheckPinnedVk_spec {profile : String} {key : ByteArray}
    (hk : outerZkKeyCheckPinnedVk profile key = true) :
    ∃ P pre k sys, outerProfile true profile = some P ∧
      decodeZkKey key = some k ∧ k.toSystem = some sys ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ ZkKeyChecks.hasFixed sys = true ∧
      pinnedFixedMetaOk (ZkKeyChecks.zkFixedView sys) k.key.preprocessedCommit = true ∧
      ZkKeyChecks.sysOk P pre k sys false true = true ∧
      ZkKeyChecks.gateOk P sys = true := by
  unfold outerZkKeyCheckPinnedVk at hk
  cases hP : outerProfile true profile with
  | none => simp [hP] at hk
  | some P =>
    cases hpre : (match profile with
      | "balanced" => some HidingPreset.balanced
      | "fast" => some HidingPreset.fast
      | "compact" => some HidingPreset.ultra
      | _ => none) with
    | none => simp [hP, hpre] at hk
    | some pre =>
      cases hd : decodeZkKey key with
      | none => simp [hP, hpre, hd] at hk
      | some k =>
        simp only [hP, hpre, hd] at hk
        cases hs : k.toSystem with
        | none => simp [hs] at hk
        | some sys =>
          simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at hk
          obtain ⟨⟨⟨⟨⟨⟨⟨hw, hrw⟩, hmld⟩, hck⟩, hfix⟩, hmeta⟩, hsys⟩, hgate⟩ := hk
          exact ⟨P, pre, k, sys, rfl, rfl, hs, hw, hrw, hmld, hck, hfix, hmeta, hsys, hgate⟩

end Ix.Cert.MultiStark.OuterCompact
