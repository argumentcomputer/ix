import Cryptix.CertiFRI.P3.Compact
import Cryptix.CertiFRI.P3.CompactZk
import Cryptix.CertiFRI.P3.KeyChecks
import Cryptix.CertiFRI.P3.ZkKeyChecks

/-! # The Lean verifier of Ix's outer (`IXSTARK6`) proofs (`Ix.Cert.MultiStark.OuterCompact`)

The Endpoint 1 shrinker ships one outer proof per envelope: a single multi-stark proof of the
recursive verifier's execution, under the single-proof transcript
(`System::verify_multiple_claims`) and an outer FRI profile, in the compact encoding of
`crates/stark-shrinker/src/compact_codec.rs`. CertiFRI's `Profile.verifyCompactSingleBytes`
(`Cryptix.CertiFRI.P3/Compact.lean`) and, for hiding proofs, `Profile.verifyCompactZkBytes`
(`Cryptix.CertiFRI.P3/CompactZk.lean`) decode those bytes and verify them under the single-proof
transcript. `outerAccepts` runs them under the profile of each outer FRI preset the shrinker
admits, and `outerAcceptsStrict` (executed by `ix verify` via `Ix.Cli.BatchVerifierLean`) enables
`rejectInactivePreprocessed := true` so multi-circuit Option B (`MixedCompact`) `LeanTiling2V1`
outer proofs enforce `Admissible.fixedActiveOk` automatically. This file and `OuterChecks` state
what an accepted proof gives (`outerVerify_hypotheses`, `outerVerify_compact_hypotheses`), prove
specifications for the wide and `1..=8`-hop `LeanTiling2V1` claim validators (`outerClaimOkWide`,
`outerClaimOkTiling2`, `outerClaimOkTiling2Checked`), and provide both live-`fixed` (`outerKeyCheck`)
and pinned-VK structural (`outerKeyCheckPinnedVk` / `outerZkKeyCheckPinnedVk`) outer key checks;
soundness statements live in `OuterSound`, `OuterZkSound`, `OuterCompiledSound`, and
`Ix.Cert.ProgramBridge.OuterTiling2Sound`.

The profile of a preset is `outerProfile` (strict: `outerProfileStrict`): the preset's FRI
parameters, its Johnson list bound, hiding or not, no pinning, and the bounds of one proof of up
to `4` claims (`outerBounds`). The key, the claim, and the proof bytes are those the Rust verifier
of the envelope read (`Ix.Cli.StarkShrinker.OuterInputs`): the key comes from the pinned recursive
verifier package (or pinned compact outer VK for `LeanTiling2V1`), and the claim from the
envelope's statement; `ix verify` checks the claim's public arguments against its own digests via
`outerClaimOk` (1-hop wide / fallback) or `outerClaimOkTiling2Checked` (`1..=8`-hop pinned
`LeanTiling2V1`). The hiding key is in the layout of CertiFRI's `decodeZkKey`
(`stark_key::try_to_bytes_zk`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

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
  | "balanced-lb5" => some
    { fri := FriParams.compact400KBBalancedLb5, bounds := outerBounds,
      listSize := Preset.balancedLb5.listBound, zk }
  | "fast-lb5" => some
    { fri := FriParams.compact400KBFastLb5, bounds := outerBounds,
      listSize := Preset.fastLb5.listBound, zk }
  | "compact-lb5" => some
    { fri := FriParams.ultraCompact400KBZkLb5, bounds := outerBounds,
      listSize := Preset.ultraZkLb5.listBound, zk }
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
  List.replicate 8 0 ++ digestWords (Cryptix.CertiFRI.P3.blake3 preimage)

/-- Pinned narrow claim template for a `LeanTiling2V1` circuit (mirroring
`Tiling2ClaimShape` in `crates/stark-shrinker/src/tiling2_backend.rs`).
Pins the exact shard width `W`, per-chunk `bus_code` (slot 0), `root_key` (slot 1 for chunked
claims), and row count. -/
structure Tiling2ClaimSpec where
  shardWidth : Nat
  requestTemplate : Array (Array Nat)
  deriving BEq, DecidableEq, Repr

def splitChunksAux (per : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs => xs.take per :: splitChunksAux per fuel (xs.drop per)

/-- Deterministically reconstruct the exact narrow claim rows for `(spec, args)`
(mirroring `Tiling2ClaimShape::encode_claims` in `crates/stark-shrinker/src/tiling2_backend.rs`),
enforcing nonzero pairwise-distinct `bus_code`s and uniform chunk `root_key`s. -/
def tiling2EncodeClaims (spec : Tiling2ClaimSpec) (args : List Nat) :
    Option (Array (Array Nat)) :=
  if spec.requestTemplate.isEmpty then none
  else if spec.requestTemplate.size == 1 && args.length < spec.shardWidth then
    let tmpl := spec.requestTemplate.getD 0 #[]
    if tmpl.size < 1 + args.length then none
    else if tmpl.getD 0 0 == 0 then none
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
      let busCodes := spec.requestTemplate.toList.map fun tmpl => tmpl.getD 0 0
      let validBusCodes := busCodes.all (· != 0) && busCodes.eraseDups.length == busCodes.length
      if !validTmpls then none
      else if !validBusCodes then none
      else
        let rows := (chunks.toArray.zip spec.requestTemplate).map fun (chunk, tmpl) =>
          let padLen := per - chunk.length
          #[tmpl.getD 0 0, tmpl.getD 1 0] ++ chunk.toArray ++ Array.replicate padLen 0
        some rows

/-- A pinned predecessor hop for multi-hop (`hops ∈ 2..=8`) `LeanTiling2V1` statement chaining
(mirroring `HopPin` in `crates/stark-shrinker/src/aiur_shrinker.rs`). When `tiling2Spec?` is
`none`, the hop emits a standard 18-word wide `CompressWrap` claim; when `some spec`, the hop
is an intermediate `LeanTiling2V1` prover emitting `tiling2EncodeClaims spec args`. -/
structure OuterHopPin where
  vkDigest : ByteArray
  entryCallChannel : Nat
  entryFnIndex : Nat
  tiling2Spec? : Option Tiling2ClaimSpec := none
  deriving BEq

/-- Fail-closed multi-hop statement chaining (`1..=8` hops, exact byte-for-byte Lean mirror of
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
        some (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 claimBytes)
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
            (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 (serializeMultiClaimWords rows))) (rootVk, rootClaims)

/-- Expected 16 public Goldilocks arguments for a `LeanTiling2V1` outer circuit across `1..=8`
hops. Multi-hop (`!hopPins.isEmpty`) requires `statementRoot = true`, matching
`AiurTiling2Verifier::from_pinned_vk` (`crates/stark-shrinker/src/aiur_shrinker.rs`). -/
def tiling2ExpectedArgs (statementRoot : Bool) (hopPins : List OuterHopPin)
    (innerVk stmt : ByteArray) : Option (List Nat) :=
  if innerVk.size != 32 || stmt.size != 32 then none
  else if !hopPins.all (fun p => p.vkDigest.size == 32) then none
  else if !hopPins.isEmpty && !statementRoot then none
  else
    (chainHopStatementsChecked hopPins innerVk stmt).map fun (effVk, effStmt) =>
      if statementRoot then compressWrapStatementArgs effVk effStmt
      else digestWords effVk ++ digestWords effStmt

/-- **Full checked `LeanTiling2V1` outer claim check (`1..=8` hops, chunked or unchunked):**
deterministically chains `(innerVk, stmt)` through `hopPins`, encodes the exact expected narrow
claim rows from the pinned `Tiling2ClaimSpec` (pinning `bus_code` in slot 0, `root_key` in slot 1,
all 16 public argument words, and exact zero padding on every trailing slot), and requires
exact equality with `decodeClaims claims`. -/
def outerClaimOkTiling2Checked (spec : Tiling2ClaimSpec) (statementRoot : Bool)
    (hopPins : List OuterHopPin) (claims innerVk stmt : ByteArray) : Bool :=
  match tiling2ExpectedArgs statementRoot hopPins innerVk stmt with
  | none => false
  | some expectedArgs =>
    match tiling2EncodeClaims spec expectedArgs, Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
    | some expectedRows, some decoded =>
      decoded.map (fun r => r.map fun x => x.val.toNat) == expectedRows
    | _, _ => false

/-- Standard single-claim wide outer claim check: one claim of 18 or 19 words with call channel
word `0` equal to `1` (`Aiur.functionChannel.n`) and public arguments (words `2` to `17`)
matching `digestWords innerVk ++ digestWords stmt`. -/
def outerClaimOkWide (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    match Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
    | some #[c] =>
      (c.size == 18 || c.size == 19) &&
        ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
        ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
          digestWords innerVk ++ digestWords stmt
    | _ => false

/-- Entry-index-pinned single-claim wide outer claim check (`MultiStark::verify_multi_stark_proof` /
`FixedHop::verify_pinned`): strictly 18 words with call channel word `0` equal to `1`
(`Aiur.functionChannel.n`), entry function index word `1` equal to `expectedEntry`, and public
arguments (words `2` to `17`) matching `digestWords innerVk ++ digestWords stmt`. -/
def outerClaimOkWideWithEntry (expectedEntry : Nat) (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    match Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
    | some #[c] =>
      c.size == 18 &&
        ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
        ((c.getD 1 (Goldilocks.ofNat 0)).val.toNat == expectedEntry) &&
        ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
          digestWords innerVk ++ digestWords stmt
    | _ => false

/-- Entry-index-pinned single-claim wide `CompressWrap::verify_root` / `FixedHop::verify_root`
outer claim check: strictly 18 words with call channel word `0` equal to `1`, entry function
index word `1` equal to `expectedEntry`, and public arguments (words `2` to `17`) matching
`compressWrapStatementArgs innerVk stmt`. -/
def outerClaimOkWideCompressWrapWithEntry (expectedEntry : Nat)
    (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    match Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
    | some #[c] =>
      c.size == 18 &&
        ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
        ((c.getD 1 (Goldilocks.ofNat 0)).val.toNat == expectedEntry) &&
        ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
          compressWrapStatementArgs innerVk stmt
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
    match Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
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
(`2..=8`) statement chaining, use `outerClaimOkTiling2Checked`. -/
def outerClaimOk (claims innerVk stmt : ByteArray) : Bool :=
  match Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
  | some #[_] => outerClaimOkWide claims innerVk stmt
  | some cs =>
    if 2 ≤ cs.size then outerClaimOkTiling2 claims innerVk stmt else false
  | none => false

/-! ### Specifications of outer claim validators -/

private theorem u32LeWord_lt (d : ByteArray) (i : Nat) :
    (List.range 4).foldr (fun j acc => acc * 256 + (d.get! (4 * i + j)).toNat) 0 < 2 ^ 32 := by
  have h0 : (d.get! (4 * i + 0)).toNat < 256 := (d.get! (4 * i + 0)).toNat_lt
  have h1 : (d.get! (4 * i + 1)).toNat < 256 := (d.get! (4 * i + 1)).toNat_lt
  have h2 : (d.get! (4 * i + 2)).toNat < 256 := (d.get! (4 * i + 2)).toNat_lt
  have h3 : (d.get! (4 * i + 3)).toNat < 256 := (d.get! (4 * i + 3)).toNat_lt
  change (((0 * 256 + (d.get! (4 * i + 3)).toNat) * 256 + (d.get! (4 * i + 2)).toNat) * 256 +
    (d.get! (4 * i + 1)).toNat) * 256 + (d.get! (4 * i + 0)).toNat < 2 ^ 32
  omega

/-- `digestWords` always emits exactly 8 words. -/
theorem digestWords_length (d : ByteArray) : (digestWords d).length = 8 := by
  simp [digestWords]

/-- Every word emitted by `digestWords` fits in a `u32` (`< 2 ^ 32`). -/
theorem digestWords_lt_pow32 (d : ByteArray) {w : Nat} (hw : w ∈ digestWords d) :
    w < 2 ^ 32 := by
  simp only [digestWords, List.mem_map, List.mem_range] at hw
  obtain ⟨i, -, rfl⟩ := hw
  exact u32LeWord_lt d i

/-- Every word emitted by `digestWords` is a canonical Goldilocks word (`< Goldilocks.order`). -/
theorem digestWords_lt_order (d : ByteArray) {w : Nat} (hw : w ∈ digestWords d) :
    w < Goldilocks.order := by
  have h1 := digestWords_lt_pow32 d hw
  have h2 : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; decide
  omega

/-- `compressWrapStatementArgs` always emits exactly 16 words. -/
theorem compressWrapStatementArgs_length (vkDigest claimsDigest : ByteArray) :
    (compressWrapStatementArgs vkDigest claimsDigest).length = 16 := by
  simp [compressWrapStatementArgs, digestWords_length]

/-- Every word emitted by `compressWrapStatementArgs` is canonical (`< Goldilocks.order`). -/
theorem compressWrapStatementArgs_lt_order (vkDigest claimsDigest : ByteArray) {w : Nat}
    (hw : w ∈ compressWrapStatementArgs vkDigest claimsDigest) :
    w < Goldilocks.order := by
  simp only [compressWrapStatementArgs, List.mem_append, List.mem_replicate] at hw
  rcases hw with ⟨-, rfl⟩ | hw
  · unfold Goldilocks.order; decide
  · exact digestWords_lt_order _ hw

/-- Fuel irrelevance for `splitChunksAux`: once `0 < per` and `xs.length ≤ fuel`, the output
depends only on `(per, xs)`. -/
theorem splitChunksAux_fuel_eq {per : Nat} (hper : 0 < per) :
    ∀ {fuel₁ fuel₂ : Nat} {xs : List Nat},
      xs.length ≤ fuel₁ → xs.length ≤ fuel₂ →
      splitChunksAux per fuel₁ xs = splitChunksAux per fuel₂ xs
  | 0, fuel₂, xs, h1, _ => by
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)
    subst hxs
    cases fuel₂ <;> rfl
  | fuel₁ + 1, fuel₂, [], _, _ => by
    cases fuel₂ <;> rfl
  | fuel₁ + 1, 0, _ :: _, _, h2 => by
    simp at h2
  | fuel₁ + 1, fuel₂ + 1, a :: tl, h1, h2 => by
    simp only [splitChunksAux, List.cons.injEq, true_and]
    apply splitChunksAux_fuel_eq hper
    · simp only [List.length_drop, List.length_cons] at h1 ⊢; omega
    · simp only [List.length_drop, List.length_cons] at h2 ⊢; omega

/-- Flattening `splitChunksAux per fuel xs` recovers `xs` whenever `0 < per` and
`xs.length ≤ fuel`. -/
theorem splitChunksAux_flatten {per : Nat} (hper : 0 < per) :
    ∀ {fuel : Nat} {xs : List Nat},
      xs.length ≤ fuel → (splitChunksAux per fuel xs).flatten = xs
  | 0, xs, h => by
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst hxs; rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, a :: tl, h => by
    simp only [splitChunksAux, List.flatten_cons]
    rw [splitChunksAux_flatten hper (by simp only [List.length_drop, List.length_cons] at h ⊢; omega),
      List.take_append_drop]

/-- Every chunk emitted by `splitChunksAux per fuel xs` has length `≤ per`. -/
theorem splitChunksAux_mem_length_le (per : Nat) :
    ∀ {fuel : Nat} {xs ch : List Nat},
      ch ∈ splitChunksAux per fuel xs → ch.length ≤ per
  | 0, _, _, h => by simp [splitChunksAux] at h
  | _ + 1, [], _, h => by simp [splitChunksAux] at h
  | fuel + 1, a :: tl, ch, h => by
    simp only [splitChunksAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.length_take_le per (a :: tl)
    · exact splitChunksAux_mem_length_le per h

/-- Every chunk emitted by `splitChunksAux per fuel xs` is non-empty when `0 < per`. -/
theorem splitChunksAux_mem_ne_nil {per : Nat} (hper : 0 < per) :
    ∀ {fuel : Nat} {xs ch : List Nat},
      ch ∈ splitChunksAux per fuel xs → ch ≠ []
  | 0, _, _, h => by simp [splitChunksAux] at h
  | _ + 1, [], _, h => by simp [splitChunksAux] at h
  | fuel + 1, a :: tl, ch, h => by
    simp only [splitChunksAux, List.mem_cons] at h
    rcases h with rfl | h
    · cases per with
      | zero => omega
      | succ p => simp
    · exact splitChunksAux_mem_ne_nil hper h

/-- Specification of `tiling2EncodeClaims`: characterizes both the unchunked (1-row) and chunked
(`2..=4`-row, `4 ≤ spec.shardWidth`) deterministic narrow claim layouts. -/
theorem tiling2EncodeClaims_spec {spec : Tiling2ClaimSpec} {args : List Nat}
    {rows : Array (Array Nat)}
    (h : tiling2EncodeClaims spec args = some rows) :
    0 < spec.requestTemplate.size ∧
    ((spec.requestTemplate.size = 1 ∧ args.length < spec.shardWidth ∧
      let tmpl := spec.requestTemplate.getD 0 #[]
      1 + args.length ≤ tmpl.size ∧
      rows = #[#[tmpl.getD 0 0] ++ args.toArray ++
        Array.replicate (tmpl.size - 1 - args.length) 0]) ∨
     (¬ (spec.requestTemplate.size = 1 ∧ args.length < spec.shardWidth) ∧
      4 ≤ spec.shardWidth ∧
      spec.requestTemplate.size ≤ outerBounds.claims ∧
      let per := spec.shardWidth - 2
      let chunks := splitChunksAux per (args.length + 1) args
      chunks.length = spec.requestTemplate.size ∧
      (∀ tmpl ∈ spec.requestTemplate.toList,
        tmpl.size = spec.shardWidth ∧
        tmpl.getD 1 0 = (spec.requestTemplate.getD 0 #[]).getD 1 0) ∧
      rows = (chunks.toArray.zip spec.requestTemplate).map fun (chunk, tmpl) =>
        #[tmpl.getD 0 0, tmpl.getD 1 0] ++ chunk.toArray ++
          Array.replicate (per - chunk.length) 0)) := by
  unfold tiling2EncodeClaims at h
  split at h
  · cases h
  · rename_i hemp
    have hpos : 0 < spec.requestTemplate.size := by
      cases hsz : spec.requestTemplate.size with
      | zero => exact absurd (by simp [Array.isEmpty, hsz]) hemp
      | succ n => omega
    refine ⟨hpos, ?_⟩
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      dsimp +zetaHave only at h
      split at h
      · cases h
      · rename_i hge
        split at h
        · cases h
        · cases h
          have hget : spec.requestTemplate.getD 0 #[] = spec.requestTemplate[0] := by
            simp [Array.getD, hpos]
          exact Or.inl ⟨h1.1, h1.2, by simpa [hget] using Nat.le_of_not_lt hge,
            by simp [hget]⟩
    · rename_i h1
      have hnot1 : ¬ (spec.requestTemplate.size = 1 ∧ args.length < spec.shardWidth) := by
        intro ⟨hs, hl⟩
        exact h1 (by simp [hs, hl])
      split at h
      · cases h
      · rename_i hbad
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbad
        dsimp +zetaHave only at h
        split at h
        · cases h
        · rename_i hclen
          have hceq : (splitChunksAux (spec.shardWidth - 2) (args.length + 1) args).length =
              spec.requestTemplate.size := by
            simpa [bne_iff_ne] using hclen
          split at h
          · cases h
          · rename_i hval
            split at h
            · cases h
            · cases h
              have hget : spec.requestTemplate.getD 0 #[] = spec.requestTemplate[0] := by
                simp [Array.getD, hpos]
              have hvt : (spec.requestTemplate.all fun tmpl =>
                  tmpl.size == spec.shardWidth &&
                    tmpl.getD 1 0 == (spec.requestTemplate.getD 0 #[]).getD 1 0) = true := by
                simpa [hget] using hval
              have htmpls : ∀ tmpl ∈ spec.requestTemplate.toList,
                  tmpl.size = spec.shardWidth ∧
                  tmpl.getD 1 0 = (spec.requestTemplate.getD 0 #[]).getD 1 0 := by
                intro tmpl hmem
                have hlist : ∀ i (hi : i < spec.requestTemplate.size),
                    (spec.requestTemplate[i].size == spec.shardWidth &&
                      spec.requestTemplate[i].getD 1 0 ==
                        (spec.requestTemplate.getD 0 #[]).getD 1 0) = true :=
                  Array.all_eq_true.mp hvt
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
                have hi' : i < spec.requestTemplate.size := by simpa using hi
                simpa [Bool.and_eq_true, beq_iff_eq] using hlist i hi'
              exact Or.inr ⟨hnot1, hbad.1, hbad.2, hceq, htmpls, rfl⟩

/-- Single-hop validity relation for `chainHopStatementsChecked`: relates input `(curVk, curClaims)`
and hop pin `pin` to output `(nextVk, nextClaims)`, enforcing canonical Goldilocks header/template
word bounds (`< Goldilocks.order`), exact `compressWrapStatementArgs`, and exact claim-row
serialization (wide 18-word or narrow `tiling2EncodeClaims`). -/
def HopStepValid (pin : OuterHopPin) (curVk curClaims nextVk nextClaims : ByteArray) : Prop :=
  let args := compressWrapStatementArgs curVk curClaims
  nextVk = pin.vkDigest ∧
  match pin.tiling2Spec? with
  | none =>
    pin.entryCallChannel < Goldilocks.order ∧
    pin.entryFnIndex < Goldilocks.order ∧
    nextClaims = Cryptix.CertiFRI.P3.blake3
      (serializeSingleClaimWords ([pin.entryCallChannel, pin.entryFnIndex] ++ args))
  | some spec =>
    0 < spec.requestTemplate.size ∧
    (∀ row ∈ spec.requestTemplate.toList, ∀ w ∈ row.toList, w < Goldilocks.order) ∧
    pin.entryCallChannel = (spec.requestTemplate.getD 0 #[]).getD 0 0 ∧
    pin.entryFnIndex = (spec.requestTemplate.getD 0 #[]).getD 1 0 ∧
    ∃ rows, tiling2EncodeClaims spec args = some rows ∧
      nextClaims = Cryptix.CertiFRI.P3.blake3 (serializeMultiClaimWords rows)

/-- Inductive multi-hop statement chain validity matching `chainHopStatementsChecked`. -/
inductive HopChainValid : List OuterHopPin → ByteArray → ByteArray → ByteArray → ByteArray → Prop
  | nil (vk claims : ByteArray) : HopChainValid [] vk claims vk claims
  | cons {pin : OuterHopPin} {rest : List OuterHopPin}
      {vk0 claims0 vk1 claims1 vkN claimsN : ByteArray}
      (hstep : HopStepValid pin vk0 claims0 vk1 claims1)
      (hrest : HopChainValid rest vk1 claims1 vkN claimsN) :
      HopChainValid (pin :: rest) vk0 claims0 vkN claimsN

private def chainHopStep (state : ByteArray × ByteArray) (pin : OuterHopPin) :
    Option (ByteArray × ByteArray) :=
  let (curVk, curClaims) := state
  let args := compressWrapStatementArgs curVk curClaims
  match pin.tiling2Spec? with
  | none =>
    if Goldilocks.order ≤ pin.entryCallChannel || Goldilocks.order ≤ pin.entryFnIndex then none
    else
      let claimBytes := serializeSingleClaimWords ([pin.entryCallChannel, pin.entryFnIndex] ++ args)
      some (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 claimBytes)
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
          (pin.vkDigest, Cryptix.CertiFRI.P3.blake3 (serializeMultiClaimWords rows))

private theorem chainHopStep_eq_some_iff (pin : OuterHopPin)
    (curVk curClaims nextVk nextClaims : ByteArray) :
    chainHopStep (curVk, curClaims) pin = some (nextVk, nextClaims) ↔
      HopStepValid pin curVk curClaims nextVk nextClaims := by
  unfold chainHopStep HopStepValid
  cases hspec : pin.tiling2Spec? with
  | none =>
    dsimp only
    constructor
    · intro h
      split at h
      · cases h
      · rename_i hbad
        cases h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hbad
        exact ⟨rfl, hbad.1, hbad.2, rfl⟩
    · rintro ⟨rfl, hc, hf, rfl⟩
      have hbad : (decide (Goldilocks.order ≤ pin.entryCallChannel) ||
          decide (Goldilocks.order ≤ pin.entryFnIndex)) = false := by
        simp [Nat.not_le_of_gt hc, Nat.not_le_of_gt hf]
      simp [hbad]
  | some spec =>
    dsimp only
    constructor
    · intro h
      split at h
      · cases h
      · rename_i hemp
        have hpos : 0 < spec.requestTemplate.size := by
          cases hsz : spec.requestTemplate.size with
          | zero => exact absurd (by simp [Array.isEmpty, hsz]) hemp
          | succ n => omega
        have hget : spec.requestTemplate.getD 0 #[] = spec.requestTemplate[0] := by
          simp [Array.getD, hpos]
        simp only [hget] at h
        split at h
        · cases h
        · rename_i hbad
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨rows, hrows, hvk, hcl⟩ := h
          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, Classical.not_not] at hbad
          have hwc : (spec.requestTemplate.all fun row =>
              row.all fun w => decide (w < Goldilocks.order)) = true := by
            cases hwc' : (spec.requestTemplate.all fun row =>
                row.all fun w => decide (w < Goldilocks.order)) with
            | true => rfl
            | false => exact absurd hwc' hbad.1.1
          have hcanon : ∀ row ∈ spec.requestTemplate.toList,
              ∀ w ∈ row.toList, w < Goldilocks.order := by
            intro row hrow w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
            have hi' : i < spec.requestTemplate.size := by simpa using hi
            have hrow_ok := Array.all_eq_true.mp hwc i hi'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
            have hj' : j < spec.requestTemplate[i].size := by simpa using hj
            exact of_decide_eq_true (Array.all_eq_true.mp hrow_ok j hj')
          exact ⟨hvk.symm, hpos, hcanon, by simpa [hget] using hbad.1.2,
            by simpa [hget] using hbad.2, rows, hrows, hcl.symm⟩
    · rintro ⟨rfl, hpos, hcanon, hw0, hw1, rows, hrows, rfl⟩
      have hemp : spec.requestTemplate.isEmpty = false := by
        simp [Array.isEmpty, Nat.ne_of_gt hpos]
      have hwc : (spec.requestTemplate.all fun row =>
          row.all fun w => decide (w < Goldilocks.order)) = true := by
        rw [Array.all_eq_true]
        intro i hi
        rw [Array.all_eq_true]
        intro j hj
        exact decide_eq_true (hcanon _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
          _ (Array.mem_toList_iff.mpr (Array.getElem_mem hj)))
      simp [hemp, hwc, hw0, hw1, hrows]

/-- **Exact specification of `chainHopStatementsChecked`**: returns `some (effVk, effClaims)`
if and only if `HopChainValid hopPins rootVk rootClaims effVk effClaims` holds. -/
theorem chainHopStatementsChecked_eq_some_iff (hopPins : List OuterHopPin)
    (rootVk rootClaims effVk effClaims : ByteArray) :
    chainHopStatementsChecked hopPins rootVk rootClaims = some (effVk, effClaims) ↔
      HopChainValid hopPins rootVk rootClaims effVk effClaims := by
  change hopPins.foldlM chainHopStep (rootVk, rootClaims) = some (effVk, effClaims) ↔
    HopChainValid hopPins rootVk rootClaims effVk effClaims
  induction hopPins generalizing rootVk rootClaims with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .nil _ _
    · intro h; cases h; exact ⟨rfl, rfl⟩
  | cons pin rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨vk1, claims1⟩, hstep, hrest⟩
      exact .cons ((chainHopStep_eq_some_iff pin rootVk rootClaims vk1 claims1).mp hstep)
        ((ih vk1 claims1).mp hrest)
    · intro h
      cases h with
      | cons hstep hrest =>
        exact ⟨⟨_, _⟩, (chainHopStep_eq_some_iff pin _ _ _ _).mpr hstep, (ih _ _).mpr hrest⟩

/-- **Specification of `tiling2ExpectedArgs`**: extracts digest sizes, multi-hop
`statementRoot = true` enforcement, inductive `HopChainValid`, exact 16-word structure, and
canonical `< Goldilocks.order` bounds on all 16 argument words. -/
theorem tiling2ExpectedArgs_spec {statementRoot : Bool} {hopPins : List OuterHopPin}
    {innerVk stmt : ByteArray} {args : List Nat}
    (h : tiling2ExpectedArgs statementRoot hopPins innerVk stmt = some args) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    (hopPins ≠ [] → statementRoot = true) ∧
    args.length = 16 ∧
    (∀ w ∈ args, w < Goldilocks.order) ∧
    ∃ effVk effStmt,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      args = (if statementRoot then compressWrapStatementArgs effVk effStmt
        else digestWords effVk ++ digestWords effStmt) := by
  unfold tiling2ExpectedArgs at h
  split at h
  · cases h
  · rename_i hsz
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hsz
    split at h
    · cases h
    · rename_i hp
      have hpins : ∀ p ∈ hopPins, p.vkDigest.size = 32 := by
        intro p hmem
        have hall : hopPins.all (fun p => p.vkDigest.size == 32) = true := by simpa using hp
        exact beq_iff_eq.mp (List.all_eq_true.mp hall p hmem)
      split at h
      · cases h
      · rename_i hsr
        simp only [Option.map_eq_some_iff] at h
        have hmulti : hopPins ≠ [] → statementRoot = true := by
          intro hne
          have hne' : hopPins.isEmpty = false := by
            cases hopPins with
            | nil => exact absurd rfl hne
            | cons _ _ => rfl
          cases statementRoot with
          | true => rfl
          | false => exact absurd (by simp [hne']) hsr
        obtain ⟨⟨effVk, effStmt⟩, hchain, rfl⟩ := h
        have hlen : (if statementRoot then compressWrapStatementArgs effVk effStmt
            else digestWords effVk ++ digestWords effStmt).length = 16 := by
          cases statementRoot <;> simp [compressWrapStatementArgs_length, digestWords_length]
        have hlt : ∀ w ∈ (if statementRoot then compressWrapStatementArgs effVk effStmt
            else digestWords effVk ++ digestWords effStmt), w < Goldilocks.order := by
          intro w hw
          cases statementRoot with
          | true => exact compressWrapStatementArgs_lt_order effVk effStmt hw
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hw
            rcases hw with hw | hw
            · exact digestWords_lt_order effVk hw
            · exact digestWords_lt_order effStmt hw
        exact ⟨hsz.1, hsz.2, hpins, hmulti, hlen, hlt, effVk, effStmt,
          (chainHopStatementsChecked_eq_some_iff hopPins innerVk stmt effVk effStmt).mp hchain, rfl⟩

/-- 1-hop direct (`statementRoot = false, hopPins = []`) specialization of `tiling2ExpectedArgs`. -/
theorem tiling2ExpectedArgs_1hop_direct {innerVk stmt : ByteArray} {args : List Nat}
    (h : tiling2ExpectedArgs false [] innerVk stmt = some args) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧ args = digestWords innerVk ++ digestWords stmt := by
  obtain ⟨hvk, hst, -, -, -, -, effVk, effStmt, hchain, rfl⟩ := tiling2ExpectedArgs_spec h
  cases hchain
  exact ⟨hvk, hst, rfl⟩

/-- 1-hop statement-root (`statementRoot = true, hopPins = []`) specialization of
`tiling2ExpectedArgs`. -/
theorem tiling2ExpectedArgs_1hop_statementRoot {innerVk stmt : ByteArray} {args : List Nat}
    (h : tiling2ExpectedArgs true [] innerVk stmt = some args) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧ args = compressWrapStatementArgs innerVk stmt := by
  obtain ⟨hvk, hst, -, -, -, -, effVk, effStmt, hchain, rfl⟩ := tiling2ExpectedArgs_spec h
  cases hchain
  exact ⟨hvk, hst, rfl⟩

/-- **Specification of `outerClaimOkTiling2Checked`**: extracts digest sizes, multi-hop
`HopChainValid`, exact 16-word `expectedArgs` (`< Goldilocks.order`), exact `tiling2EncodeClaims`
rows, and exact `decodeClaims` match. -/
theorem outerClaimOkTiling2Checked_spec {spec : Tiling2ClaimSpec} {statementRoot : Bool}
    {hopPins : List OuterHopPin} {claims innerVk stmt : ByteArray}
    (h : outerClaimOkTiling2Checked spec statementRoot hopPins claims innerVk stmt = true) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    (hopPins ≠ [] → statementRoot = true) ∧
    ∃ effVk effStmt expectedArgs expectedRows decoded,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      expectedArgs = (if statementRoot then compressWrapStatementArgs effVk effStmt
        else digestWords effVk ++ digestWords effStmt) ∧
      expectedArgs.length = 16 ∧
      (∀ w ∈ expectedArgs, w < Goldilocks.order) ∧
      tiling2EncodeClaims spec expectedArgs = some expectedRows ∧
      Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some decoded ∧
      decoded.map (fun r => r.map fun x => x.val.toNat) = expectedRows := by
  unfold outerClaimOkTiling2Checked at h
  cases hargs : tiling2ExpectedArgs statementRoot hopPins innerVk stmt with
  | none => simp [hargs] at h
  | some expectedArgs =>
    simp only [hargs] at h
    cases henc : tiling2EncodeClaims spec expectedArgs with
    | none => simp [henc] at h
    | some expectedRows =>
      cases hdec : Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
      | none => simp [henc, hdec] at h
      | some decoded =>
        simp only [henc, hdec, beq_iff_eq] at h
        obtain ⟨hvk, hst, hpins, hmulti, hlen, hlt, effVk, effStmt, hchain, heq⟩ :=
          tiling2ExpectedArgs_spec hargs
        exact ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, expectedRows, decoded,
          hchain, heq, hlen, hlt, henc, rfl, h⟩

/-- **Specification of `outerClaimOkWide`**: characterizes single-claim wide outer claims
(18 or 19 words, call channel word `0` equal to `1`, words `2..17` equal to
`digestWords innerVk ++ digestWords stmt`). -/
theorem outerClaimOkWide_spec {claims innerVk stmt : ByteArray}
    (h : outerClaimOkWide claims innerVk stmt = true) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    ∃ c, Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some #[c] ∧
      (c.size = 18 ∨ c.size = 19) ∧
      (c.getD 0 (Goldilocks.ofNat 0)).val.toNat = 1 ∧
      ((c.extract 2 18).toList.map fun x => x.val.toNat) =
        digestWords innerVk ++ digestWords stmt := by
  unfold outerClaimOkWide at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨⟨hvk, hst⟩, hm⟩ := h
  cases hdec : Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
  | none =>
    rw [hdec] at hm
    exact absurd hm Bool.false_ne_true
  | some cs =>
    rcases cs with ⟨l⟩
    cases l with
    | nil =>
      rw [hdec] at hm
      exact absurd hm Bool.false_ne_true
    | cons c rest =>
      cases rest with
      | nil =>
        rw [hdec] at hm
        change ((c.size == 18 || c.size == 19) &&
          ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
          ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
            digestWords innerVk ++ digestWords stmt) = true at hm
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
        exact ⟨hvk, hst, c, rfl, hm.1.1, hm.1.2, hm.2⟩
      | cons _ _ =>
        rw [hdec] at hm
        exact absurd hm Bool.false_ne_true

/-- **Specification of `outerClaimOkWideWithEntry`**: characterizes entry-index-pinned
single-claim wide outer claims (strictly 18 words, call channel word `0` equal to `1`,
entry function index word `1` equal to `expectedEntry`, words `2..17` equal to
`digestWords innerVk ++ digestWords stmt`). -/
theorem outerClaimOkWideWithEntry_spec {expectedEntry : Nat} {claims innerVk stmt : ByteArray}
    (h : outerClaimOkWideWithEntry expectedEntry claims innerVk stmt = true) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    ∃ c, Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some #[c] ∧
      c.size = 18 ∧
      (c.getD 0 (Goldilocks.ofNat 0)).val.toNat = 1 ∧
      (c.getD 1 (Goldilocks.ofNat 0)).val.toNat = expectedEntry ∧
      ((c.extract 2 18).toList.map fun x => x.val.toNat) =
        digestWords innerVk ++ digestWords stmt := by
  unfold outerClaimOkWideWithEntry at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨⟨hvk, hst⟩, hm⟩ := h
  cases hdec : Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
  | none =>
    rw [hdec] at hm
    exact absurd hm Bool.false_ne_true
  | some cs =>
    rcases cs with ⟨l⟩
    cases l with
    | nil =>
      rw [hdec] at hm
      exact absurd hm Bool.false_ne_true
    | cons c rest =>
      cases rest with
      | nil =>
        rw [hdec] at hm
        change (c.size == 18 &&
          ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
          ((c.getD 1 (Goldilocks.ofNat 0)).val.toNat == expectedEntry) &&
          ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
            digestWords innerVk ++ digestWords stmt) = true at hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact ⟨hvk, hst, c, rfl, hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
      | cons _ _ =>
        rw [hdec] at hm
        exact absurd hm Bool.false_ne_true

/-- **Specification of `outerClaimOkWideCompressWrapWithEntry`**: characterizes entry-index-pinned
single-claim wide `CompressWrap::verify_root` outer claims (strictly 18 words, call channel word
`0` equal to `1`, entry function index word `1` equal to `expectedEntry`, words `2..17` equal to
`compressWrapStatementArgs innerVk stmt`). -/
theorem outerClaimOkWideCompressWrapWithEntry_spec {expectedEntry : Nat}
    {claims innerVk stmt : ByteArray}
    (h : outerClaimOkWideCompressWrapWithEntry expectedEntry claims innerVk stmt = true) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    ∃ c, Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some #[c] ∧
      c.size = 18 ∧
      (c.getD 0 (Goldilocks.ofNat 0)).val.toNat = 1 ∧
      (c.getD 1 (Goldilocks.ofNat 0)).val.toNat = expectedEntry ∧
      ((c.extract 2 18).toList.map fun x => x.val.toNat) =
        compressWrapStatementArgs innerVk stmt := by
  unfold outerClaimOkWideCompressWrapWithEntry at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨⟨hvk, hst⟩, hm⟩ := h
  cases hdec : Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
  | none =>
    rw [hdec] at hm
    exact absurd hm Bool.false_ne_true
  | some cs =>
    rcases cs with ⟨l⟩
    cases l with
    | nil =>
      rw [hdec] at hm
      exact absurd hm Bool.false_ne_true
    | cons c rest =>
      cases rest with
      | nil =>
        rw [hdec] at hm
        change (c.size == 18 &&
          ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
          ((c.getD 1 (Goldilocks.ofNat 0)).val.toNat == expectedEntry) &&
          ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
            compressWrapStatementArgs innerVk stmt) = true at hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact ⟨hvk, hst, c, rfl, hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
      | cons _ _ =>
        rw [hdec] at hm
        exact absurd hm Bool.false_ne_true

/-- Every claim accepted by `outerClaimOkWideWithEntry` is also accepted by `outerClaimOkWide`. -/
theorem outerClaimOkWide_of_outerClaimOkWideWithEntry {expectedEntry : Nat}
    {claims innerVk stmt : ByteArray}
    (h : outerClaimOkWideWithEntry expectedEntry claims innerVk stmt = true) :
    outerClaimOkWide claims innerVk stmt = true := by
  obtain ⟨hvk, hst, c, hdec, hsz, h0, -, hargs⟩ := outerClaimOkWideWithEntry_spec h
  unfold outerClaimOkWide
  rw [hdec]
  change (innerVk.size == 32 && stmt.size == 32 &&
    ((c.size == 18 || c.size == 19) &&
      ((c.getD 0 (Goldilocks.ofNat 0)).val.toNat == 1) &&
      ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
        digestWords innerVk ++ digestWords stmt)) = true
  rw [hvk, hst, hsz, h0, hargs]
  simp

/-- **Specification of `tiling2ChunkedPayloadWords`**: characterizes `2..=4`-row uniform-width
(`≥ 4`) chunked narrow claims with nonzero distinct `bus_code`s and consistent `root_key`. -/
theorem tiling2ChunkedPayloadWords_spec {cs : Array (Array Goldilocks)} {words : List Nat}
    (h : tiling2ChunkedPayloadWords cs = some words) :
    2 ≤ cs.size ∧ cs.size ≤ outerBounds.claims ∧
    let w := (cs.getD 0 #[]).size
    let zero := Goldilocks.ofNat 0
    let rootKey := ((cs.getD 0 #[]).getD 1 zero).val.toNat
    let busCodes := cs.toList.map fun c => (c.getD 0 zero).val.toNat
    4 ≤ w ∧
    (∀ code ∈ busCodes, code ≠ 0) ∧
    busCodes.eraseDups.length = busCodes.length ∧
    (∀ c ∈ cs.toList, c.size = w ∧ (c.getD 1 zero).val.toNat = rootKey) ∧
    words = cs.toList.flatMap fun c => (c.extract 2 w).toList.map fun x => x.val.toNat := by
  unfold tiling2ChunkedPayloadWords at h
  split at h
  · cases h
  · rename_i hsz
    have hge2 : 2 ≤ cs.size := by omega
    have hle4 : cs.size ≤ outerBounds.claims := by omega
    dsimp +zetaHave only at h
    split at h
    · cases h
    · rename_i hw
      have hw4 : 4 ≤ (cs.getD 0 #[]).size := by omega
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨hnz, hdist⟩, hrows⟩ := hok
        have hnz' : ∀ code ∈ (cs.toList.map fun c => (c.getD 0 (Goldilocks.ofNat 0)).val.toNat),
            code ≠ 0 := by
          intro code hc
          simpa [bne_iff_ne] using List.all_eq_true.mp hnz code hc
        have hdist' : (cs.toList.map fun c => (c.getD 0 (Goldilocks.ofNat 0)).val.toNat).eraseDups.length =
            (cs.toList.map fun c => (c.getD 0 (Goldilocks.ofNat 0)).val.toNat).length :=
          beq_iff_eq.mp hdist
        have hrows' : ∀ c ∈ cs.toList,
            c.size = (cs.getD 0 #[]).size ∧
            (c.getD 1 (Goldilocks.ofNat 0)).val.toNat =
              ((cs.getD 0 #[]).getD 1 (Goldilocks.ofNat 0)).val.toNat := by
          intro c hc
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hi' : i < cs.size := by simpa using hi
          simpa [Bool.and_eq_true, beq_iff_eq] using Array.all_eq_true.mp hrows i hi'
        exact ⟨hge2, hle4, hw4, hnz', hdist', hrows', rfl⟩
      · cases h

/-- **Specification of `outerClaimOkTiling2`**: characterizes 1-hop chunked `LeanTiling2V1`
multi-claim acceptance (exact 16-word prefix `digestWords innerVk ++ digestWords stmt` and exact
zero padding on all trailing payload words). -/
theorem outerClaimOkTiling2_spec {claims innerVk stmt : ByteArray}
    (h : outerClaimOkTiling2 claims innerVk stmt = true) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    ∃ cs words,
      Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some cs ∧
      tiling2ChunkedPayloadWords cs = some words ∧
      16 ≤ words.length ∧
      words.take 16 = digestWords innerVk ++ digestWords stmt ∧
      (∀ w ∈ words.drop 16, w = 0) := by
  unfold outerClaimOkTiling2 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hvk, hst⟩, hm⟩ := h
  cases hdec : Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
  | none => simp [hdec] at hm
  | some cs =>
    simp only [hdec] at hm
    cases hpl : tiling2ChunkedPayloadWords cs with
    | none => simp [hpl] at hm
    | some words =>
      simp only [hpl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      obtain ⟨⟨hlen, htake⟩, hdrop⟩ := hm
      have hdrop' : ∀ w ∈ words.drop 16, w = 0 := fun w hw =>
        beq_iff_eq.mp (List.all_eq_true.mp hdrop w hw)
      exact ⟨hvk, hst, cs, words, rfl, hpl, hlen, htake, hdrop'⟩

/-- Disjointness of `outerClaimOkWide` and `outerClaimOkTiling2`: no `claims` byte array can
satisfy both (single-claim vs `≥ 2`-claim). -/
theorem outerClaimOkWide_not_tiling2 {claims innerVk stmt : ByteArray}
    (h : outerClaimOkWide claims innerVk stmt = true) :
    outerClaimOkTiling2 claims innerVk stmt = false := by
  obtain ⟨-, -, c, hdec, -⟩ := outerClaimOkWide_spec h
  unfold outerClaimOkTiling2
  simp [hdec, tiling2ChunkedPayloadWords]

/-- **Specification of `outerClaimOk`**: disjoint dispatch into `outerClaimOkWide` (single claim)
or `outerClaimOkTiling2` (`≥ 2` claims). -/
theorem outerClaimOk_spec {claims innerVk stmt : ByteArray}
    (h : outerClaimOk claims innerVk stmt = true) :
    (∃ c, Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some #[c] ∧
      outerClaimOkWide claims innerVk stmt = true) ∨
    (∃ cs, Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some cs ∧
      2 ≤ cs.size ∧ outerClaimOkTiling2 claims innerVk stmt = true) := by
  unfold outerClaimOk at h
  cases hdec : Cryptix.CertiFRI.P3.Wire.decodeClaims claims with
  | none =>
    rw [hdec] at h
    exact absurd h Bool.false_ne_true
  | some cs =>
    rcases cs with ⟨l⟩
    cases l with
    | nil =>
      rw [hdec] at h
      exact absurd h Bool.false_ne_true
    | cons c rest =>
      cases rest with
      | nil =>
        rw [hdec] at h
        exact Or.inl ⟨c, rfl, h⟩
      | cons c2 tl =>
        rw [hdec] at h
        have hge2 : 2 ≤ (Array.mk (c :: c2 :: tl)).size := by simp
        change (if 2 ≤ (Array.mk (c :: c2 :: tl)).size then
          outerClaimOkTiling2 claims innerVk stmt else false) = true at h
        simp only [hge2, ↓reduceIte] at h
        exact Or.inr ⟨Array.mk (c :: c2 :: tl), rfl, hge2, h⟩

/-! ## The key check of an outer key -/

/-- The preset of the bundled key checkers an outer FRI preset is proved at. -/
def outerPreset : String → Option Preset
  | "balanced" => some .balanced
  | "fast" => some .fast
  | "compact" => some .ultraZk
  | "balanced-lb5" => some .balancedLb5
  | "fast-lb5" => some .fastLb5
  | "compact-lb5" => some .ultraZkLb5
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
    | "balanced-lb5" => some .balancedLb5
    | "fast-lb5" => some .fastLb5
    | "compact-lb5" => some .ultraLb5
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
      | "balanced-lb5" => some HidingPreset.balancedLb5
      | "fast-lb5" => some HidingPreset.fastLb5
      | "compact-lb5" => some HidingPreset.ultraLb5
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
