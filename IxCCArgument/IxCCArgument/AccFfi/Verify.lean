import IxCCArgument.AccFfi.Codec
import IxCCArgument.AccFfi.StaticCheck
import IxCCArgument.V10ExeArgument
import FormalAiurKeys

/-!
# Fail-Closed Pure-`v7` Argument-Carrying FFI Verifier (`IxCCArgument.AccFfi.Verify`)

Implements the pure, fail-closed `.ixffi` verifiers backed by full
`CertiFRI v7-128` (`F9 00`) / `v7-128-zk` (`F9 02`) Multi-STARK verification over
`Goldilocks` + `GoldilocksExt5` + `BLAKE2b-512` (`V7Challenger`) + `prunedMmcs` /
`hidingMmcs` (64 B leaf salts):

1. **Canonical Production Entrypoint (`verifyAccFfiProduction`)**:
   pins `shrinkerVkBytes` strictly to a committed Pure Protocol `v7` IxVM / Aggregator
   verifying key in `tools/formal-aiur.keys` (`FormalAiurKeys`, checking BOTH full-key
   `B2M16(shrinkerVkBytes)` AND embedded header `vkDigest64`), refusing any synthetic
   or unpinned test VK fail-closed!
2. **Full Verifying-Key Structural Validation (`accFfiV7SystemDec`, `P1-2` + `P0-2` + `P2-4`)**:
   - Enforces canonical Pure-`v7` layout `8` (`F9 00`, `zk = false`) and layout `9`
     (`F9 02`, `zk = true`), rejecting retired layout `6`/`7` and rejecting
     `fixedOuterShape = true` on `F9 00`;
   - Enforces `KeyParams.ok`, `meetsCdhz25Floor`, `capHeight = 0`, `stage1Pinning = true`,
     and exact parameter equality with `hdr.params`;
   - Reads `HidingParams` (`randomizerWidth ≥ 8`, `minLogDegree` in bounds) directly from
     the layout-9 VK rather than hardcoding `HidingParams.ofFri sys.fri 5 32`;
   - Runs full `validateAccFfiV7Circuit` (equivalent to `KeyCircuit.validate` + `v7NodeBoundsOk`
     + `Graph.quotientFits`), `accFfiTrailer64Ok` (`Key.trailerOk`), exact non-zero
     `vkDigest64` recomputation via `v7VkDigestPreimage`, AND rejects degenerate
     empty-constraint circuits (`zeros.isEmpty` across all circuits)!
3. **Top-Level Verifier (`verifyAccFfiArtifact`)**:
   - Decodes canonical `AccFfiArtifact` (`[0xE9, 0x17, 0x00, 0x06]`) enforcing `ExternAbi.wf`;
   - Enforces `B2M16(codeBytes) == claim.codeHash64`;
   - Enforces `checkCodeSafe` (including `pop rsp` rejection, 8B-aligned `rsp`, `0xCC`-only
     tail padding, and real static constant-time checking `checkCodeCt` when `abi.ctRequired = true`);
   - Decodes `V7Header`, binds `v7Hdr.claimDigest64 == claim.digest64`, runs `verifyAccFfiV7Stark`,
     and enforces `AccFfiPolicy` (`allowedIsaMask`, `maxStackBytes`, `requireCt`, `requireZk`).
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi

open Ix.Cert.V7
open IxCC.Argument.V10
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.Wire

/-! ## Error & Verified Output Types -/

/-- Typed fail-closed rejection reasons for `verifyAccFfiArtifact` & `verifyAccFfiProduction`. -/
inductive AccFfiError where
  | codec (msg : String)
  | codeHashMismatch
  | unsafeCode
  | headerDecode (err : HeaderError)
  | invalidTransparentFlags
  | claimDigestMismatch
  | badExpectedVkLength
  | headerVkMismatch
  | vkBytesDigestMismatch
  | unpinnedProductionVk (program : String)
  | missingStarkProofBody
  | unsupportedExtDegree
  | invalidShrinkerVk
  | starkVerifyFailed
  | policyViolation
  deriving BEq, DecidableEq, Repr, Inhabited

def AccFfiError.render : AccFfiError → String
  | .codec msg => s!"acc-ffi: codec error: {msg}"
  | .codeHashMismatch => "acc-ffi: codeHash64 does not match B2M16(codeBytes)"
  | .unsafeCode => "acc-ffi: machine code failed checkCodeSafe (CFG/ISA/stack/CT safety)"
  | .headerDecode err => s!"acc-ffi: invalid v7 header: {headerErrorMsg err}"
  | .invalidTransparentFlags => "acc-ffi: transparent F9 00 envelope must have fixedOuterShape = false"
  | .claimDigestMismatch => "acc-ffi: v7 claimDigest64 does not match canonical claim.digest64"
  | .badExpectedVkLength => "acc-ffi: expectedShrinkerVkDigest64 must be 64 bytes"
  | .headerVkMismatch => "acc-ffi: v7 shrinkerVkDigest64 does not match pinned expectedShrinkerVkDigest64"
  | .vkBytesDigestMismatch => "acc-ffi: shrinkerVkBytes digest does not match pinned expectedShrinkerVkDigest64"
  | .unpinnedProductionVk p => s!"acc-ffi: shrinkerVkBytes does not match committed Pure-v7 production pin for `{p}` in tools/formal-aiur.keys"
  | .missingStarkProofBody => "acc-ffi: header-only v7 envelope (missing STARK proof body after 141 B)"
  | .unsupportedExtDegree => "acc-ffi: v7 STARK verifier requires Fp^5 (extDegree = 5)"
  | .invalidShrinkerVk => "acc-ffi: invalid or vacuous v7 STARK shrinker verifying key (failed Key.check/KeyCircuit.validate/non-empty zeros)"
  | .starkVerifyFailed => "acc-ffi: CertiFRI v7 STARK verification failed"
  | .policyViolation => "acc-ffi: claim/envelope violates AccFfiPolicy (ISA/stack/CT/ZK)"

/-- Output of the fail-closed `AccFfi` artifact verifier. -/
structure VerifiedAccFfi where
  claim : AccFfiClaim
  codeBytes : ByteArray
  v7Header : V7Header
  deriving BEq

/-! ## Strict Pure-`v7` / `v7-zk` Verifying-Key Structural Validation (`P1-2`, `P0-2`, `P2-4`) -/

/-- Number of public values for Pure-`v7` (`Fp^5`: 4 elements × 5 coordinates = 20). -/
def accFfiV7NumPublics : Nat := 20

/-- Stage-2 width of a Pure-`v7` (`Fp^5`) circuit. -/
def accFfiV7Stage2Width (c : KeyCircuit) : Nat := c.lookupGroups * 5

/-- Constraint count of a Pure-`v7` (`Fp^5`) circuit. -/
def accFfiV7ConstraintCount (c : KeyCircuit) : Nat := c.graph.zeros.size + c.lookupGroups * 5

/-- Column & public-value bounds check for Pure-`v7` (`Fp^5`). -/
def accFfiV7NodeBoundsOk (c : KeyCircuit) : Bool :=
  let s2w := accFfiV7Stage2Width c
  c.graph.nodes.all fun nd =>
    match nd with
    | .pub i => decide (i < accFfiV7NumPublics)
    | .var col =>
      let w := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2w
      decide (col.index < w)
    | _ => true

/-- Full structural validation of a single Pure-`v7` `KeyCircuit` (`KeyCircuit.validate`
adapted for `Fp^5`, enforcing `mainWidth > 0`, power-of-2 `preprocessedHeight`, valid
`lookupGroupSize` & `lookupPrefixLen`, topological `recomputeDegrees?`, `accFfiV7NodeBoundsOk`,
in-bounds `zeros` & `lookups`, `contextsOk`, exact `maxConstraintDegree`, `qd ≤ 2 ^ logBlowup`,
and `Graph.quotientFits`). -/
def validateAccFfiV7Circuit (logBlowup : Nat) (isZk : Bool) (c : KeyCircuit) : Option Nat := do
  if c.mainWidth == 0 then none
  let h := c.preprocessedHeight
  if h == 0 then
    if c.preprocessedWidth != 0 then none
  else if h &&& (h - 1) != 0 then none
  if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
  if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  let degrees ← recomputeDegrees? c.graph.nodes
  if !accFfiV7NodeBoundsOk c then none
  if !c.graph.zeros.all (· < c.graph.nodes.size) then none
  if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
  if !c.contextsOk then none
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
  let qd := if isZk then (max c.maxConstraintDegree 1).nextPowerOfTwo else c.quotientDegree
  if !decide (qd ≤ 2 ^ logBlowup) then none
  if !c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity then none
  some userMax

/-- Canonical Pure-`v7` (`Fp^5`, modulus tag `3`, `BLAKE2b-512`) circuit digest preimage,
matching `Ix.Cert.MultiStark.V7PureVerifier.v7VkDigestPreimage` byte-for-byte. -/
def accFfiV7VkDigestPreimage (circuits : Array KeyCircuit) (userMax : Array Nat) : ByteArray :=
  let bytes : List UInt8 :=
    Wire.encU64 5 ++ Wire.encU8 1 ++ Wire.encU64 3 ++ Wire.encU64 circuits.size
      ++ (circuits.toList.zipIdx.flatMap fun (c, i) =>
        Wire.encU64 c.mainWidth ++ Wire.encU64 c.preprocessedWidth ++ Wire.encU64 c.preprocessedHeight
          ++ Wire.encU64 c.graph.lookups.size ++ Wire.encU64 (accFfiV7Stage2Width c) ++ Wire.encU64 accFfiV7NumPublics
          ++ Wire.encU64 c.lookupGroupSize ++ Wire.encU64 (accFfiV7ConstraintCount c) ++ Wire.encU64 c.maxConstraintDegree
          ++ Wire.encU64 c.lookupPrefixLen ++ Wire.encU32 (userMax.getD i 0)
          ++ Wire.encU64 c.graph.nodes.size
          ++ (c.graph.nodes.toList.flatMap fun
            | .const a => Wire.encU8 0 ++ Wire.encFelt a
            | .var col => Wire.encU8 1 ++ Wire.encU8 (Wire.sourceCode col.source)
                ++ Wire.encU8 (if col.next then 1 else 0) ++ Wire.encU32 col.index
            | .pub i => Wire.encU8 2 ++ Wire.encU32 i
            | .isFirstRow => Wire.encU8 3
            | .isLastRow => Wire.encU8 4
            | .isTransition => Wire.encU8 5
            | .add a b => Wire.encU8 6 ++ Wire.encU32 a ++ Wire.encU32 b
            | .sub a b => Wire.encU8 7 ++ Wire.encU32 a ++ Wire.encU32 b
            | .mul a b => Wire.encU8 8 ++ Wire.encU32 a ++ Wire.encU32 b
            | .neg a => Wire.encU8 9 ++ Wire.encU32 a)
          ++ Wire.encU64 c.graph.zeros.size ++ Wire.encMany Wire.encU32 c.graph.zeros
          ++ Wire.encU64 c.graph.lookups.size
          ++ (c.graph.lookups.toList.flatMap fun l =>
            Wire.encU32 l.multiplicity ++ Wire.encU64 l.args.size ++ Wire.encMany Wire.encU32 l.args))
  ⟨bytes.toArray⟩

/-- Compute the canonical 64-byte Pure-`v7` (`zk = false`) or Pure-`v7-zk` (`zk = true`)
circuit digest embedded at offset `[6..70)` of a layout-8 / layout-9 verifying key. -/
def computeAccFfiV7VkDigest (zk : Bool) (circuits : Array KeyCircuit) (userMax : Array Nat) : Digest64 :=
  (v7VkDomain zk).hashBytes (accFfiV7VkDigestPreimage circuits userMax)

/-- Preprocessed trailer consistency check (`Key.trailerOk` for `v7` 64-byte `Digest64`). -/
def accFfiTrailer64Ok (circuits : Array KeyCircuit) (commit : Option Digest64)
    (indices : Array (Option Nat)) : Bool := Id.run do
  if indices.size != circuits.size then return false
  let mut ranked := 0
  for ci in [0:circuits.size] do
    let hasPrep := (circuits.getD ci default).preprocessedHeight != 0
    match indices.getD ci none with
    | none => if hasPrep then return false
    | some v =>
      if !hasPrep || v != ranked then return false
      ranked := ranked + 1
  return commit.isSome == (ranked > 0)

/-- Non-zero check for 64-byte `Digest64` (rejects all-zero placeholder `vkDigest`!). -/
def digest64NonZero (d : Digest64) : Bool :=
  d.w0 != 0 || d.w1 != 0 || d.w2 != 0 || d.w3 != 0 ||
  d.w4 != 0 || d.w5 != 0 || d.w6 != 0 || d.w7 != 0

/-- Decoded, structurally validated Pure-`v7` / `v7-zk` verifying key for `AccFfi`. -/
structure DecodedAccFfiV7Key where
  sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest64
  vkDigest64 : Digest64
  hidingParams? : Option Cryptix.CertiFRI.Stark.HidingParams

/-- **Strict Pure-`v7` (`layout 8`) / `v7-zk` (`layout 9`) Verifying-Key Decoder & Validator
(`P1-2` + `P0-2` + `P2-4`)**:
1. Enforces layout `8` (`zk = false`) or layout `9` (`zk = true`), `extDegree = 5`, `batching = 1`;
2. Enforces `KeyParams.ok`, `capHeight = 0`, `stage1Pinning = true`, `meetsCdhz25Floor`, and
   exact parameter equality with `params`;
3. On layout `9` (`zk = true`), reads `fixedOuterShape = 1`, `randomizerWidth ≥ 8`, and
   `minZkLogDegree ≤ minLogDegree ≤ twoAdicity - logBlowup - 1` directly from the VK header;
4. Validates EVERY circuit via `validateAccFfiV7Circuit` (`KeyCircuit.validate` + `quotientFits`),
   enforces **non-empty algebraic constraints** (`circuits.all (fun c => 0 < c.graph.zeros.size)` —
   rejecting any degenerate `zeros := #[]` echo circuit fail-closed!), verifies `accFfiTrailer64Ok`,
   and enforces embedded `vkDigest64` is non-zero and equals `computeAccFfiV7VkDigest zk circuits userMax`! -/
def accFfiV7SystemDec (zk : Bool) (params : V7Params) : Decoder DecodedAccFfiV7Key := do
  let version ← u16
  Decoder.ensure (version == if zk then 9 else 8)
  let extDegree ← u16
  Decoder.ensure (extDegree == 5)
  let batching ← u16
  Decoder.ensure (batching == 1)
  let vkDigest64 ← v7Digest64Dec
  Decoder.ensure (digest64NonZero vkDigest64)
  let kp ← keyParams
  Decoder.ensure (kp.ok && kp.stage1Pinning)
  Decoder.ensure (kp.logBlowup == params.logBlowup)
  Decoder.ensure (kp.capHeight == params.capHeight && kp.capHeight == 0)
  Decoder.ensure (kp.logFinalPolyLen == params.logFinalPolyLen)
  Decoder.ensure (kp.maxLogArity == params.maxLogArity)
  Decoder.ensure (kp.numQueries == params.numQueries)
  Decoder.ensure (kp.commitPowBits == params.commitPowBits)
  Decoder.ensure (kp.queryPowBits == params.queryPowBits)
  Decoder.ensure (meetsCdhz25Floor params)
  let hidingParams? ←
    if zk then do
      let fixedOuter ← u16
      let randW ← u16
      let minLogDeg ← u16
      let minReq := minZkLogDegree params.numQueries 5 params.maxLogArity
      Decoder.ensure (fixedOuter == 1 && 8 ≤ randW &&
        params.logBlowup + 1 < twoAdicity &&
        minReq ≤ minLogDeg && minLogDeg ≤ twoAdicity - params.logBlowup - 1)
      pure (some {
        randomizerWidth := randW
        minLogDegree := minLogDeg
        maxLogQuotientDomain := twoAdicity
      })
    else
      pure none
  let n ← u16
  Decoder.ensure (n > 0)
  let kcs ← many keyCircuit n
  -- Reject degenerate empty-constraint circuits (`zeros.isEmpty` on any circuit)!
  Decoder.ensure (kcs.all fun c => 0 < c.graph.zeros.size)
  let prepTag ← u8
  let preprocessedCommit ←
    if prepTag == 0 then pure none
    else if prepTag == 1 then do
      let rootCount ← u16
      Decoder.ensure (rootCount == 1)
      let r ← v7Digest64Dec
      pure (some r)
    else Decoder.fail
  let preprocessedIndices ← many prepIndex n
  match kcs.mapM (validateAccFfiV7Circuit params.logBlowup zk) with
  | none => Decoder.fail
  | some userMax =>
      let computed := computeAccFfiV7VkDigest zk kcs userMax
      Decoder.ensure (computed == vkDigest64)
      Decoder.ensure (accFfiTrailer64Ok kcs preprocessedCommit preprocessedIndices)
      let maxLogDegree :=
        if zk then twoAdicity - params.logBlowup - 1
        else twoAdicity - params.logBlowup
      pure {
        sys := {
          circuits := kcs.map keyCircuitToV7Circuit
          preprocessedCommit
          preprocessedIndices
          fri := kp.toFriParams
          maxLogDegree
        }
        vkDigest64
        hidingParams?
      }

/-! ## Pure-`v7` / `v7-zk` STARK Statement Binding & Verification -/

/-- Canonical 16-claim LogUp statement binding all 64 bytes (`16 × u32` LE limbs) of
`claim.digest64` directly into the `Cryptix.CertiFRI.Stark` LogUp accumulator:
`claims[i] = #[Goldilocks.ofNat i, limb_i]`. -/
def accFfiStatementClaims (claimDigest64 : ByteArray) : Array (Array Goldilocks) :=
  let limbs := digestBytesToGoldilocksLimbs claimDigest64
  (List.range 16).toArray.map fun i =>
    #[Goldilocks.ofNat i, limbs.getD i Goldilocks.zero]

/-- Build the `acc-ffi/v7` or `acc-ffi/v7-zk` challenger seed binding protocol tag, `V7Params`,
pinned `shrinkerVkDigest64`, and canonical `claim.digest64`. -/
def accFfiStarkSeed (hdr : V7Header) (claimDigest64 : ByteArray) : ByteArray :=
  let tag := if hdr.zk then "acc-ffi/v7-zk".toUTF8 else "acc-ffi/v7".toUTF8
  let p := hdr.params
  let paramsBs :=
    pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
      (pushU64LE (pushU64LE ByteArray.empty 5) 1)
      p.logBlowup.toUInt64) p.capHeight.toUInt64) p.logFinalPolyLen.toUInt64)
      p.maxLogArity.toUInt64) p.numQueries.toUInt64) p.commitPowBits.toUInt64)
      p.queryPowBits.toUInt64
  tag ++ paramsBs ++ hdr.shrinkerVkDigest64.toBytes ++ claimDigest64

/-- Initialize the `Cryptix.CertiFRI.P3.V7.V7Challenger` for single-proof `AccFfi` STARK
verification with RFC 7693 domain separation. -/
def accFfiStarkInit (hdr : V7Header) (claimDigest64 : ByteArray) :
    Cryptix.CertiFRI.P3.V7.V7Challenger × Bool :=
  let (absDom, sqzDom) :=
    if hdr.zk then
      (Blake2bDomain.v7ZkTranscriptAbsorbSingle, Blake2bDomain.v7ZkTranscriptSqueezeSingle)
    else
      (Blake2bDomain.v7TranscriptAbsorbSingle, Blake2bDomain.v7TranscriptSqueezeSingle)
  (Cryptix.CertiFRI.P3.V7.V7Challenger.init (accFfiStarkSeed hdr claimDigest64) absDom sqzDom, true)

/-- **Full Pure-`v7` / `v7-zk` STARK Verifier for `AccFfi`**:
1. Rejects `fixedOuterShape = true` on transparent `F9 00` (`P2-4`);
2. Enforces non-free pinned 64-byte `expectedShrinkerVkDigest64` matching BOTH
   `hdr.shrinkerVkDigest64.toBytes` AND `(v7VkDomain hdr.zk).hashBytes shrinkerVkBytes`;
3. Rejects 141-byte header-only envelopes (`starkEnvelope.size ≤ v7HeaderLen`) fail-closed;
4. Enforces `hdr.extDegree = .fp5` and strictly validates `shrinkerVkBytes` via
   `accFfiV7SystemDec hdr.zk hdr.params` (`KeyParams.ok`, `stage1Pinning`, `KeyCircuit.validate`,
   `Graph.quotientFits`, `Key.trailerOk`, non-zero recomputed `vkDigest64`, non-empty `zeros`,
   and VK-driven `HidingParams` for `F9 02`);
5. Runs full `Cryptix.CertiFRI.Stark.{verifyTensor, verifyTensorMultiArity, verifyTensorZk,
   verifyTensorMultiArityZk}` over `GoldilocksExt5`, `V7Challenger`, and `prunedMmcs` /
   `hidingMmcs` (`64 B` leaf salts) bound to `accFfiStatementClaims claimDigest64`. -/
def verifyAccFfiV7Stark
    (expectedShrinkerVkDigest64 : ByteArray)
    (shrinkerVkBytes : ByteArray)
    (hdr : V7Header)
    (claimDigest64 : ByteArray)
    (starkEnvelope : ByteArray) : Except AccFfiError Unit := do
  if !hdr.zk && hdr.fixedOuterShape then
    throw .invalidTransparentFlags
  if expectedShrinkerVkDigest64.size != 64 then
    throw .badExpectedVkLength
  if hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64 then
    throw .headerVkMismatch
  if ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64 then
    throw .vkBytesDigestMismatch
  if starkEnvelope.size ≤ v7HeaderLen then
    throw .missingStarkProofBody
  if hdr.extDegree != .fp5 then
    throw .unsupportedExtDegree
  let some decodedKey := Decoder.run (accFfiV7SystemDec hdr.zk hdr.params) shrinkerVkBytes
    | throw .invalidShrinkerVk
  let sys := decodedKey.sys
  let proofBody := starkEnvelope.extract v7HeaderLen starkEnvelope.size
  let claims := accFfiStatementClaims claimDigest64
  let init := accFfiStarkInit hdr claimDigest64
  let multiArity := decide (hdr.params.maxLogArity > 1)
  let ok : Bool :=
    if hdr.zk then
      match decodedKey.hidingParams?, Decoder.run (v7ProofDecWith v7HidingPathsDec) proofBody with
      | some hp, some proof =>
        if multiArity then
          Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk hp v7ZkInputMmcs v7ZkFriMmcs
            v7StarkChallenger init sys claims proof
        else
          Cryptix.CertiFRI.Stark.verifyTensorZk hp v7ZkInputMmcs v7ZkFriMmcs
            v7StarkChallenger init sys claims proof
      | _, _ => false
    else
      match Decoder.run (v7ProofDecWith v7PrunedPathsDec) proofBody with
      | none => false
      | some proof =>
        if multiArity then
          Cryptix.CertiFRI.Stark.verifyTensorMultiArity v7InputMmcs v7FriMmcs
            v7StarkChallenger init sys claims proof
        else
          Cryptix.CertiFRI.Stark.verifyTensor v7InputMmcs v7FriMmcs
            v7StarkChallenger init sys claims proof
  unless ok do
    throw .starkVerifyFailed

/-- **Top-Level Fail-Closed `.ixffi` Verifier (`verifyAccFfiArtifact`)**:
verifies canonical encoding (`ExternAbi.wf`), `codeHash64 == B2M16(codeBytes)`,
`checkCodeSafe` (including real static CT verification when `abi.ctRequired = true`),
`V7Header.decode` (`meetsCdhz25Floor`), `v7Hdr.claimDigest64 == claim.digest64`,
pinned-VK full Pure-`v7`/`v7-zk` STARK proof (`verifyAccFfiV7Stark` with full `Key.check` +
`KeyCircuit.validate` + `Key.trailerOk` + non-empty `zeros`), and `AccFfiPolicy`.

For **production admission**, call `verifyAccFfiProduction` which binds `shrinkerVkBytes`
strictly against the committed Pure-`v7` IxVM / Aggregator verifying-key pins in
`tools/formal-aiur.keys` (`FormalAiurKeys`). -/
def verifyAccFfiArtifact
    (expectedShrinkerVkDigest64 : ByteArray)
    (shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (artifactBytes : ByteArray) : Except AccFfiError VerifiedAccFfi := do
  let art ← (decodeAccFfiArtifact artifactBytes).mapError AccFfiError.codec
  if art.claim.codeHash64 != codeHash64Of art.codeBytes then
    throw .codeHashMismatch
  if !checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes then
    throw .unsafeCode
  let v7Hdr ← (V7Header.decode art.starkEnvelope).mapError AccFfiError.headerDecode
  let claimDigest := art.claim.digest64
  if v7Hdr.claimDigest64.toBytes != claimDigest then
    throw .claimDigestMismatch
  verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes v7Hdr claimDigest art.starkEnvelope
  if !policy.allowsWithMode art.claim v7Hdr.zk then
    throw .policyViolation
  pure { claim := art.claim, codeBytes := art.codeBytes, v7Header := v7Hdr }

/-! ## Canonical Production Admission Entrypoint (`verifyAccFfiProduction`, `P0-2`) -/

/-- Committed Pure Protocol `v7` proof-checking programs pinned in `tools/formal-aiur.keys`. -/
inductive AccFfiProdProgram where
  | aggregationV7
  | aggregationV7C
  | aggregationV7A
  | ixvmC
  | ixvmA
  deriving BEq, DecidableEq, Repr, Inhabited

def AccFfiProdProgram.keyName : AccFfiProdProgram → String
  | .aggregationV7 => "aggregation-v7"
  | .aggregationV7C => "aggregation-v7-c"
  | .aggregationV7A => "aggregation-v7-a"
  | .ixvmC => "ixvm-c"
  | .ixvmA => "ixvm-a"

private def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexPairs : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest => do
      let h ← hexNibble? hi
      let l ← hexNibble? lo
      let tail ← parseHexPairs rest
      some (UInt8.ofNat (h * 16 + l) :: tail)
  | [_] => none

/-- Pure decoder for a 128-hex-character (64-byte) digest string. -/
def decodeHex64? (s : String) : Option ByteArray := do
  if s.length != 128 then none
  let bs ← parseHexPairs s.toList
  if bs.length != 64 then none
  some ⟨bs.toArray⟩

/-- Lookup a single `vk-b2m16 <key> <128-hex>` entry in `Ix.FormalAiurKeys.text`. -/
def lookupFormalKeyHex64? (keysText key : String) : Option ByteArray :=
  let lines := (keysText.splitOn "\n").map (·.trimAscii.toString)
  let hits := lines.filterMap fun l =>
    match l.splitOn " " with
    | ["vk-b2m16", k, hex] => if k == key then decodeHex64? hex else none
    | _ => none
  match hits with
  | [bs] => some bs
  | _ => none

/-- Committed Pure Protocol `v7` production verifying-key pin `(fullVkB2m16_64, headerVkDigest64)`
for `prog` and mode `zk` from `tools/formal-aiur.keys` (`Ix.FormalAiurKeys.text`). -/
def committedProdVkPin? (prog : AccFfiProdProgram) (zk : Bool) : Option (ByteArray × ByteArray) := do
  let name := prog.keyName
  let fullKey := if zk then name ++ "-zk" else name
  let hdrKey := if zk then name ++ "-zk-vk64" else name ++ "-vk64"
  let fullB2m16 ← lookupFormalKeyHex64? Ix.FormalAiurKeys.text fullKey
  let hdrVk64 ← lookupFormalKeyHex64? Ix.FormalAiurKeys.text hdrKey
  pure (fullB2m16, hdrVk64)

/-- Structural proof that any decoded 128-hex digest has exact size 64 bytes. -/
theorem decodeHex64?_size {s : String} {bs : ByteArray} (h : decodeHex64? s = some bs) :
    bs.size = 64 := by
  unfold decodeHex64? at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · cases hp : parseHexPairs s.toList with
    | none => simp [hp] at h
    | some list =>
        simp only [hp] at h
        split at h
        · cases h
        · rename_i hne
          simp only [Option.some.injEq] at h
          subst h
          have hlen : list.length = 64 := by
            cases hbeq : (list.length == 64) with
            | false => simp [bne, hbeq] at hne
            | true => exact beq_iff_eq.mp hbeq
          change list.toArray.size = 64
          rw [List.size_toArray]
          exact hlen

/-- Structural proof that any committed Pure-`v7` pin returned by `committedProdVkPin?`
consists of exact 64-byte `(fullVkB2m16, headerVkDigest64)` digests. -/
theorem committedProdVkPin?_size {prog : AccFfiProdProgram} {zk : Bool}
    {fullB2m16 hdrVk64 : ByteArray}
    (hp : committedProdVkPin? prog zk = some (fullB2m16, hdrVk64)) :
    fullB2m16.size = 64 ∧ hdrVk64.size = 64 := by
  have hlu : ∀ (txt key : String) (bs : ByteArray),
      lookupFormalKeyHex64? txt key = some bs → bs.size = 64 := by
    intro txt key bs h
    unfold lookupFormalKeyHex64? at h
    dsimp only at h
    generalize hhits : ((txt.splitOn "\n").map (·.trimAscii.toString)).filterMap
      (fun l => match l.splitOn " " with | ["vk-b2m16", k, hex] => if k == key then decodeHex64? hex else none | _ => none) = hits at h
    cases hits with
    | nil => cases h
    | cons x xs =>
        cases xs with
        | cons _ _ => cases h
        | nil =>
            simp only [Option.some.injEq] at h
            subst h
            have hmem : x ∈ ((txt.splitOn "\n").map (·.trimAscii.toString)).filterMap
                (fun l => match l.splitOn " " with | ["vk-b2m16", k, hex] => if k == key then decodeHex64? hex else none | _ => none) := by
              rw [hhits]; exact List.mem_cons_self
            obtain ⟨l, _, hl⟩ := List.mem_filterMap.mp hmem
            split at hl
            · split at hl
              · exact decodeHex64?_size hl
              · cases hl
            · cases hl
  unfold committedProdVkPin? at hp
  simp only [bind, Option.bind, pure] at hp
  cases h1 : lookupFormalKeyHex64? Ix.FormalAiurKeys.text (if zk then prog.keyName ++ "-zk" else prog.keyName) with
  | none => simp [h1] at hp
  | some b1 =>
      simp only [h1] at hp
      cases h2 : lookupFormalKeyHex64? Ix.FormalAiurKeys.text (if zk then prog.keyName ++ "-zk-vk64" else prog.keyName ++ "-vk64") with
      | none => simp [h2] at hp
      | some b2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact ⟨hlu _ _ _ h1, hlu _ _ _ h2⟩

/-- **Canonical Production Admission Entrypoint (`verifyAccFfiProduction`, closes `P0-2`)**:
verifies an `.ixffi` artifact strictly against a committed Pure Protocol `v7` IxVM / Aggregator
verifying key pinned in `tools/formal-aiur.keys` (`FormalAiurKeys`), refusing any synthetic or
unpinned test verifying key fail-closed:
1. Decodes `AccFfiArtifact` and `V7Header`;
2. Looks up the committed Pure-`v7` (`F9 00`) or Pure-`v7-zk` (`F9 02`) pin
   `(pinnedFullB2m16, pinnedHdrVk64)` for `prog` from `Ix.FormalAiurKeys.text`;
3. Enforces BOTH `B2M16(shrinkerVkBytes) == pinnedFullB2m16` (cryptographically locking every
   byte of `shrinkerVkBytes` to the committed IxVM / Aggregator circuit!) AND
   `shrinkerVkBytes.extract 6 70 == pinnedHdrVk64` (matching the committed header circuit digest);
4. Derives `expectedVkDigest := ((v7VkDomain v7Hdr.zk).hashBytes shrinkerVkBytes).toBytes` and
   runs full `verifyAccFfiArtifact expectedVkDigest shrinkerVkBytes policy artifactBytes`! -/
def verifyAccFfiProduction
    (prog : AccFfiProdProgram)
    (shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (artifactBytes : ByteArray) : Except AccFfiError VerifiedAccFfi := do
  let art ← (decodeAccFfiArtifact artifactBytes).mapError AccFfiError.codec
  let v7Hdr ← (V7Header.decode art.starkEnvelope).mapError AccFfiError.headerDecode
  let some (pinnedFullB2m16, pinnedHdrVk64) := committedProdVkPin? prog v7Hdr.zk
    | throw (.unpinnedProductionVk prog.keyName)
  if shrinkerVkBytes.size < 70 then
    throw (.unpinnedProductionVk prog.keyName)
  if codeHash64Of shrinkerVkBytes != pinnedFullB2m16 then
    throw (.unpinnedProductionVk prog.keyName)
  if shrinkerVkBytes.extract 6 70 != pinnedHdrVk64 then
    throw (.unpinnedProductionVk prog.keyName)
  let expectedVkDomainDigest := ((v7VkDomain v7Hdr.zk).hashBytes shrinkerVkBytes).toBytes
  verifyAccFfiArtifact expectedVkDomainDigest shrinkerVkBytes policy artifactBytes

/-! ## Soundness Extraction Lemmas (`verifyAccFfiV7Stark_ok_spec`, `verifyAccFfiArtifact_ok_spec`, `verifyAccFfiProduction_ok_spec`) -/

private theorem byteArray_eq_of_bne_false {a b : ByteArray} (h : (a != b) = false) : a = b := by
  cases hbeq : (a == b) with
  | false => simp [bne, hbeq] at h
  | true => exact ByteArray.ext (eq_of_beq (show (a.data == b.data) = true from hbeq))

/-- Exact guarantees extracted from `verifyAccFfiV7Stark ... = .ok ()`. -/
theorem verifyAccFfiV7Stark_ok_spec
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {hdr : V7Header} {claimDigest64 starkEnvelope : ByteArray}
    (hok : verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
      hdr claimDigest64 starkEnvelope = .ok ()) :
    (hdr.zk = false → hdr.fixedOuterShape = false) ∧
    expectedShrinkerVkDigest64.size = 64 ∧
    hdr.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 ∧
    v7HeaderLen < starkEnvelope.size ∧
    hdr.extDegree = .fp5 ∧
    (Decoder.run (accFfiV7SystemDec hdr.zk hdr.params) shrinkerVkBytes).isSome = true := by
  unfold verifyAccFfiV7Stark at hok
  have h0 : (!hdr.zk && hdr.fixedOuterShape) = false := by
    cases hc : (!hdr.zk && hdr.fixedOuterShape)
    · rfl
    · simp only [hc, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h0, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hok
  have h1 : (expectedShrinkerVkDigest64.size != 64) = false := by
    cases hc : (expectedShrinkerVkDigest64.size != 64)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have h2 : (hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64) = false := by
    cases hc : (hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have h3 : (((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64) = false := by
    cases hc : (((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  have h4 : ¬ (starkEnvelope.size ≤ v7HeaderLen) := by
    intro hc
    simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
    cases hok
  simp only [h4, ↓reduceIte] at hok
  have h5 : (hdr.extDegree != .fp5) = false := by
    cases hc : (hdr.extDegree != .fp5)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
  have h6 : (Decoder.run (accFfiV7SystemDec hdr.zk hdr.params) shrinkerVkBytes).isSome = true := by
    cases hdec : Decoder.run (accFfiV7SystemDec hdr.zk hdr.params) shrinkerVkBytes with
    | none => simp [hdec, throw, throwThe, MonadExceptOf.throw] at hok
    | some _ => rfl
  have hsz' : expectedShrinkerVkDigest64.size = 64 := by
    simpa [bne_iff_ne] using h1
  have hext' : hdr.extDegree = .fp5 := by
    cases hdeg : hdr.extDegree with
    | fp5 => rfl
    | fp6 => rw [hdeg] at h5; exact absurd h5 (by decide)
  have htr : hdr.zk = false → hdr.fixedOuterShape = false := by
    intro hzk; rw [hzk] at h0; simpa using h0
  exact ⟨htr, hsz', byteArray_eq_of_bne_false h2, byteArray_eq_of_bne_false h3, by omega, hext', h6⟩

/-- Exact guarantees extracted from `verifyAccFfiArtifact ... = .ok v`. -/
theorem verifyAccFfiArtifact_ok_spec
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {v : VerifiedAccFfi}
    (hok : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes = .ok v) :
    ∃ art : AccFfiArtifact,
      decodeAccFfiArtifact artifactBytes = .ok art ∧
      v.claim = art.claim ∧
      v.codeBytes = art.codeBytes ∧
      art.claim.codeHash64 = codeHash64Of art.codeBytes ∧
      checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = true ∧
      V7Header.decode art.starkEnvelope = .ok v.v7Header ∧
      meetsCdhz25Floor v.v7Header.params = true ∧
      (v.v7Header.zk = true → v.v7Header.fixedOuterShape = true ∧
        v.v7Header.saltBytes = zkLeafSaltBytes.toUInt8) ∧
      v.v7Header.claimDigest64.toBytes = art.claim.digest64 ∧
      expectedShrinkerVkDigest64.size = 64 ∧
      v.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      ((v7VkDomain v.v7Header.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 ∧
      v7HeaderLen < art.starkEnvelope.size ∧
      v.v7Header.extDegree = .fp5 ∧
      verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
        v.v7Header art.claim.digest64 art.starkEnvelope = .ok () ∧
      policy.SatisfiedWithMode art.claim v.v7Header.zk := by
  unfold verifyAccFfiArtifact at hok
  cases hdec : decodeAccFfiArtifact artifactBytes with
  | error e => simp [hdec, Except.mapError, bind, Except.bind] at hok
  | ok art =>
      simp only [hdec, Except.mapError, bind, Except.bind] at hok
      have hcode : (art.claim.codeHash64 != codeHash64Of art.codeBytes) = false := by
        cases hc : (art.claim.codeHash64 != codeHash64Of art.codeBytes)
        · rfl
        · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok; cases hok
      simp only [hcode, Bool.false_eq_true, ↓reduceIte] at hok
      have hsafe : checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = true := by
        cases hc : checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes
        · simp only [hc, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
          cases hok
        · rfl
      simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hv7 : V7Header.decode art.starkEnvelope with
      | error e => simp [hv7] at hok
      | ok hdr =>
          simp only [hv7] at hok
          have hcd : (hdr.claimDigest64.toBytes != art.claim.digest64) = false := by
            cases hc : (hdr.claimDigest64.toBytes != art.claim.digest64)
            · rfl
            · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok; cases hok
          simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hok
          cases hst : verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
              hdr art.claim.digest64 art.starkEnvelope with
          | error e => simp [hst] at hok
          | ok u =>
              cases u
              simp only [hst] at hok
              have hpol : policy.allowsWithMode art.claim hdr.zk = true := by
                cases hc : policy.allowsWithMode art.claim hdr.zk
                · simp only [hc, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
                  cases hok
                · rfl
              simp only [hpol, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                pure, Except.pure, Except.ok.injEq] at hok
              subst hok
              have hv7Spec := V10.v7Header_decode_ok_spec hv7
              have hstSpec := verifyAccFfiV7Stark_ok_spec hst
              refine ⟨art, rfl, rfl, rfl, byteArray_eq_of_bne_false hcode, hsafe, hv7,
                hv7Spec.2.2.1, ?_, byteArray_eq_of_bne_false hcd,
                hstSpec.2.1, hstSpec.2.2.1, hstSpec.2.2.2.1, hstSpec.2.2.2.2.1, hstSpec.2.2.2.2.2.1,
                hst, (accFfiPolicy_allowsWithMode_eq_true_iff policy art.claim hdr.zk).mp hpol⟩
              intro hzk
              rcases hv7Spec.2.2.2.1 with ⟨hf, _⟩ | ⟨_, hfos, hsb⟩
              · rw [hzk] at hf; cases hf
              · exact ⟨hfos, hsb⟩

/-- Exact guarantees extracted from `verifyAccFfiProduction ... = .ok v`:
proves BOTH full `verifyAccFfiArtifact` guarantees AND exact binding of `shrinkerVkBytes`
to the committed Pure-`v7` IxVM / Aggregator pin in `tools/formal-aiur.keys`! -/
theorem verifyAccFfiProduction_ok_spec
    {prog : AccFfiProdProgram} {shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {v : VerifiedAccFfi}
    (hok : verifyAccFfiProduction prog shrinkerVkBytes policy artifactBytes = .ok v) :
    ∃ pinnedFullB2m16 pinnedHdrVk64 : ByteArray,
      committedProdVkPin? prog v.v7Header.zk = some (pinnedFullB2m16, pinnedHdrVk64) ∧
      70 ≤ shrinkerVkBytes.size ∧
      codeHash64Of shrinkerVkBytes = pinnedFullB2m16 ∧
      shrinkerVkBytes.extract 6 70 = pinnedHdrVk64 ∧
      verifyAccFfiArtifact ((v7VkDomain v.v7Header.zk).hashBytes shrinkerVkBytes).toBytes
        shrinkerVkBytes policy artifactBytes = .ok v := by
  unfold verifyAccFfiProduction at hok
  cases hdec : decodeAccFfiArtifact artifactBytes with
  | error e => simp [hdec, Except.mapError, bind, Except.bind] at hok
  | ok art =>
      simp only [hdec, Except.mapError, bind, Except.bind] at hok
      cases hv7 : V7Header.decode art.starkEnvelope with
      | error e => simp [hv7] at hok
      | ok hdr =>
          simp only [hv7] at hok
          cases hpin : committedProdVkPin? prog hdr.zk with
          | none => simp [hpin, throw, throwThe, MonadExceptOf.throw] at hok
          | some pair =>
              rcases pair with ⟨pFull, pHdr⟩
              simp only [hpin] at hok
              have hsz : ¬ (shrinkerVkBytes.size < 70) := by
                intro hlt; simp [hlt, throw, throwThe, MonadExceptOf.throw] at hok
              simp only [hsz, ↓reduceIte] at hok
              have hfull : (codeHash64Of shrinkerVkBytes != pFull) = false := by
                cases hc : (codeHash64Of shrinkerVkBytes != pFull)
                · rfl
                · simp [hc, throw, throwThe, MonadExceptOf.throw] at hok
              simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hok
              have hhdr : (shrinkerVkBytes.extract 6 70 != pHdr) = false := by
                cases hc : (shrinkerVkBytes.extract 6 70 != pHdr)
                · rfl
                · simp [hc, throw, throwThe, MonadExceptOf.throw] at hok
              simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at hok
              obtain ⟨art', hdec', _, _, _, _, hv7', _⟩ := verifyAccFfiArtifact_ok_spec hok
              rw [hdec] at hdec'; cases hdec'
              rw [hv7] at hv7'; cases hv7'
              exact ⟨pFull, pHdr, hpin, by omega, byteArray_eq_of_bne_false hfull,
                byteArray_eq_of_bne_false hhdr, hok⟩

/-! ## Fail-Closed Negative Soundness Theorems -/

/-- **Negative Theorem 1 (`verifyAccFfi_rejects_header_only`)**:
any artifact carrying a 141-byte (or shorter) header-only `v7` envelope is rejected fail-closed! -/
theorem verifyAccFfi_rejects_header_only
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hlen : art.starkEnvelope.size ≤ v7HeaderLen) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, _, _, _, _, _, _, _, hgt, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'
      cases Option.some.inj (show some art = some art' by injection hdec'; congr)
      omega

/-- **Negative Theorem 2 (`verifyAccFfi_rejects_vk_mismatch`)**:
any artifact whose `V7Header.shrinkerVkDigest64` or `shrinkerVkBytes` digest disagrees with the
pinned 64-byte `expectedShrinkerVkDigest64` (or whose expected digest is not 64 bytes) is
rejected fail-closed! -/
theorem verifyAccFfi_rejects_vk_mismatch
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (hmismatch : expectedShrinkerVkDigest64.size ≠ 64 ∨
      hdr.shrinkerVkDigest64.toBytes ≠ expectedShrinkerVkDigest64 ∨
      ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes ≠ expectedShrinkerVkDigest64) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, _, hsz, hvk1, hvk2, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      rcases hmismatch with h | h | h
      · exact absurd hsz h
      · exact absurd hvk1 h
      · exact absurd hvk2 h

/-- **Negative Theorem 3 (`verifyAccFfi_rejects_code_tamper`)**:
tampering with `codeBytes` (either breaking `codeHash64 == B2M16(codeBytes)` OR rewriting
`claim.codeHash64` while keeping a STARK envelope committed to a different `claim.digest64`)
is rejected fail-closed! -/
theorem verifyAccFfi_rejects_code_tamper
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (htamper : art.claim.codeHash64 ≠ codeHash64Of art.codeBytes ∨
      ∃ hdr, V7Header.decode art.starkEnvelope = .ok hdr ∧
        hdr.claimDigest64.toBytes ≠ art.claim.digest64) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, hhash, _, hv7', _, _, hcd, _, _, _, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rcases htamper with hne | ⟨hdr, hv7, hne⟩
      · exact absurd hhash hne
      · rw [hv7] at hv7'; cases hv7'
        exact absurd hcd hne

/-- **Negative Theorem 4 (`verifyAccFfi_rejects_spec_tamper`)**:
tampering with any spec-binding field of `claim` (`specConstAddr`, `symbolName`, `specDigest`,
`roleBinding`, `refinementTheoremAddr`, `abi`, `retOffset`) so that canonical `claim.digest64`
disagrees with the STARK header's `claimDigest64` is rejected fail-closed! -/
theorem verifyAccFfi_rejects_spec_tamper
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (htamper : hdr.claimDigest64.toBytes ≠ art.claim.digest64) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, hcd, _, _, _, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      exact absurd hcd htamper

/-- **Negative Theorem 5 (`verifyAccFfi_rejects_policy_violation`)**:
any artifact whose claim or envelope mode (`F9 00` vs `F9 02`) violates `policy`
(ISA feature mask, stack budget, constant-time requirement, or ZK requirement) is
rejected fail-closed! -/
theorem verifyAccFfi_rejects_policy_violation
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (hviol : ¬ policy.SatisfiedWithMode art.claim hdr.zk) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, _, _, _, _, _, _, _, hsat⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      exact absurd hsat hviol

/-- **Negative Theorem 6 (`verifyAccFfi_rejects_unsafe_cfg`)**:
any artifact whose machine code fails `checkCodeSafe` (illegal/undecodable opcode, `pop rsp`,
unaligned `rsp`, disallowed ISA feature, `call`/`syscall`/`int`/premature `ret`, off-boundary
branch target, stack imbalance/overflow, or CT violation under `abi.ctRequired = true`) is
rejected fail-closed! -/
theorem verifyAccFfi_rejects_unsafe_cfg
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hunsafe : checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = false) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, hsafe, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hunsafe] at hsafe
      cases hsafe

/-- **Negative Theorem 7 (`verifyAccFfi_rejects_invalid_or_vacuous_vk`, `P0-2`/`P1-2`)**:
any artifact whose verifying key fails `accFfiV7SystemDec` (malformed circuits, invalid
`Key.trailerOk`, wrong/zero `vkDigest64`, missing `stage1Pinning`, or vacuous `zeros := #[]`)
is rejected fail-closed! -/
theorem verifyAccFfi_rejects_invalid_or_vacuous_vk
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (hbadVk : Decoder.run (accFfiV7SystemDec hdr.zk hdr.params) shrinkerVkBytes = none) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, _, _, _, _, _, _, hst, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      have hsome := (verifyAccFfiV7Stark_ok_spec hst).2.2.2.2.2.2
      rw [hbadVk] at hsome
      cases hsome

/-- **Negative Theorem 8 (`verifyAccFfiProduction_rejects_unpinned_vk`, `P0-2`)**:
any verifying key whose `B2M16` digest does not match the committed Pure-`v7` pin in
`tools/formal-aiur.keys` for `prog` (including any synthetic test VK!) is rejected fail-closed
by `verifyAccFfiProduction`! -/
theorem verifyAccFfiProduction_rejects_unpinned_vk
    {prog : AccFfiProdProgram} {shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray}
    (hunpinned : ∀ zk pFull pHdr,
      committedProdVkPin? prog zk = some (pFull, pHdr) →
      codeHash64Of shrinkerVkBytes ≠ pFull ∨ shrinkerVkBytes.extract 6 70 ≠ pHdr) :
    (verifyAccFfiProduction prog shrinkerVkBytes policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiProduction prog shrinkerVkBytes policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨pFull, pHdr, hpin, _, hfull, hhdr, _⟩ := verifyAccFfiProduction_ok_spec hver
      rcases hunpinned v.v7Header.zk pFull pHdr hpin with h | h
      · exact absurd hfull h
      · exact absurd hhdr h

end IxCC.Argument.AccFfi
