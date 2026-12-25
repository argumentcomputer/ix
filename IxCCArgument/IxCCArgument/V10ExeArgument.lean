import Ix.Cert.V7.Envelope
import Ix.Cert.V7.Params
import Ix.Cert.Aggr.RelativizedQrom
import Cryptix.CertiFRI.Stark.Verifier
import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.CertiFRI.P3.Goldilocks
import Cryptix.CertiFRI.P3.GoldilocksExt5
import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiFRI.P3.Pruned
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.Hashers
import IxCC.Crypto.B2M16
import IxCC.CompileClaim
import IxCC.Recheck.BinaryCert
import IxCC.X86.Spec.Deterministic
import IxCC.X86.Spec.Bisim
import IxCC.X86.Spec.NoStuck
import IxCC.X86.Spec.TsoReadOnly
import IxCCCorrect.CellsGroundedSound

set_option autoImplicit false

/-!
# End-to-End `Ix 1.0` Argument-Carrying Executable Soundness Bridge (`IxCCArgument.V10ExeArgument`)

Composes:
1. Unified `E9 09 [0x00, 0x06]` executable trailer verification
   (`IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1`: `B2M16(zeroShdr(elf_core))`,
   strict `0xCC` RX page-tail sled, non-writable `PF_R | PF_X` `PT_LOAD` binding,
   duplicate-free `funId` coverage, and `X86.Ct.checkInvariants`);
2. `CertiFRI v7-128` (`F9 00`) / `v7-128-zk` (`F9 02`) header + pinned VK + **full Multi-STARK
   proof verification** (`verifyV7StarkPayload`):
   - Mandatory non-free `expectedShrinkerVkDigest64 : ByteArray` (64 B) checked equal to both
     `v7Hdr.shrinkerVkDigest64.toBytes` AND `BLAKE2b-512(vkDomain, shrinkerVkBytes).toBytes`;
   - Full `Cryptix.CertiFRI.Stark.Verify.{verifyTensor, verifyTensorMultiArity, verifyTensorZk,
     verifyTensorMultiArityZk}` verification over `Goldilocks` + `GoldilocksExt5` + `Digest64` +
     `Cryptix.CertiFRI.P3.V7.V7Challenger` (`BLAKE2b-512` RFC 7693 domain-separated) +
     `Cryptix.CertiFRI.P3.prunedMmcs` / `Cryptix.CertiFRI.Stark.hidingMmcs` (64 B keyed ZK leaf salts),
     binding public claims directly to `(v7Hdr.claimDigest64, cc.commitV1, cc.elfHash)` and
     rejecting 141-byte header-only payloads and tampered/trailing proof bytes fail-closed;
3. `CompileClaimV1` (`E8 05 [0x00, 0x06] [0x07]`) commitment binding (`commitV1`, `elfHash`)
   and optional zero-disclosure `0xE1` `CommV1` private-source commitment (`commV1Commit`);
4. `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` on the verified ELF core
   `coreExe := image.extract 0 coreSz` (delivering `Admits`, `LayoutIs`, `CellsTrailedFacts`,
   `CellsCoreSafety`, `CellsFileTier1`, and `Tier2`);
5. In-TCB `Choice`-free `IxCC.X86.Spec.{Deterministic, Bisim, NoStuck, TsoReadOnly}` connecting
   emitted `ByteEval.run` directly to `specRun`, `noStuckA1A49_run` (under explicit
   `SiliconBoundary.holds`), and multi-core `tso_readOnly_lift_soundness`;
6. Closed QROM-Q1 soundness (`v10_exe_argument_capstone_qrom`) composing directly with
   `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` (`CryptixProofs.CertiFRI.Qrom.CompressedOracle`,
   `C1 = 16, C2 = 16`, dynamic tree-resolve query budget `Q + (nvVerify + nvTreeResolve) ≤ 2^128`)
   — with ZERO free `s : COState`, ZERO free `exe : ByteArray`, ZERO `V7DbExtractionWitness`,
   ZERO global axioms, ZERO `sorry`, ZERO `native_decide`, ZERO `bv_decide`.
-/

namespace IxCC.Argument.V10

open Ix.Cert.V7
open IxCC.Recheck.BinaryCert
open IxCC.X86
open IxCC.X86.Spec
open IxCC.X86.Spec.TsoReadOnly
open IxCC.Sys.Thread

/-! ## Policy & Verified Bundle -/

/-- Runtime policy enforced on an accepted `Ix 1.0` argument-carrying executable. -/
structure ExeArgPolicy where
  /-- Permitted ISA feature bits (`cert.payload.isaFeatureMask` must be a subset). -/
  allowedIsaMask : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Upper bound on attested stack size in bytes. -/
  maxStackBytes : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Require `bounds.seccompEnabled = true`. -/
  requireSeccomp : Bool := false
  /-- Permitted syscall mask (`bounds.allowedSyscallMask` must be a subset). -/
  allowedSyscallMask : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Require `ctVerified = true` (forcing RX-segment-bound `CtArtifact` checks). -/
  requireCt : Bool := false
  /-- Require `0x03` (`zkPqArg`) carrying `F9 02` (`v7-128-zk`). -/
  requireZk : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure decidable policy predicate checked over a `UnifiedBinaryCertV1`. -/
def ExeArgPolicy.allows (pol : ExeArgPolicy) (cert : UnifiedBinaryCertV1) : Bool :=
  (cert.payload.isaFeatureMask &&& (~~~pol.allowedIsaMask)) == 0 &&
  decide (cert.payload.bounds.maxStackBytes ≤ pol.maxStackBytes) &&
  (!pol.requireSeccomp || cert.payload.bounds.seccompEnabled) &&
  (cert.payload.bounds.allowedSyscallMask &&& (~~~pol.allowedSyscallMask)) == 0 &&
  (!pol.requireCt || cert.payload.ctVerified) &&
  (!pol.requireZk || cert.kind == .zkPqArg)

/-- Proposition-level meaning of `ExeArgPolicy.allows`. -/
def ExeArgPolicy.Satisfied (pol : ExeArgPolicy) (cert : UnifiedBinaryCertV1) : Prop :=
  (cert.payload.isaFeatureMask &&& (~~~pol.allowedIsaMask)) = 0 ∧
  cert.payload.bounds.maxStackBytes ≤ pol.maxStackBytes ∧
  (pol.requireSeccomp = true → cert.payload.bounds.seccompEnabled = true) ∧
  (cert.payload.bounds.allowedSyscallMask &&& (~~~pol.allowedSyscallMask)) = 0 ∧
  (pol.requireCt = true → cert.payload.ctVerified = true) ∧
  (pol.requireZk = true → cert.kind = .zkPqArg)

theorem exeArgPolicy_allows_eq_true_iff (pol : ExeArgPolicy) (cert : UnifiedBinaryCertV1) :
    pol.allows cert = true ↔ pol.Satisfied cert := by
  unfold ExeArgPolicy.allows ExeArgPolicy.Satisfied
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hisa, hstk⟩, hsec⟩, hsys⟩, hct⟩, hzk⟩
    refine ⟨hisa, hstk, ?_, hsys, ?_, ?_⟩
    · intro h; rcases hsec with hf | hs
      · simp [h] at hf
      · exact hs
    · intro h; rcases hct with hf | hc
      · simp [h] at hf
      · exact hc
    · intro h; rcases hzk with hf | hz
      · simp [h] at hf
      · cases hk : cert.kind
        · rw [hk] at hz; cases hz
        · rw [hk] at hz; cases hz
        · rfl
  · rintro ⟨hisa, hstk, hsec, hsys, hct, hzk⟩
    refine ⟨⟨⟨⟨⟨hisa, hstk⟩, ?_⟩, hsys⟩, ?_⟩, ?_⟩
    · cases hr : pol.requireSeccomp
      · exact Or.inl rfl
      · exact Or.inr (hsec hr)
    · cases hr : pol.requireCt
      · exact Or.inl rfl
      · exact Or.inr (hct hr)
    · cases hr : pol.requireZk
      · exact Or.inl rfl
      · exact Or.inr (by rw [hzk hr]; rfl)

/-- Output of the `Ix 1.0` argument-carrying executable verifier. -/
structure VerifiedV10Bundle where
  cert : UnifiedBinaryCertV1
  v7Header : V7Header
  compileClaim : CompileClaimV1
  deriving BEq

/-- Format `V7Header.HeaderError` concisely for error reporting. -/
def headerErrorMsg : HeaderError → String
  | .legacyIxStark7Rejected => "legacy IXSTARK7 envelope rejected"
  | .truncated need avail => s!"v7 header truncated (need {need}, got {avail})"
  | .invalidTag b0 b1 => s!"invalid v7 tag ({b0}, {b1})"
  | .invalidVersion maj min => s!"invalid v7 IxVersion ({maj}, {min})"
  | .invalidExtDegree b => s!"invalid v7 ext degree ({b})"
  | .invalidFlags f => s!"invalid v7 flags ({f})"
  | .missingFixedOuterShape => "v7-128-zk requires fixedOuterShape = true"
  | .invalidSaltBytes zk s => s!"invalid v7 saltBytes (zk={zk}, got {s})"
  | .paramsBelowCdhz25Floor => "v7 params below CDHZ25 128-bit PQ floor"
  | .digestDecodeFailed => "v7 digest decode failed"

/-! ## Real `CertiFRI v7-128` / `v7-128-zk` Multi-STARK Verifier (`P0-2.1`) -/

section V7StarkVerifier

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.Wire

/-- Serialize a row of `GoldilocksExt5` elements as 40 little-endian bytes per element. -/
def ext5RowBytes (row : Array GoldilocksExt5) : ByteArray :=
  row.foldl GoldilocksExt5.pushBytes (ByteArray.emptyWithCapacity (40 * row.size))

/-- Serialize a salted base-field row (`Goldilocks ⊕ Digest64`) for `v7-128-zk` Merkle leaves. -/
def zkBaseSaltRowBytes (row : Array (Goldilocks ⊕ Digest64)) : ByteArray :=
  row.foldl (fun acc e => match e with
    | .inl x => x.pushBytes acc
    | .inr s => pushDigest64 acc s) ByteArray.empty

/-- Serialize a salted `Fp^5` row (`GoldilocksExt5 ⊕ Digest64`) for `v7-128-zk` FRI leaves. -/
def zkExt5SaltRowBytes (row : Array (GoldilocksExt5 ⊕ Digest64)) : ByteArray :=
  row.foldl (fun acc e => match e with
    | .inl x => x.pushBytes acc
    | .inr s => pushDigest64 acc s) ByteArray.empty

/-- `BLAKE2b-512` Merkle hasher for transparent `v7-128` (`F9 00`) base-field trace matrices. -/
def v7BaseHasher : MerkleHasher Goldilocks Digest64 where
  hashRows row := Blake2bDomain.v7MerkleLeaf.hashBytes (Hashers.rowBytes row)
  compress := Blake2bDomain.v7MerkleCompress.compressPair

/-- `BLAKE2b-512` Merkle hasher for transparent `v7-128` (`F9 00`) `Fp^5` FRI codewords. -/
def v7Ext5Hasher : MerkleHasher GoldilocksExt5 Digest64 where
  hashRows row := Blake2bDomain.v7MerkleLeaf.hashBytes (ext5RowBytes row)
  compress := Blake2bDomain.v7MerkleCompress.compressPair

/-- `BLAKE2b-512` salted Merkle hasher (`64 B` salt) for `v7-128-zk` (`F9 02`) trace matrices. -/
def v7ZkBaseSaltHasher : MerkleHasher (Goldilocks ⊕ Digest64) Digest64 where
  hashRows row := Blake2bDomain.v7ZkMerkleLeaf.hashBytes (zkBaseSaltRowBytes row)
  compress := Blake2bDomain.v7ZkMerkleCompress.compressPair

/-- `BLAKE2b-512` salted Merkle hasher (`64 B` salt) for `v7-128-zk` (`F9 02`) `Fp^5` FRI codewords. -/
def v7ZkExt5SaltHasher : MerkleHasher (GoldilocksExt5 ⊕ Digest64) Digest64 where
  hashRows row := Blake2bDomain.v7ZkMerkleLeaf.hashBytes (zkExt5SaltRowBytes row)
  compress := Blake2bDomain.v7ZkMerkleCompress.compressPair

/-- Transparent `v7-128` pruned `BLAKE2b-512` MMCS over `Goldilocks` trace matrices. -/
def v7InputMmcs : Mmcs Goldilocks Digest64 := prunedMmcs v7BaseHasher

/-- Transparent `v7-128` pruned `BLAKE2b-512` MMCS over `GoldilocksExt5` FRI layers. -/
def v7FriMmcs : Mmcs GoldilocksExt5 Digest64 := prunedMmcs v7Ext5Hasher

/-- Hiding `v7-128-zk` salted (`64 B`) pruned `BLAKE2b-512` MMCS over `Goldilocks` trace matrices. -/
def v7ZkInputMmcs : Mmcs Goldilocks Digest64 :=
  Cryptix.CertiFRI.Stark.hidingMmcs (prunedMmcs v7ZkBaseSaltHasher)

/-- Hiding `v7-128-zk` salted (`64 B`) pruned `BLAKE2b-512` MMCS over `GoldilocksExt5` FRI layers. -/
def v7ZkFriMmcs : Mmcs GoldilocksExt5 Digest64 :=
  Cryptix.CertiFRI.Stark.hidingMmcs (prunedMmcs v7ZkExt5SaltHasher)

/-- `Cryptix.CertiFRI.Challenger` instance wrapping `Cryptix.CertiFRI.P3.V7.V7Challenger` (`BLAKE2b-512` RFC 7693
domain-separated) with a sticky `ok` flag that fails closed on rejection-sampling exhaustion. -/
def v7StarkChallenger :
    Challenger (Cryptix.CertiFRI.P3.V7.V7Challenger × Bool) Goldilocks GoldilocksExt5 Digest64 where
  observe st obs :=
    let (c, ok) := st
    let c' := match obs with
      | .base x => c.observeBase x
      | .ext e => c.observeExt5 e
      | .digest d => c.observeDigest64 d
    (c', ok)
  sampleExt st :=
    let (c, ok) := st
    match c.sampleExt5Aux 64 with
    | (c', some e) => (e, (c', ok))
    | (c', none) => (GoldilocksExt5.zero, (c', false))
  sampleBits st bits :=
    let (c, ok) := st
    let (c', w) := c.sampleBits bits
    (w.toNat, (c', ok))
  ok st := st.2

/-- Decode a 64-byte `BLAKE2b-512` `Digest64` (`8 × u64` LE). -/
def v7Digest64Dec : Decoder Digest64 := do
  let w0 ← u64; let w1 ← u64; let w2 ← u64; let w3 ← u64
  let w4 ← u64; let w5 ← u64; let w6 ← u64; let w7 ← u64
  pure ⟨UInt64.ofNat w0, UInt64.ofNat w1, UInt64.ofNat w2, UInt64.ofNat w3,
        UInt64.ofNat w4, UInt64.ofNat w5, UInt64.ofNat w6, UInt64.ofNat w7⟩

/-- Decode a canonical `GoldilocksExt5` element (`5 × felt`). -/
def v7Ext5Dec : Decoder GoldilocksExt5 := do
  let c0 ← felt; let c1 ← felt; let c2 ← felt; let c3 ← felt; let c4 ← felt
  pure ⟨c0, c1, c2, c3, c4⟩

/-- Decode a Merkle cap containing exactly one 64-byte `Digest64` root (`capHeight = 0`). -/
def v7Cap1Dec : Decoder Digest64 := do
  let n ← u64
  Decoder.ensure (n == 1)
  v7Digest64Dec

/-- Decode a `PrunedPaths Digest64` Merkle multi-opening. -/
def v7PrunedPathsDec : Decoder (PrunedPaths Digest64) := do
  let siblingHashes ← vec v7Digest64Dec
  pure { siblingHashes }

/-- Decode a `v7-128-zk` `HidingMultiProof Digest64 (PrunedPaths Digest64)` (`64 B` leaf salts). -/
def v7HidingPathsDec : Decoder (HidingMultiProof Digest64 (PrunedPaths Digest64)) := do
  let salts ← vec (vec v7Digest64Dec)
  let pruned ← v7PrunedPathsDec
  pure { salts, pruned }

/-- Decode one `BatchOpening Goldilocks P`. -/
def v7BatchOpeningDec {P : Type} (proof : Decoder P) : Decoder (Cryptix.CertiFRI.BatchOpening Goldilocks P) := do
  let openedValues ← vec (vec (vec felt))
  let openingProof ← proof
  pure { openedValues, openingProof }

/-- Decode one `CommitPhaseStep GoldilocksExt5 P`. -/
def v7CommitPhaseStepDec {P : Type} (proof : Decoder P) :
    Decoder (Cryptix.CertiFRI.CommitPhaseStep GoldilocksExt5 P) := do
  let logArity ← u8
  let siblingValues ← vec (vec v7Ext5Dec)
  let openingProof ← proof
  pure { logArity, siblingValues, openingProof }

/-- Decode a `FriProof Goldilocks GoldilocksExt5 Digest64 P P`. -/
def v7FriProofDec {P : Type} (proof : Decoder P) :
    Decoder (Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let commitPhaseCommits ← vec v7Cap1Dec
  let commitPowWitnesses ← vec felt
  let inputOpenings ← vec (v7BatchOpeningDec proof)
  let commitPhaseOpenings ← vec (v7CommitPhaseStepDec proof)
  let finalPoly ← vec v7Ext5Dec
  let queryPowWitness ← felt
  pure ⟨commitPhaseCommits, commitPowWitnesses, inputOpenings, commitPhaseOpenings,
    finalPoly, queryPowWitness⟩

/-- Decode an opened OOD round of `GoldilocksExt5` values. -/
def v7OpenedRoundDec : Decoder (Array (Array (Array GoldilocksExt5))) :=
  vec (vec (vec v7Ext5Dec))

/-- Decode a `Proof Goldilocks GoldilocksExt5 Digest64 P P` (strictly consuming all bytes). -/
def v7ProofDecWith {P : Type} (proof : Decoder P) :
    Decoder (Cryptix.CertiFRI.Stark.Proof Goldilocks GoldilocksExt5 Digest64 P P) := do
  let active ← vec Wire.bool
  let stage1Commit ← v7Cap1Dec
  let stage2Commit ← v7Cap1Dec
  let quotientCommit ← v7Cap1Dec
  let intermediateAccumulators ← vec v7Ext5Dec
  let logDegrees ← vec u8
  let openingProof ← v7FriProofDec proof
  let quotientOpened ← v7OpenedRoundDec
  let prepTag ← u8
  let preprocessedOpened ←
    if prepTag == 0 then pure #[]
    else if prepTag == 1 then do
      let r ← v7OpenedRoundDec
      Decoder.ensure (!r.isEmpty)
      pure r
    else Decoder.fail
  let stage1Opened ← v7OpenedRoundDec
  let stage2Opened ← v7OpenedRoundDec
  pure {
    active, stage1Commit, stage2Commit, quotientCommit,
    intermediateAccumulators, logDegrees,
    quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
    openingProof
  }

/-- Convert a decoded `Wire.KeyCircuit` into a `Cryptix.CertiFRI.Stark.Circuit Goldilocks` for `Fp^5`. -/
def keyCircuitToV7Circuit (c : KeyCircuit) : Cryptix.CertiFRI.Stark.Circuit Goldilocks :=
  let groups := c.lookupGroups
  { graph := c.graph
    mainWidth := c.mainWidth
    preprocessedWidth := c.preprocessedWidth
    preprocessedHeight := c.preprocessedHeight
    stage2Width := groups * 5
    lookupGroupSize := c.lookupGroupSize
    constraintCount := c.graph.zeros.size + groups * 5
    maxConstraintDegree := c.maxConstraintDegree }

/-- Decode a `v7` `System Goldilocks Digest64` verifying key and enforce exact agreement with
the `V7Params` committed in `V7Header` (`extDegree = 5`, `batching = 1`, `capHeight = 0`). -/
def v7SystemDec (params : V7Params) : Decoder (Cryptix.CertiFRI.Stark.System Goldilocks Digest64) := do
  let version ← u16
  Decoder.ensure (version == 7)
  let extDegree ← u16
  Decoder.ensure (extDegree == 5)
  let batching ← u16
  Decoder.ensure (batching == 1)
  let _vkDigest ← v7Digest64Dec
  let kp ← keyParams
  Decoder.ensure (kp.logBlowup == params.logBlowup)
  Decoder.ensure (kp.capHeight == params.capHeight && kp.capHeight == 0)
  Decoder.ensure (kp.logFinalPolyLen == params.logFinalPolyLen)
  Decoder.ensure (kp.maxLogArity == params.maxLogArity)
  Decoder.ensure (kp.numQueries == params.numQueries)
  Decoder.ensure (kp.commitPowBits == params.commitPowBits)
  Decoder.ensure (kp.queryPowBits == params.queryPowBits)
  let n ← u16
  Decoder.ensure (n > 0)
  let kcs ← many keyCircuit n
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
  let maxLogDegree := 32 - params.logBlowup
  pure {
    circuits := kcs.map keyCircuitToV7Circuit
    preprocessedCommit
    preprocessedIndices
    fri := kp.toFriParams
    maxLogDegree
  }

/-- Pack a 64-byte digest into 16 canonical Goldilocks limbs (`u32` LE each, `< 2^32 < p`). -/
def digestBytesToGoldilocksLimbs (bs : ByteArray) : Array Goldilocks :=
  (List.range 16).toArray.map fun i =>
    let off := 4 * i
    let b0 := (if h : off < bs.size then bs[off] else 0).toNat
    let b1 := (if h : off + 1 < bs.size then bs[off + 1] else 0).toNat
    let b2 := (if h : off + 2 < bs.size then bs[off + 2] else 0).toNat
    let b3 := (if h : off + 3 < bs.size then bs[off + 3] else 0).toNat
    Goldilocks.ofNat (b0 + 256 * (b1 + 256 * (b2 + 256 * b3)))

/-- Construct the canonical STARK public claims binding `V7Header` (`claimDigest64`) and
`CompileClaimV1` (`commitV1`, `elfHash`) directly into the `Cryptix.CertiFRI.Stark` LogUp claims
accumulator. -/
def v7StatementClaims (hdr : V7Header) (cc : CompileClaimV1) : Array (Array Goldilocks) :=
  #[digestBytesToGoldilocksLimbs hdr.claimDigest64.toBytes ++
    digestBytesToGoldilocksLimbs cc.elfHash.hash]

/-- Build the `v7` / `v7-zk` challenger seed binding protocol tag, `V7Params`, pinned
`shrinkerVkDigest64`, `claimDigest64`, and `elfHash`. -/
def v7StarkSeed (hdr : V7Header) (cc : CompileClaimV1) : ByteArray :=
  let tag := if hdr.zk then "multi-stark/v7-zk".toUTF8 else "multi-stark/v7".toUTF8
  let p := hdr.params
  let paramsBs :=
    pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
      (pushU64LE (pushU64LE ByteArray.empty 5) 1)
      p.logBlowup.toUInt64) p.capHeight.toUInt64) p.logFinalPolyLen.toUInt64)
      p.maxLogArity.toUInt64) p.numQueries.toUInt64) p.commitPowBits.toUInt64)
      p.queryPowBits.toUInt64
  tag ++ paramsBs ++ hdr.shrinkerVkDigest64.toBytes ++ hdr.claimDigest64.toBytes ++ cc.elfHash.hash

/-- Initialize the `Cryptix.CertiFRI.P3.V7.V7Challenger` for single-proof `v7` / `v7-zk` STARK
verification with RFC 7693 domain separation. -/
def v7StarkInit (hdr : V7Header) (cc : CompileClaimV1) :
    Cryptix.CertiFRI.P3.V7.V7Challenger × Bool :=
  let (absDom, sqzDom) :=
    if hdr.zk then
      (Blake2bDomain.v7ZkTranscriptAbsorbSingle, Blake2bDomain.v7ZkTranscriptSqueezeSingle)
    else
      (Blake2bDomain.v7TranscriptAbsorbSingle, Blake2bDomain.v7TranscriptSqueezeSingle)
  (Cryptix.CertiFRI.P3.V7.V7Challenger.init (v7StarkSeed hdr cc) absDom sqzDom, true)

/-- **Full `CertiFRI v7-128` / `v7-128-zk` Multi-STARK Verification (`P0-2.1`):**
1. Enforces `expectedShrinkerVkDigest64.size == 64`, `hdr.shrinkerVkDigest64.toBytes ==
   expectedShrinkerVkDigest64`, AND `(vkDomain.hashBytes shrinkerVkBytes).toBytes ==
   expectedShrinkerVkDigest64` (failing closed on any VK mismatch or tampering);
2. Rejects header-only payloads (`innerPayload.size ≤ v7HeaderLen = 141`) fail-closed;
3. Decodes `shrinkerVkBytes` into a `Cryptix.CertiFRI.Stark.System Goldilocks Digest64` matching
   `hdr.params` (`extDegree = 5`) and strictly decodes the STARK proof body after offset 141
   (rejecting truncated or trailing bytes);
4. Runs full `Cryptix.CertiFRI.Stark.{verifyTensor, verifyTensorMultiArity, verifyTensorZk,
   verifyTensorMultiArityZk}` over `GoldilocksExt5`, `V7Challenger` (`BLAKE2b-512`), and
   `prunedMmcs` / `hidingMmcs` (64 B salts) against `v7StatementClaims hdr cc`. -/
def v7VkDomain (zk : Bool) : Blake2bDomain :=
  if zk then Blake2bDomain.v7ZkVerifyingKey else Blake2bDomain.v7VerifyingKey

def verifyV7StarkPayload
    (expectedShrinkerVkDigest64 : ByteArray)
    (shrinkerVkBytes : ByteArray)
    (hdr : V7Header)
    (cc : CompileClaimV1)
    (innerPayload : ByteArray) : Except String Unit := do
  if expectedShrinkerVkDigest64.size != 64 then
    throw "v10 exe argument: expectedShrinkerVkDigest64 must be 64 bytes"
  if hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64 then
    throw "v10 exe argument: v7 shrinkerVkDigest64 does not match pinned expectedShrinkerVkDigest64"
  if ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64 then
    throw "v10 exe argument: shrinkerVkBytes digest does not match pinned expectedShrinkerVkDigest64"
  if innerPayload.size ≤ v7HeaderLen then
    throw "v10 exe argument: missing v7 STARK proof body after 141-byte header"
  if hdr.extDegree != .fp5 then
    throw "v10 exe argument: v7 STARK verifier requires Fp^5 (extDegree = 5)"
  let some sys := Decoder.run (v7SystemDec hdr.params) shrinkerVkBytes
    | throw "v10 exe argument: invalid v7 STARK shrinker verifying key"
  let proofBody := innerPayload.extract v7HeaderLen innerPayload.size
  let claims := v7StatementClaims hdr cc
  let init := v7StarkInit hdr cc
  let multiArity := decide (hdr.params.maxLogArity > 1)
  let ok : Bool :=
    if hdr.zk then
      match Decoder.run (v7ProofDecWith v7HidingPathsDec) proofBody with
      | none => false
      | some proof =>
        let hp := Cryptix.CertiFRI.Stark.HidingParams.ofFri sys.fri 5 32
        if multiArity then
          Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk hp v7ZkInputMmcs v7ZkFriMmcs
            v7StarkChallenger init sys claims proof
        else
          Cryptix.CertiFRI.Stark.verifyTensorZk hp v7ZkInputMmcs v7ZkFriMmcs
            v7StarkChallenger init sys claims proof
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
    throw "v10 exe argument: CertiFRI v7 STARK verification failed"

/-- Exact guarantees extracted from `verifyV7StarkPayload ... = .ok ()`. -/
theorem verifyV7StarkPayload_ok_spec
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {hdr : V7Header} {cc : CompileClaimV1} {innerPayload : ByteArray}
    (hok : verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes hdr cc innerPayload = .ok ()) :
    expectedShrinkerVkDigest64.size = 64 ∧
    hdr.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 ∧
    v7HeaderLen < innerPayload.size ∧
    hdr.extDegree = .fp5 := by
  unfold verifyV7StarkPayload at hok
  have h1 : (expectedShrinkerVkDigest64.size != 64) = false := by
    cases hc : (expectedShrinkerVkDigest64.size != 64)
    · rfl
    · simp only [hc, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hok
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
  have h4 : ¬ (innerPayload.size ≤ v7HeaderLen) := by
    intro hc
    simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
    cases hok
  simp only [h4, ↓reduceIte] at hok
  have h5 : (hdr.extDegree != .fp5) = false := by
    cases hc : (hdr.extDegree != .fp5)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  have hsz' : expectedShrinkerVkDigest64.size = 64 := by
    simpa [bne_iff_ne] using h1
  have hvk1' : hdr.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 := by
    cases hbeq : (hdr.shrinkerVkDigest64.toBytes == expectedShrinkerVkDigest64) with
    | false => simp [bne, hbeq] at h2
    | true => exact ByteArray.ext (eq_of_beq (show (hdr.shrinkerVkDigest64.toBytes.data == expectedShrinkerVkDigest64.data) = true from hbeq))
  have hvk2' : ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 := by
    cases hbeq : (((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes == expectedShrinkerVkDigest64) with
    | false => simp [bne, hbeq] at h3
    | true => exact ByteArray.ext (eq_of_beq (show (((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes.data == expectedShrinkerVkDigest64.data) = true from hbeq))
  have hlen' : v7HeaderLen < innerPayload.size := by omega
  have hext' : hdr.extDegree = .fp5 := by
    cases hdeg : hdr.extDegree with
    | fp5 => rfl
    | fp6 =>
      rw [hdeg] at h5
      exact absurd h5 (by decide)
  exact ⟨hsz', hvk1', hvk2', hlen', hext'⟩

end V7StarkVerifier

/-- Check whether `ph` is a readable, executable, non-writable `PT_LOAD` segment bounded in `coreSz`. -/
theorem isRxLoadSegment_eq_true_spec {coreSz : Nat} {ph : X86.Exe.Read.ProgramHeader}
    (h : isRxLoadSegment coreSz ph = true) :
    ph.kind = 1 ∧
    (ph.flags &&& 1) ≠ 0 ∧
    (ph.flags &&& 4) ≠ 0 ∧
    (ph.flags &&& 2) = 0 ∧
    ph.offset ≤ coreSz ∧
    ph.fileSize ≤ coreSz - ph.offset ∧
    ph.fileSize ≤ ph.memorySize := by
  unfold isRxLoadSegment at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Check that `artBoundToElfRx` yields an actual non-writable RX `PT_LOAD` segment holding `art.text`. -/
theorem artBoundToElfRx_eq_true_spec {image : ByteArray} {coreSz : Nat}
    {programs : List X86.Exe.Read.ProgramHeader} {art : CtArtifact}
    (h : artBoundToElfRx image coreSz programs art = true) :
    ∃ ph ∈ programs,
      ph.kind = 1 ∧
      (ph.flags &&& 1) ≠ 0 ∧
      (ph.flags &&& 4) ≠ 0 ∧
      (ph.flags &&& 2) = 0 ∧
      ph.offset ≤ coreSz ∧
      ph.fileSize ≤ coreSz - ph.offset ∧
      ph.fileSize ≤ ph.memorySize ∧
      art.text.size > 0 ∧
      art.entryOff < art.text.size ∧
      ph.address ≤ art.textBase.toNat ∧
      art.textBase.toNat - ph.address ≤ ph.fileSize ∧
      art.text.size ≤ ph.fileSize - (art.textBase.toNat - ph.address) ∧
      image.extract (ph.offset + (art.textBase.toNat - ph.address))
        (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text := by
  unfold artBoundToElfRx at h
  rw [List.any_eq_true] at h
  obtain ⟨ph, hmem, hmatch⟩ := h
  unfold artMatchesRxSegment at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨hrx, hsz⟩, hent⟩, haddr⟩, hdiff⟩, htfit⟩, hbytes⟩
  have ⟨hk, hx, hr, hw, hoff, hfs, hms⟩ := isRxLoadSegment_eq_true_spec hrx
  exact ⟨ph, hmem, hk, hx, hr, hw, hoff, hfs, hms, hsz, hent, haddr, hdiff, htfit, hbytes⟩

/-- Verify an `Ix 1.0` argument-carrying executable bundle:
1. Decodes `E9 09 [0x00, 0x06]` trailer and verifies `B2M16(zeroShdr(elf_core))`, strict
   `0xCC` RX tail sled, and (when `ctVerified = true`) exact duplicate-free `CtArtifact`
   RX-segment text binding & `X86.Ct.checkInvariants`;
2. Rejects `0x01` (`recheckCert`) and requires strict bijective `0x02 ↔ F9 00` / `0x03 ↔ F9 02`;
3. Decodes the `141`-byte `CertiFRI v7-128` / `v7-128-zk` header enforcing `IxVersion = [0x00, 0x06]`,
   `meetsCdhz25Floor`, and for `F9 02`: `fixedOuterShape = true` & `saltBytes = 64`;
4. Parses `CompileClaimV1` (`E8 05 [0x00, 0x06] [0x07]`) and binds `commitV1`, `elfHash`, and
   `v7Header.claimDigest64` to the trailer's `publicPropertyClaim` and `coreB2m16Root`;
5. Pins `v7Header.shrinkerVkDigest64` and `shrinkerVkBytes` to `expectedShrinkerVkDigest64`
   and runs **full `Cryptix.CertiFRI.Stark` Multi-STARK verification** (`verifyV7StarkPayload`),
   rejecting 141-byte header-only payloads, VK mismatches, and tampered proof bytes fail-closed;
6. Enforces `ExeArgPolicy` (`isaFeatureMask`, `maxStackBytes`, `seccompEnabled`, `allowedSyscallMask`,
   `ctVerified`, `requireZk`). -/
def verifyV10ExeArgumentBundle
    (expectedShrinkerVkDigest64 : ByteArray)
    (shrinkerVkBytes : ByteArray)
    (image : ByteArray) (coreSz : Nat)
    (certBytes : ByteArray) (claimBytes : ByteArray)
    (policy : ExeArgPolicy := {})
    (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := none) :
    Except String VerifiedV10Bundle := do
  let cert ← verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds?
  if cert.kind == .recheckCert then
    throw "v10 exe argument: kind 0x01 (recheckCert) is not a PQ argument bundle"
  let v7Hdr ← (V7Header.decode cert.payload.innerPayload).mapError headerErrorMsg
  if cert.kind == .transparentPqArg && v7Hdr.zk then
    throw "v10 exe argument: kind 0x02 (transparentPqArg) must carry F9 00, not F9 02"
  if cert.kind == .zkPqArg && !v7Hdr.zk then
    throw "v10 exe argument: kind 0x03 (zkPqArg) must carry F9 02, not F9 00"
  let some cc := CompileClaimV1.ofClaimBytes claimBytes
    | throw "v10 exe argument: invalid CompileClaimV1 (E8 05 [0x00, 0x06] [0x07]) bytes"
  if cc.commitV1 != cert.payload.publicPropertyClaim then
    throw "v10 exe argument: CompileClaimV1.commitV1 does not match publicPropertyClaim"
  if cc.elfHash != cert.payload.coreB2m16Root then
    throw "v10 exe argument: CompileClaimV1.elfHash does not match coreB2m16Root"
  if v7Hdr.claimDigest64.toBytes != cert.payload.publicPropertyClaim.hash then
    throw "v10 exe argument: v7 claimDigest64 does not match publicPropertyClaim"
  verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes v7Hdr cc cert.payload.innerPayload
  if !policy.allows cert then
    throw "v10 exe argument: trailer violates ExeArgPolicy (ISA/stack/seccomp/CT/ZK)"
  pure { cert, v7Header := v7Hdr, compileClaim := cc }

/-! ## `V7Header.decode` Structural Soundness -/

/-- Exact guarantees extracted from `V7Header.decode bs = .ok h`. -/
theorem v7Header_decode_ok_spec {bs : ByteArray} {h : V7Header}
    (hok : V7Header.decode bs = .ok h) :
    isLegacyIxStark7 bs = false ∧
    v7HeaderLen ≤ bs.size ∧
    meetsCdhz25Floor h.params = true ∧
    ((h.zk = false ∧ h.saltBytes = 0) ∨
     (h.zk = true ∧ h.fixedOuterShape = true ∧ h.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
    h.shrinkerVkDigest64.toBytes.size = 64 ∧
    h.claimDigest64.toBytes.size = 64 := by
  unfold V7Header.decode at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok
  · repeat (first | cases hok | split at hok)
    all_goals
      refine ⟨?_, ?_, ?_, ?_, Ix.Crypto.Blake2b512.Digest64.toBytes_size _,
        Ix.Crypto.Blake2b512.Digest64.toBytes_size _⟩ <;> simp_all
  · repeat (first | cases hok | split at hok)
    all_goals
      refine ⟨?_, ?_, ?_, ?_, Ix.Crypto.Blake2b512.Digest64.toBytes_size _,
        Ix.Crypto.Blake2b512.Digest64.toBytes_size _⟩ <;> simp_all
  · cases hok

/-! ## Unconditional Verifier Soundness & Fail-Closed Rejection Theorems -/

/-- Full structural & cryptographic verifier guarantees of an accepted
`verifyV10ExeArgumentBundle` call (unconditional — zero cryptographic or silicon assumptions
needed to extract all verified structural/pinned-VK/STARK checks). -/
theorem verifyV10ExeArgumentBundle_ok_spec
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hok : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    decodeUnifiedV1 certBytes = .ok b.cert ∧
    64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
    IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) = b.cert.payload.coreB2m16Root ∧
    X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
    b.cert.kind ≠ .recheckCert ∧
    V7Header.decode b.cert.payload.innerPayload = .ok b.v7Header ∧
    meetsCdhz25Floor b.v7Header.params = true ∧
    ((b.cert.kind = .transparentPqArg ∧ b.v7Header.zk = false ∧ b.v7Header.saltBytes = 0) ∨
     (b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧ b.v7Header.fixedOuterShape = true ∧
      b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
    CompileClaimV1.ofClaimBytes claimBytes = some b.compileClaim ∧
    b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
    b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
    b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
    (expectedShrinkerVkDigest64.size = 64 ∧
      b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      v7HeaderLen < b.cert.payload.innerPayload.size ∧
      verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
        b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok ()) ∧
    policy.Satisfied b.cert ∧
    (b.cert.payload.ctVerified = true →
      arts ≠ [] ∧
      ctFunIdCoverageOk arts expectedFunIds? = true ∧
      (arts.map (·.funId)).Nodup ∧
      ∃ elfView, X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView ∧
        ∀ art ∈ arts,
          (∃ ph ∈ elfView.programs,
            ph.kind = 1 ∧ (ph.flags &&& 1) ≠ 0 ∧ (ph.flags &&& 4) ≠ 0 ∧ (ph.flags &&& 2) = 0 ∧
            image.extract (ph.offset + (art.textBase.toNat - ph.address))
              (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text) ∧
          X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true) := by
  unfold verifyV10ExeArgumentBundle at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  cases hvu : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? with
  | error e => simp [hvu] at hok
  | ok cert =>
    simp only [hvu] at hok
    by_cases hrek : (cert.kind == .recheckCert) = true
    · simp [hrek] at hok
    · simp only [hrek, Bool.false_eq_true, ↓reduceIte] at hok
      cases hv7 : (V7Header.decode cert.payload.innerPayload).mapError headerErrorMsg with
      | error e => simp [hv7] at hok
      | ok v7Hdr =>
        simp only [hv7] at hok
        by_cases htp : (cert.kind == .transparentPqArg && v7Hdr.zk) = true
        · simp [htp] at hok
        · simp only [htp, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hzp : (cert.kind == .zkPqArg && !v7Hdr.zk) = true
          · simp [hzp] at hok
          · simp only [hzp, Bool.false_eq_true, ↓reduceIte] at hok
            cases hcc : CompileClaimV1.ofClaimBytes claimBytes with
            | none => simp [hcc] at hok
            | some cc =>
              simp only [hcc] at hok
              by_cases hcm : (cc.commitV1 != cert.payload.publicPropertyClaim) = true
              · simp [hcm] at hok
              · simp only [hcm, Bool.false_eq_true, ↓reduceIte] at hok
                by_cases helf : (cc.elfHash != cert.payload.coreB2m16Root) = true
                · simp [helf] at hok
                · simp only [helf, Bool.false_eq_true, ↓reduceIte] at hok
                  by_cases hcl : (v7Hdr.claimDigest64.toBytes != cert.payload.publicPropertyClaim.hash) = true
                  · simp [hcl] at hok
                  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hok
                    cases hst : verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
                        v7Hdr cc cert.payload.innerPayload with
                    | error e => simp [hst] at hok
                    | ok u =>
                      simp only [hst] at hok
                      by_cases hpol : (!policy.allows cert) = true
                      · simp [hpol] at hok
                      · simp only [hpol, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                        subst hok
                        have ⟨hdec, hcore, hctImp⟩ := verifyUnifiedCertAgainstElfV1_ok_implies_bound hvu
                        have ⟨h64, hcle, hple, hroot, hsled⟩ := checkCoreAndSledV1_ok_implies_core_and_sled hcore
                        have hv7Ok : V7Header.decode cert.payload.innerPayload = .ok v7Hdr := by
                          cases hd : V7Header.decode cert.payload.innerPayload with
                          | error e => simp [Except.mapError, hd] at hv7
                          | ok x => simp [Except.mapError, hd] at hv7; cases hv7; rfl
                        have ⟨_, _, hcdhz, hzkSalt, _, _⟩ := v7Header_decode_ok_spec hv7Ok
                        have hstSpec := verifyV7StarkPayload_ok_spec hst
                        have hrek' : cert.kind ≠ .recheckCert := by
                          intro hk; apply hrek; rw [hk]; rfl
                        simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true',
                          Bool.and_eq_true, Bool.eq_false_iff] at htp hzp hcm helf hcl hpol
                        have hpolSat : policy.Satisfied cert := (exeArgPolicy_allows_eq_true_iff policy cert).mp hpol
                        have hbij :
                            (cert.kind = .transparentPqArg ∧ v7Hdr.zk = false ∧ v7Hdr.saltBytes = 0) ∨
                            (cert.kind = .zkPqArg ∧ v7Hdr.zk = true ∧ v7Hdr.fixedOuterShape = true ∧
                              v7Hdr.saltBytes = zkLeafSaltBytes.toUInt8) := by
                          cases hk : cert.kind with
                          | recheckCert => exact absurd hk hrek'
                          | transparentPqArg =>
                            have hz : v7Hdr.zk = false := by
                              cases hz' : v7Hdr.zk
                              · rfl
                              · exfalso; exact htp ⟨by rw [hk]; rfl, hz'⟩
                            rcases hzkSalt with ⟨_, hs⟩ | ⟨hz', _, _⟩
                            · exact Or.inl ⟨rfl, hz, hs⟩
                            · rw [hz] at hz'; cases hz'
                          | zkPqArg =>
                            have hz : v7Hdr.zk = true := by
                              cases hz' : v7Hdr.zk
                              · exfalso; exact hzp ⟨by rw [hk]; rfl, by simp [hz']⟩
                              · rfl
                            rcases hzkSalt with ⟨hz', _⟩ | ⟨_, hfx, hs⟩
                            · rw [hz] at hz'; cases hz'
                            · exact Or.inr ⟨rfl, hz, hfx, hs⟩
                        have hcl' : v7Hdr.claimDigest64.toBytes =
                            cert.payload.publicPropertyClaim.hash := by
                          cases hbeq : (v7Hdr.claimDigest64.toBytes ==
                              cert.payload.publicPropertyClaim.hash) with
                          | false => simp [bne, hbeq] at hcl
                          | true =>
                            have hd : (v7Hdr.claimDigest64.toBytes.data ==
                                cert.payload.publicPropertyClaim.hash.data) = true := hbeq
                            exact ByteArray.ext (eq_of_beq hd)
                        refine ⟨hdec, h64, hcle, hple, hroot, hsled, hrek', hv7Ok, hcdhz, hbij,
                          rfl, hcm, helf, hcl', ⟨hstSpec.1, hstSpec.2.1, hstSpec.2.2.2.1, hst⟩,
                          hpolSat, ?_⟩
                        intro hct
                        obtain ⟨hne, hcov, hnd, elfView, helfV, hall⟩ := hctImp hct
                        refine ⟨hne, hcov, hnd, elfView, helfV, ?_⟩
                        intro art hart
                        obtain ⟨hbd, hci⟩ := hall art hart
                        obtain ⟨ph, hmem, hk, hx, hr, hw, _, _, _, _, _, _, _, _, hbytes⟩ :=
                          artBoundToElfRx_eq_true_spec hbd
                        exact ⟨⟨ph, hmem, hk, hx, hr, hw, hbytes⟩, hci⟩

/-- Fail-closed (`P0-2.1`): a 141-byte header-only `innerPayload` (no STARK proof body) is
NEVER accepted by `verifyV10ExeArgumentBundle`. -/
theorem verifyV10ExeArgumentBundle_rejects_header_only
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hhdrOnly : b.cert.payload.innerPayload.size ≤ v7HeaderLen) :
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? ≠ .ok b := by
  intro hok
  have hgt := (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  omega

/-- Fail-closed (`P0-2.1`): a mismatched `shrinkerVkDigest64` is NEVER accepted. -/
theorem verifyV10ExeArgumentBundle_rejects_vk_mismatch
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hmis : b.v7Header.shrinkerVkDigest64.toBytes ≠ expectedShrinkerVkDigest64) :
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? ≠ .ok b := by
  intro hok
  exact hmis (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1

/-- Fail-closed: `kind = .recheckCert` (`0x01`) is never accepted as a PQ argument bundle. -/
theorem verifyV10ExeArgumentBundle_rejects_recheck_kind
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hok : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.cert.kind ≠ .recheckCert :=
  (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.1

/-- Fail-closed: `requireZk = true` forces `kind = .zkPqArg`, `F9 02`, `fixedOuterShape = true`,
and `saltBytes = 64`. -/
theorem verifyV10ExeArgumentBundle_requireZk_forces_f902
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hreq : policy.requireZk = true)
    (hok : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧
    b.v7Header.fixedOuterShape = true ∧ b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8 := by
  have hs := verifyV10ExeArgumentBundle_ok_spec hok
  have hkind : b.cert.kind = .zkPqArg := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2 hreq
  rcases hs.2.2.2.2.2.2.2.2.2.1 with ⟨hk, _, _⟩ | ⟨hk, hz, hfx, hsb⟩
  · rw [hkind] at hk; cases hk
  · exact ⟨hk, hz, hfx, hsb⟩

/-- Construct a `v7-128-zk` (`0x03`) `UnifiedBinaryCertV1` carrying only the 64-byte `CommV1`
(`0xE1`) commitment digest to a private source witness `(secret, srcRoot)`. -/
def buildZkTrailerWithCommV1
    (coreRoot pubClaim : IxCC.Crypto.B2M16.AddressV1)
    (isaFeatureMask : UInt64) (ctVerified : Bool) (bounds : StackSeccompBounds)
    (secret srcRoot : IxCC.Crypto.B2M16.AddressV1) (innerPayload : ByteArray) :
    UnifiedBinaryCertV1 :=
  { kind := .zkPqArg
    payload := {
      coreB2m16Root := coreRoot
      publicPropertyClaim := pubClaim
      isaFeatureMask
      ctVerified
      bounds
      privateComm? := some (IxCC.Crypto.B2M16.AddressV1.commV1Commit secret srcRoot)
      innerPayload
    } }

/-- **Zero-Disclosure Non-Interference**: replacing `(secret₁, srcRoot₁)` with any distinct
`(secret₂, srcRoot₂)` having the same `CommV1` (`0xE1`) digest produces byte-identical `E9 09`
trailer bytes and identical `verifyV10ExeArgumentBundle` results. -/
theorem verifyV10ExeArgumentBundle_zero_disclosure
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (image : ByteArray) (coreSz : Nat) (claimBytes : ByteArray)
    (policy : ExeArgPolicy) (arts : List CtArtifact) (expectedFunIds? : Option (List Nat))
    (coreRoot pubClaim : IxCC.Crypto.B2M16.AddressV1)
    (isaFeatureMask : UInt64) (ctVerified : Bool) (bounds : StackSeccompBounds)
    (innerPayload : ByteArray)
    (secret₁ srcRoot₁ secret₂ srcRoot₂ : IxCC.Crypto.B2M16.AddressV1)
    (hcomm : IxCC.Crypto.B2M16.AddressV1.commV1Commit secret₁ srcRoot₁ =
             IxCC.Crypto.B2M16.AddressV1.commV1Commit secret₂ srcRoot₂) :
    let t₁ := buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₁ srcRoot₁ innerPayload
    let t₂ := buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₂ srcRoot₂ innerPayload
    (IxCC.Crypto.B2M16.AddressV1.commV1Commit secret₁ srcRoot₁).hash.size = 64 ∧
    encodeUnifiedV1 t₁ = encodeUnifiedV1 t₂ ∧
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes image coreSz (encodeUnifiedV1 t₁) claimBytes policy arts expectedFunIds? =
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes image coreSz (encodeUnifiedV1 t₂) claimBytes policy arts expectedFunIds? := by
  dsimp only
  have ht : buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₁ srcRoot₁ innerPayload =
            buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₂ srcRoot₂ innerPayload := by
    simp only [buildZkTrailerWithCommV1, hcomm]
  exact ⟨IxCC.Crypto.B2M16.AddressV1.commV1Commit_size secret₁ srcRoot₁,
    congrArg encodeUnifiedV1 ht,
    congrArg (fun t => verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz (encodeUnifiedV1 t) claimBytes policy arts expectedFunIds?) ht⟩

/-- Fail-closed: a trailer carrying a legacy `IXSTARK7` inner payload is never accepted. -/
theorem verifyV10ExeArgumentBundle_rejects_legacy_ixstark7
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hleg : isLegacyIxStark7 b.cert.payload.innerPayload = true) :
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? ≠ .ok b := by
  intro hok
  have hv7 := (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.2.1
  have hfalse := (v7Header_decode_ok_spec hv7).1
  rw [hleg] at hfalse
  cases hfalse

/-- Fail-closed: a trailer whose `CompileClaimV1.commitV1` disagrees with `publicPropertyClaim`
is never accepted. -/
theorem verifyV10ExeArgumentBundle_rejects_bad_claim_commit
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hbad : b.compileClaim.commitV1 ≠ b.cert.payload.publicPropertyClaim) :
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? ≠ .ok b := by
  intro hok
  exact hbad (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.2.2.2.2.2.1

/-! ### Executable `#guard` Negative Controls (`P0-2.1`) -/

private def ncSampleImage : ByteArray := ByteArray.mk (Array.replicate 4096 0)

private def ncSampleCoreRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (ncSampleImage.extract 0 4096))

private def ncSampleClaim : CompileClaimV1 :=
  { env := ncSampleCoreRoot, roleTable := none, target := ncSampleCoreRoot,
    policy := .plainRc, abiArity := 0, elfHash := ncSampleCoreRoot }

private def ncSampleVkBytes : ByteArray := ByteArray.mk #[0x07, 0x00, 0x05, 0x00, 0x01, 0x00]

private def ncSampleVkDigest : ByteArray :=
  (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey.hashBytes ncSampleVkBytes).toBytes

private def ncSampleHeaderOnlyInner : ByteArray :=
  let vkD := (Ix.Crypto.Blake2b512.Digest64.ofBytesAt? ncSampleVkDigest 0).getD
    Ix.Crypto.Blake2b512.Digest64.zero
  let clD := (Ix.Crypto.Blake2b512.Digest64.ofBytesAt? ncSampleClaim.commitV1.hash 0).getD
    Ix.Crypto.Blake2b512.Digest64.zero
  let hdr : V7Header := {
    zk := false, extDegree := .fp5, params := innerLb3Params,
    fixedOuterShape := true, saltBytes := 0,
    shrinkerVkDigest64 := vkD, claimDigest64 := clD
  }
  match hdr.encode with
  | .ok bs => bs
  | .error _ => ByteArray.empty

private def ncBuildCertBytes (inner : ByteArray) : ByteArray :=
  encodeUnifiedV1 {
    kind := .transparentPqArg
    payload := {
      coreB2m16Root := ncSampleCoreRoot
      publicPropertyClaim := ncSampleClaim.commitV1
      isaFeatureMask := 0
      ctVerified := false
      bounds := { maxStackBytes := 0, seccompEnabled := false, allowedSyscallMask := 0 }
      privateComm? := none
      innerPayload := inner
    }
  }

-- Negative control 1 (`P0-2.1`): 141-byte header-only payload MUST be REJECTED even when
-- `expectedShrinkerVkDigest64`, `claimDigest64`, `CompileClaimV1`, and `elfHash` all match!
#guard ncSampleHeaderOnlyInner.size == 141
#guard (V7Header.decode ncSampleHeaderOnlyInner).isOk == true
#guard !(verifyV10ExeArgumentBundle ncSampleVkDigest ncSampleVkBytes
  ncSampleImage 4096 (ncBuildCertBytes ncSampleHeaderOnlyInner)
  ncSampleClaim.toClaimBytes {}).isOk

-- Negative control 2 (`P0-2.1`): tampered / garbage STARK proof body after the 141-byte header
-- MUST be REJECTED!
#guard !(verifyV10ExeArgumentBundle ncSampleVkDigest ncSampleVkBytes
  ncSampleImage 4096
  (ncBuildCertBytes (ncSampleHeaderOnlyInner ++ ByteArray.mk (Array.replicate 64 0xAB)))
  ncSampleClaim.toClaimBytes {}).isOk

-- Negative control 3 (`P0-2.1`): wrong/unpinned `expectedShrinkerVkDigest64` (all zeros)
-- MUST be REJECTED!
#guard !(verifyV10ExeArgumentBundle (ByteArray.mk (Array.replicate 64 0)) ncSampleVkBytes
  ncSampleImage 4096
  (ncBuildCertBytes (ncSampleHeaderOnlyInner ++ ByteArray.mk #[0x00]))
  ncSampleClaim.toClaimBytes {}).isOk

/-! ## Non-Vacuous Mode-`0x03` Core Verifier for Stripped `E9 09` Cores (`#581`) -/

/-- Canonical Mode-`0x03` trailed image reconstructed from a stripped `E9 09` ELF64 core
`coreExe` (normalized via `zeroShdr`) and a Mode-`0x03` `CellsGroundedPayload` witness
`payloadBytes`. -/
def cellsGroundedTrailed (coreExe payloadBytes : ByteArray) : ByteArray :=
  X86.Exe.Cert.attachTrailerRaw (X86.Exe.Cert.zeroShdr coreExe) payloadBytes

/-- Non-vacuous Mode-`0x03` grounded core verifier for a stripped `E9 09` ELF64 core `coreExe`
paired with its Mode-`0x03` witness payload `payloadBytes`:
1. Normalizes the 12 non-`PT_LOAD` ELF64 section-header pointer bytes via `X86.Exe.Cert.zeroShdr`
   (matching the exact `zeroShdr (image.extract 0 coreSz)` committed by
   `verifyUnifiedCertAgainstElfV1` under `B2M16`);
2. Re-attaches `payloadBytes` via `X86.Exe.Cert.attachTrailer` to reconstruct the hardened
   Mode-`0x03` image `trailed`;
3. Runs full `IxCC.Exe.Cert.verifyCellsExeBytesGrounded trailed extEnv? extEq? limits ll` and
   checks exact core-size agreement (`zeroed.size == coreSz`), guaranteeing
   `X86.Exe.Cert.zeroShdr coreExe = ce.checked.bytes` byte-for-byte.

Closes the adversarial vacuity finding (`#581`) where calling `verifyCellsExeBytesGrounded coreExe`
directly on a stripped `E9 09` core unconditionally failed `extractTrailerStrict`. -/
def verifyCellsCoreGrounded (coreExe payloadBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := IxCC.Src.KernelFront.defaultLimits)
    (ll : Rt.Rc.Array.ListLayout := {}) :
    Except Recheck.Err IxCC.Exe.Cert.VerifiedCellsExeGrounded := do
  let zeroed := X86.Exe.Cert.zeroShdr coreExe
  let trailed ← (X86.Exe.Cert.attachTrailer zeroed payloadBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.attach", message := e.render }
  let vg ← IxCC.Exe.Cert.verifyCellsExeBytesGrounded trailed extEnv? extEq? limits ll
  let (coreSz, _) ← (X86.Exe.Cert.extractTrailer trailed).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  if zeroed.size != coreSz then
    throw { stage := .exe, code := "exe.cert.core",
            message := "core size mismatch after Mode 0x03 trailer verification" }
  pure vg

private theorem cellsCertified_plan_eq {inp : X86.Exe.Input}
    (ce₁ ce₂ : X86.Exe.Cells.Certified inp) : ce₁.checked.plan = ce₂.checked.plan := by
  obtain ⟨p₁, hp₁, hq₁, _⟩ := ce₁.checked.valid
  obtain ⟨p₂, hp₂, hq₂, _⟩ := ce₂.checked.valid
  have hp : p₁ = p₂ := Except.ok.inj (hp₁.symm.trans hp₂)
  subst hp
  exact Except.ok.inj (hq₁.symm.trans hq₂)

/-- Structural unpacking of an accepted `verifyCellsCoreGrounded` run. -/
theorem verifyCellsCoreGrounded_parts
    {coreExe payloadBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded}
    (h : verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg) :
    let zeroed := X86.Exe.Cert.zeroShdr coreExe
    let trailed := cellsGroundedTrailed coreExe payloadBytes
    X86.Exe.Cert.attachTrailer zeroed payloadBytes = .ok trailed ∧
    IxCC.Exe.Cert.verifyCellsExeBytesGrounded trailed extEnv? extEq? limits ll = .ok vg ∧
    ∃ pay', X86.Exe.Cert.extractTrailer trailed = .ok (zeroed.size, pay') := by
  unfold verifyCellsCoreGrounded at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hatt : (X86.Exe.Cert.attachTrailer (X86.Exe.Cert.zeroShdr coreExe) payloadBytes).mapError
      (fun e => ({ stage := .exe, code := "exe.cert.attach", message := e.render } : Recheck.Err)) with
  | error e => simp [hatt] at h
  | ok trailed =>
    simp only [hatt] at h
    have hatt' : X86.Exe.Cert.attachTrailer (X86.Exe.Cert.zeroShdr coreExe) payloadBytes = .ok trailed := by
      cases h0 : X86.Exe.Cert.attachTrailer (X86.Exe.Cert.zeroShdr coreExe) payloadBytes with
      | error _ => simp [Except.mapError, h0] at hatt
      | ok t => simp [Except.mapError, h0] at hatt; subst hatt; rfl
    have htrEq : trailed = cellsGroundedTrailed coreExe payloadBytes :=
      (X86.Exe.Cert.attachTrailer_parts hatt').2.2.2.2.2
    subst htrEq
    cases hvg : IxCC.Exe.Cert.verifyCellsExeBytesGrounded
        (cellsGroundedTrailed coreExe payloadBytes) extEnv? extEq? limits ll with
    | error e => simp [hvg] at h
    | ok vg' =>
      simp only [hvg] at h
      cases hext : (X86.Exe.Cert.extractTrailer (cellsGroundedTrailed coreExe payloadBytes)).mapError
          (fun e => ({ stage := .exe, code := "exe.cert.trailer", message := e.render } : Recheck.Err)) with
      | error e => simp [hext] at h
      | ok p =>
        rcases p with ⟨coreSz, pay'⟩
        simp only [hext] at h
        have hext' : X86.Exe.Cert.extractTrailer (cellsGroundedTrailed coreExe payloadBytes) = .ok (coreSz, pay') := by
          cases h0 : X86.Exe.Cert.extractTrailer (cellsGroundedTrailed coreExe payloadBytes) with
          | error _ => simp [Except.mapError, h0] at hext
          | ok q => simp [Except.mapError, h0] at hext; subst hext; rfl
        by_cases hneq : ((X86.Exe.Cert.zeroShdr coreExe).size != coreSz) = true
        · simp [hneq] at h
        · simp only [hneq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hszEq : (X86.Exe.Cert.zeroShdr coreExe).size = coreSz := by
            cases hb : ((X86.Exe.Cert.zeroShdr coreExe).size == coreSz) with
            | false => exfalso; exact hneq (by simp [bne, hb])
            | true => exact beq_iff_eq.mp hb
          exact ⟨hatt', hvg, pay', hszEq ▸ hext'⟩

/-- **Unconditional Mode-`0x03` core soundness for `verifyCellsCoreGrounded`:**
lifts any accepted `verifyCellsCoreGrounded coreExe payloadBytes` run directly to exact core
byte identity `X86.Exe.Cert.zeroShdr coreExe = ce.checked.bytes`, `LayoutIs claim (zeroShdr coreExe)`,
and full `IxCC.Correct` soundness (`Admits`, `CellsGroundedParityFacts`, `LayoutIs`,
`CellsTrailedFacts`, `CellsCoreSafety`, `CellsFileTier1`, `Tier2`) on the canonical trailed
witness image `cellsGroundedTrailed coreExe payloadBytes`. -/
theorem verifyCellsCoreGrounded_sound_unconditional.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {coreExe payloadBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded}
    (h : verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg) :
    let zeroed := X86.Exe.Cert.zeroShdr coreExe
    let trailed := cellsGroundedTrailed coreExe payloadBytes
    X86.Exe.Cert.attachTrailer zeroed payloadBytes = .ok trailed ∧
    IxCC.Exe.Cert.verifyCellsExeBytesGrounded trailed extEnv? extEq? limits ll = .ok vg ∧
    IxCC.Correct.coreOf trailed = some zeroed ∧
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray)
      (acc : Src.KernelFront.Accepted) (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      X86.Exe.Cells.writeChecked vg.input = .ok ce ∧
      zeroed = ce.checked.bytes ∧
      let claim := IxCC.Correct.cellsGroundedClaim vg roleTable limits
      IxCC.Correct.Admits.{u} claim envBytes acc ∧
      IxCC.Correct.CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      IxCC.Correct.LayoutIs claim zeroed ∧
      IxCC.Correct.LayoutIs claim trailed ∧
      IxCC.Correct.CellsTrailedFacts claim vg.input trailed ∧
      IxCC.Correct.CellsCoreSafety claim trailed ∧
      IxCC.Correct.CellsFileTier1.{u} claim acc
        (IxCC.X86.Exe.fileBase + ce.checked.plan.placement.dataOffset) trailed ∧
      IxCC.Correct.Tier2 claim trailed := by
  obtain ⟨hatt, hvg, pay', hext⟩ := verifyCellsCoreGrounded_parts h
  obtain ⟨roleTable, envBytes, acc, ce₀, hrole, hrest⟩ :=
    IxCC.Correct.cellsGrounded_shipped_sound_unconditional V hvg
  obtain ⟨hadm, hpar, hlayT, htr, hsafe, ht1, ht2⟩ := hrest
  have htrCopy := htr
  obtain ⟨_, coreSz', certBytes', ce, hext', hwrite, hchk', hcoreOk, hcoreOf, _, _, _, _⟩ := htrCopy
  have hplanEq : ce₀.checked.plan = ce.checked.plan := cellsCertified_plan_eq ce₀ ce
  rw [hplanEq] at ht1
  have hextCe := X86.Exe.Cert.extractTrailer_of_coreElfHeaderOk hcoreOk hchk'
  have hszEq : (X86.Exe.Cert.zeroShdr coreExe).size = ce.checked.bytes.size :=
    (Prod.mk.inj (Except.ok.inj (hext.symm.trans hextCe))).1
  have hz0 := X86.Exe.Cert.checkTrailer_core_eq (X86.Exe.Cert.checkTrailer_attachTrailer hatt)
  have hz1 := X86.Exe.Cert.checkTrailer_core_eq hchk'
  have hzeroEq : X86.Exe.Cert.zeroShdr coreExe = ce.checked.bytes := by
    rw [← hz0, hszEq, hz1]
  have hcoreOfZero : IxCC.Correct.coreOf (cellsGroundedTrailed coreExe payloadBytes) =
      some (X86.Exe.Cert.zeroShdr coreExe) := by
    rw [hcoreOf, hzeroEq]
  obtain ⟨w⟩ := IxCC.Exe.Cert.verifyCellsExeBytesGrounded_parts hvg
  obtain ⟨_, _, _, _, _, hlayIn, _, _⟩ := IxCC.Recheck.RcReplay.cellsArtifact_exeInput_parts w.exeInput
  have hlay : vg.input.layout = (IxCC.Correct.cellsGroundedClaim vg roleTable limits).layout := by
    rw [hlayIn]; rfl
  have hlayCore : IxCC.Correct.LayoutIs (IxCC.Correct.cellsGroundedClaim vg roleTable limits)
      (X86.Exe.Cert.zeroShdr coreExe) := by
    rw [hzeroEq]
    exact IxCC.Correct.layoutIs_cells_checked hlay ce
  exact ⟨hatt, hvg, hcoreOfZero, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq,
    hadm, hpar, hlayCore, hlayT, htr, hsafe, ht1, ht2⟩

/-- **Adversarial vacuity proof (`#581` negative control):** for ANY core `core` wrapped via
`X86.Exe.Cert.attachTrailer core trailerPayload = .ok image`, calling `extractTrailer` (and
hence `verifyCellsExeBytesGrounded`) directly on the stripped core `image.extract 0 core.size`
is **provably impossible** (returns `.error` unconditionally because `e_shoff = shoff ≥ core.size`
contradicts `e_shoff + 192 = core.size`). -/
theorem verifyCellsExeBytesGrounded_stripped_core_impossible
    {core trailerPayload image : ByteArray}
    (hatt : X86.Exe.Cert.attachTrailer core trailerPayload = .ok image)
    (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout)
    (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded) :
    IxCC.Exe.Cert.verifyCellsExeBytesGrounded (image.extract 0 core.size)
      extEnv? extEq? limits ll ≠ .ok vg := by
  intro hvg
  obtain ⟨w⟩ := IxCC.Exe.Cert.verifyCellsExeBytesGrounded_parts hvg
  let pageEnd := X86.Exe.alignUp core.size X86.Exe.Cert.certPageSize
  let shoff := X86.Exe.alignUp (pageEnd + trailerPayload.size + X86.Exe.Cert.shstrtabBytes.size) 8
  let coreExe := image.extract 0 core.size
  have hext : X86.Exe.Cert.extractTrailer coreExe = .ok (w.coreSz, w.payloadBytes) := w.extract
  have hchk := X86.Exe.Cert.checkTrailer_attachTrailer hatt
  obtain ⟨h64, hcoreLt, hpayLt, hpe, hsh, hflush⟩ := X86.Exe.Cert.checkTrailer_sizes hchk
  have hcoreLeImg : core.size ≤ image.size := by
    have : X86.Exe.Cert.shdrTableSize = 192 := rfl; omega
  have hcoreExeSz : coreExe.size = core.size := by
    simp only [coreExe, ByteArray.size_extract]; omega
  have hshLt64 : shoff < 256 ^ 8 := by
    have h1 : X86.Exe.Cert.shstrtabBytes.size = 20 := rfl
    have h2 : pageEnd ≤ core.size + X86.Exe.Cert.certPageSize := by
      simp only [pageEnd, X86.Exe.alignUp, X86.Exe.Cert.certPageSize]; omega
    have h3 : shoff ≤ pageEnd + trailerPayload.size + X86.Exe.Cert.shstrtabBytes.size + 8 := by
      simp only [shoff, X86.Exe.alignUp]; omega
    have h4 : X86.Exe.Cert.certPageSize = 4096 := rfl
    omega
  have hnat40 : X86.ELFRead.natural coreExe 40 8 = some shoff := by
    apply X86.Exe.Cert.natural_of_le hshLt64
    intro j hj
    have hlt : 40 + j < coreExe.size := by omega
    have hposImg : 40 + j < image.size := by omega
    have hdata : coreExe[40 + j]? = image.data[40 + j]? := by
      rw [getElem?_pos coreExe (40 + j) hlt, ByteArray.getElem_eq_getElem_data]
      have hextEl : coreExe.data[40 + j]'hlt =
          image.data[0 + (40 + j)]'(show 0 + (40 + j) < image.data.size by
            change 0 + (40 + j) < image.size; omega) :=
        ByteArray.getElem_extract (by omega)
      rw [hextEl]
      simp [Array.getElem?_eq_getElem (show 40 + j < image.data.size from hposImg)]
    rw [hdata, X86.Exe.Cert.checkTrailer_getElem?_core hchk (by omega),
      X86.Exe.Cert.patchShdr_data_getElem? h64 _ (40 + j) (by omega)]
    have h1 : ¬ 40 + j < 40 := by omega
    have h2 : 40 + j < 48 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    simp only [X86.Exe.le64, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    rfl
  unfold X86.Exe.Cert.extractTrailer at hext
  cases hp : X86.Exe.Read.parse coreExe with
  | none =>
    rw [hp] at hext
    cases hext
  | some view =>
    have hso : view.header.sectionOffset = shoff := by
      unfold X86.Exe.Read.parse at hp
      obtain ⟨hdr, hhdr, hp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
      simp only [Option.pure_def, Option.some.injEq] at hp
      subst hp
      unfold X86.ELFRead.header at hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨v6, hv6, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      obtain ⟨_, _, hhdr⟩ := Option.bind_eq_some_iff.mp hhdr
      simp only [Option.pure_def, Option.some.injEq] at hhdr
      subst hhdr
      exact Option.some.inj (hv6.symm.trans hnat40)
    rw [hp] at hext
    dsimp only at hext
    by_cases hc1 : (view.header.sectionEntrySize == X86.Exe.Cert.shdrEntrySize) = true
    · rw [ite_eq_left hc1] at hext
      by_cases hc2 : (view.header.sectionCount == X86.Exe.Cert.shdrCount) = true
      · rw [ite_eq_left hc2] at hext
        by_cases hc3 : (view.header.sectionNames == 2) = true
        · rw [ite_eq_left hc3] at hext
          by_cases hc4 : (view.header.sectionOffset + X86.Exe.Cert.shdrTableSize == coreExe.size) = true
          · have hflEq : view.header.sectionOffset + X86.Exe.Cert.shdrTableSize = coreExe.size :=
              beq_iff_eq.mp hc4
            have hshSz : X86.Exe.Cert.shdrTableSize = 192 := rfl
            dsimp only [shoff, pageEnd] at hso
            omega
          · rw [ite_eq_right hc4] at hext; cases hext
        · rw [ite_eq_right hc3] at hext; cases hext
      · rw [ite_eq_right hc2] at hext; cases hext
    · rw [ite_eq_right hc1] at hext; cases hext

/-- Concrete well-formed `E9 09` (`kind = .transparentPqArg`) `UnifiedBinaryCertV1` wrapping
any ELF64 core `core` under `B2M16(core)` (`ctVerified = false`). -/
def mkConcreteE909CertForCore (core : ByteArray) : UnifiedBinaryCertV1 :=
  let root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure core
  { kind := .transparentPqArg
    payload := {
      coreB2m16Root := root
      publicPropertyClaim := root
      isaFeatureMask := 0
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := 0, seccompEnabled := true, allowedSyscallMask := 0 }
      privateComm? := none
      innerPayload := ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]
    } }

private theorem mkConcreteE909CertForCore_wf (core : ByteArray) :
    (mkConcreteE909CertForCore core).wf :=
  ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size core,
   IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size core,
   (fun _ h => by cases h),
   (by show (ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]).size < u64Limit; decide),
   (by show checkInnerPrefixV1 .transparentPqArg (ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]) = true; decide)⟩

private theorem v10_putNatLE_size : ∀ (k : Nat) (buf : ByteArray) (n : Nat),
    (putNatLE k buf n).size = buf.size + k
  | 0, buf, _ => by simp [putNatLE]
  | k + 1, buf, n => by
    rw [putNatLE, v10_putNatLE_size k, ByteArray.size_push]; omega

private theorem v10_appendBytes_size (a b : ByteArray) :
    (appendBytes a b).size = a.size + b.size := by
  unfold appendBytes
  exact Array.size_append

private theorem mkConcreteE909CertForCore_sizes (core : ByteArray) :
    (encodeUnifiedBodyV1 (mkConcreteE909CertForCore core).payload).size < u64Limit ∧
    (encodeUnifiedV1 (mkConcreteE909CertForCore core)).size < 2 ^ 32 := by
  let root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure core
  let inner := ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]
  let body := encodeUnifiedBodyV1 (mkConcreteE909CertForCore core).payload
  have hBodyEq : body =
      let buf := appendBytes ByteArray.empty root.hash
      let buf := appendBytes buf root.hash
      let buf := putU64LE buf 0
      let buf := putBool buf false
      let buf := putFpContract buf .noHwFp
      let buf := putU64LE buf 0
      let buf := putBool buf true
      let buf := putU64LE buf 0
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  have hroot : root.hash.size = 64 := IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size core
  have hEmp : ByteArray.empty.size = 0 := rfl
  have hInn : inner.size = 4 := rfl
  have hbodySz : body.size = 168 := by
    rw [hBodyEq]
    dsimp only
    simp only [putU64LE, putBool, putFpContract, v10_putNatLE_size, v10_appendBytes_size,
      ByteArray.size_push]
    omega
  have hdig : (IxCC.Crypto.B2M16.AddressV1.b2m16Pure body).hash.size = 64 :=
    IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size body
  have hMag : magicTag4.size = 2 := rfl
  have hVer : ixVersion.size = 2 := rfl
  have hencSz : (encodeUnifiedV1 (mkConcreteE909CertForCore core)).size = 245 := by
    change (appendBytes (appendBytes (putNatLE 8 ((appendBytes magicTag4 ixVersion).push
      (mkConcreteE909CertForCore core).kind.toUInt8) body.size)
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure body).hash) body).size = 245
    simp only [v10_appendBytes_size, v10_putNatLE_size, ByteArray.size_push]
    omega
  exact ⟨by change body.size < u64Limit; rw [hbodySz]; decide, by rw [hencSz]; decide⟩

/-- **Positive repackaging & non-vacuity bridge (`#581`):**
for ANY Mode-`0x03` verified executable `shipped` (`verifyCellsExeBytesGrounded shipped ... = .ok vg`),
stripping its Mode-`0x03` trailer and re-packaging its canonical core `core` into a real `E9 09`
binary `e909Image` yields a stripped core `e909Core := e909Image.extract 0 core.size` that:
1. Passes `verifyUnifiedCertAgainstElfV1 e909Image core.size certBytes = .ok cert` (valid `E9 09`
   `B2M16(zeroShdr(core))` + `0xCC` RX sled);
2. Provably FAILS the old vacuous `verifyCellsExeBytesGrounded e909Core ...` premise; AND
3. **PASSES `verifyCellsCoreGrounded e909Core payloadBytes ... = .ok vg`**, demonstrating
   conjunct `(3)` of `v10_exe_argument_capstone` is genuinely inhabited on real `E9 09` binaries! -/
theorem verifyCellsCoreGrounded_of_e909_repackage
    {shipped : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded}
    (hvg : IxCC.Exe.Cert.verifyCellsExeBytesGrounded shipped extEnv? extEq? limits ll = .ok vg) :
    ∃ (core payloadBytes e909Image certBytes : ByteArray) (cert : UnifiedBinaryCertV1),
      let e909Core := e909Image.extract 0 core.size
      X86.Exe.Cert.attachTrailer core certBytes = .ok e909Image ∧
      verifyUnifiedCertAgainstElfV1 e909Image core.size certBytes = .ok cert ∧
      (∀ vg', IxCC.Exe.Cert.verifyCellsExeBytesGrounded e909Core extEnv? extEq? limits ll ≠ .ok vg') ∧
      verifyCellsCoreGrounded e909Core payloadBytes extEnv? extEq? limits ll = .ok vg := by
  obtain ⟨w⟩ := IxCC.Exe.Cert.verifyCellsExeBytesGrounded_parts hvg
  have hcoreOk : X86.Exe.Cert.CoreElfHeaderOk w.ce.checked.bytes :=
    IxCC.Correct.coreElfHeaderOk_of_checked w.ce.checked
  have hextCe := X86.Exe.Cert.extractTrailer_of_coreElfHeaderOk hcoreOk w.trailerOk
  have hattOrig := X86.Exe.Cert.checkTrailer_eq_attachTrailer w.trailerOk
  obtain ⟨h64, _, hshent, hcoreLt, _, _⟩ := X86.Exe.Cert.attachTrailer_parts hattOrig
  let core := w.ce.checked.bytes
  let cert := mkConcreteE909CertForCore core
  let certBytes := encodeUnifiedV1 cert
  have ⟨hbodyLt, hpayLt⟩ := mkConcreteE909CertForCore_sizes core
  have hattE909 : X86.Exe.Cert.attachTrailer core certBytes =
      .ok (X86.Exe.Cert.attachTrailerRaw core certBytes) := by
    have hOrig := hattOrig
    unfold X86.Exe.Cert.attachTrailer at hOrig
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOrig
    rw [ite_eq_left h64] at hOrig
    split at hOrig
    · rename_i hzB
      unfold X86.Exe.Cert.attachTrailer
      dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      have hsB : (X86.ELFRead.natural w.ce.checked.bytes 58 2 == some X86.Exe.Cert.shdrEntrySize) = true := by
        rw [hshent]; rfl
      have hpayLt' : certBytes.size < 2 ^ 32 := hpayLt
      dsimp only [core]
      rw [ite_eq_left h64, ite_eq_left hzB, ite_eq_left hsB, ite_eq_left hcoreLt, ite_eq_left hpayLt']
    · cases hOrig
  let e909Image := X86.Exe.Cert.attachTrailerRaw core certBytes
  let e909Core := e909Image.extract 0 core.size
  have hchkE909 := X86.Exe.Cert.checkTrailer_attachTrailer hattE909
  have hzE909 : X86.Exe.Cert.zeroShdr e909Core = core := X86.Exe.Cert.checkTrailer_core_eq hchkE909
  have hdecE909 : decodeUnifiedV1 certBytes = .ok cert :=
    decodeUnifiedV1_encodeUnifiedV1 cert (mkConcreteE909CertForCore_wf core) hbodyLt
  have hcsOk : checkCoreAndSledV1 e909Image core.size cert.payload.coreB2m16Root = .ok () := by
    obtain ⟨_, _, _, hpe, hsh, hfl⟩ := X86.Exe.Cert.checkTrailer_sizes hchkE909
    have hshSz : X86.Exe.Cert.shdrTableSize = 192 := rfl
    have himgSz : e909Image.size = (X86.Exe.Cert.attachTrailerRaw core certBytes).size := rfl
    have hpeEq : (core.size + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
        X86.Exe.Cert.certPageSize = X86.Exe.alignUp core.size X86.Exe.Cert.certPageSize := rfl
    have hcoreLeImg : core.size ≤ e909Image.size := by omega
    have hpeLeImg : X86.Exe.alignUp core.size X86.Exe.Cert.certPageSize ≤ e909Image.size := by omega
    have hsled : X86.Exe.Cert.allByteInRange e909Image core.size
        (X86.Exe.alignUp core.size X86.Exe.Cert.certPageSize) X86.Exe.Cert.trapByte = true := by
      unfold X86.Exe.Cert.allByteInRange
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hpeLeImg, hpe⟩)]
      rw [List.all_eq_true]
      intro k hk
      have hlt : k < X86.Exe.alignUp core.size X86.Exe.Cert.certPageSize - core.size :=
        List.mem_range.mp hk
      have hdata := X86.Exe.Cert.checkTrailer_sled_int3 hchkE909 (core.size + k) (by omega) (by omega)
      have hpos : core.size + k < e909Image.size := by omega
      have hg : e909Image[core.size + k]? = some X86.Exe.Cert.trapByte := by
        rw [getElem?_pos e909Image (core.size + k) hpos, ByteArray.getElem_eq_getElem_data]
        rw [Array.getElem?_eq_getElem (show core.size + k < e909Image.data.size from hpos)] at hdata
        exact hdata
      simp [hg]
    unfold checkCoreAndSledV1
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    have hbad1 : (decide (core.size < 64) || decide (core.size > e909Image.size)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hbad2 : ¬ X86.Exe.alignUp core.size X86.Exe.Cert.certPageSize > e909Image.size := by omega
    have hdigEq : IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr e909Core) =
        cert.payload.coreB2m16Root := by
      rw [hzE909]; rfl
    have hdigBne : (IxCC.Crypto.B2M16.AddressV1.b2m16Pure
        (X86.Exe.Cert.zeroShdr (e909Image.extract 0 core.size)) !=
        cert.payload.coreB2m16Root) = false := by
      change (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr e909Core) !=
        cert.payload.coreB2m16Root) = false
      rw [hdigEq]; exact bne_self_eq_false _
    simp only [hbad1, Bool.false_eq_true, ↓reduceIte, hpeEq, hbad2, hdigBne, hsled, Bool.not_true]
  have hverE909 : verifyUnifiedCertAgainstElfV1 e909Image core.size certBytes = .ok cert := by
    unfold verifyUnifiedCertAgainstElfV1
    simp only [bind, Except.bind, pure, Except.pure, hdecE909, hcsOk]
    rfl
  have hcoreVer : verifyCellsCoreGrounded e909Core w.payloadBytes extEnv? extEq? limits ll = .ok vg := by
    unfold verifyCellsCoreGrounded
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hzE909]
    have hattMap : (X86.Exe.Cert.attachTrailer core w.payloadBytes).mapError
        (fun e => ({ stage := .exe, code := "exe.cert.attach", message := e.render } : Recheck.Err)) =
        .ok shipped := by
      rw [hattOrig]; rfl
    have hextMap : (X86.Exe.Cert.extractTrailer shipped).mapError
        (fun e => ({ stage := .exe, code := "exe.cert.trailer", message := e.render } : Recheck.Err)) =
        .ok (core.size, w.payloadBytes) := by
      rw [hextCe]; rfl
    rw [hattMap]; dsimp only
    rw [hvg]; dsimp only
    rw [hextMap]; dsimp only
    simp
  exact ⟨core, w.payloadBytes, e909Image, certBytes, cert, hattE909, hverE909,
    verifyCellsExeBytesGrounded_stripped_core_impossible hattE909 extEnv? extEq? limits ll,
    hcoreVer⟩

/-! ## Explicit `Qrom128HashOnly` + `V7KnowledgeSound128` (Baseline Interface, Not Axioms) -/

/-- Typed quantum random-oracle assumption for 128-bit PQ `BLAKE2b-512` hash-only security
(zero pairing/KZG/discrete-log assumptions). -/
structure Qrom128HashOnly where
  /-- Proposition capturing a collision, second-preimage, or binding break on 64-byte `BLAKE2b-512` / `B2M16`. -/
  hashBreak : Prop

/-- Typed `CertiFRI v7-128` / `v7-128-zk` knowledge-soundness extraction hypothesis over an
accepted `VerifiedV10Bundle` and its verified ELF core `coreExe = image.extract 0 coreSz`.
Named explicitly as a `Prop` parameter (NOT a Lean `axiom`). Retained for the Wave 5B.1
baseline ratchet on `v10_exe_argument_capstone`; **completely eliminated** in the closed
QROM capstone `v10_exe_argument_capstone_qrom` below. -/
def V7KnowledgeSound128 (qrom : Qrom128HashOnly)
    (b : VerifiedV10Bundle)
    (coreExe : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout) : Prop :=
  meetsCdhz25Floor b.v7Header.params = true →
  b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash →
  b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim →
  b.compileClaim.elfHash = b.cert.payload.coreB2m16Root →
  qrom.hashBreak ∨
  ∃ (payloadBytes : ByteArray) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
    verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg ∧
    (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
      ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
        srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
        IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm)

/-! ## Closed Zhandry Compressed-Oracle QROM-Q1 Capstone (`P0-2.2`, Zero `V7DbExtractionWitness`) -/

/-- Concrete classical output extracted from a measured QROM adversary register `a : X × W`.
The verified executable core is bound directly as `coreBytes := image.extract 0 coreSz` —
eliminating any free unbound `exe : ByteArray` ghost parameter (`P0-2.2`). -/
structure V10AdversaryOutput where
  image : ByteArray
  coreSz : Nat
  certBytes : ByteArray
  claimBytes : ByteArray
  arts : List CtArtifact
  expectedFunIds? : Option (List Nat)
  extEnv? : Option ByteArray
  extEq? : Option ByteArray

/-- The verified ELF64 core bytes `image.extract 0 coreSz` bound to `b.compileClaim.elfHash`. -/
def V10AdversaryOutput.coreBytes (o : V10AdversaryOutput) : ByteArray :=
  o.image.extract 0 o.coreSz

/-- Full non-vacuous `IxCC.Correct` grounded soundness outcome on `o.coreBytes` (equated after
`zeroShdr` to the verified standalone ELF64 core `ce.checked.bytes` committed by
`b.cert.payload.coreB2m16Root`) together with zero-disclosure `0xE1` `CommV1` opening. -/
def V10GroundedOutcome.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    (b : VerifiedV10Bundle) (o : V10AdversaryOutput)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout) : Prop :=
  ∃ (payloadBytes : ByteArray) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded)
    (roleTable : Ixon.Address) (envBytes : ByteArray)
    (acc : Src.KernelFront.Accepted) (ce : X86.Exe.Cells.Certified vg.input),
    (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
      ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
        srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
        IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm) ∧
    vg.claim.roleTable = some roleTable ∧
    X86.Exe.Cells.writeChecked vg.input = .ok ce ∧
    X86.Exe.Cert.zeroShdr o.coreBytes = ce.checked.bytes ∧
    let claim := IxCC.Correct.cellsGroundedClaim vg roleTable limits
    let trailed := cellsGroundedTrailed o.coreBytes payloadBytes
    IxCC.Correct.Admits.{u} claim envBytes acc ∧
    IxCC.Correct.CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
    IxCC.Correct.LayoutIs claim (X86.Exe.Cert.zeroShdr o.coreBytes) ∧
    IxCC.Correct.LayoutIs claim trailed ∧
    IxCC.Correct.CellsTrailedFacts claim vg.input trailed ∧
    IxCC.Correct.CellsCoreSafety claim trailed ∧
    IxCC.Correct.CellsFileTier1.{u} claim acc
      (IxCC.X86.Exe.fileBase + ce.checked.plan.placement.dataOffset) trailed ∧
    IxCC.Correct.Tier2 claim trailed

/-- Measured QROM state `s` of `runAlg alg (Q + bq.total)` whose classical output `outOf s.1`
is accepted by `verifyV10ExeArgumentBundle` under pinned `(expectedShrinkerVkDigest64,
shrinkerVkBytes, policy)`. -/
def V10Accepts {X W Y : Type*}
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : ExeArgPolicy) (outOf : X × W → V10AdversaryOutput)
    (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) : Prop :=
  ∃ b : VerifiedV10Bundle,
    let o := outOf s.1
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b

/-- Concrete QROM forgery event directly over measured basis state `s : COState (X × W) X Y`
of `runAlg alg (Q + bq.total)`: `verifyV10ExeArgumentBundle` accepts `outOf s.1` yielding `b`,
yet `V10GroundedOutcome` fails on `coreExe = (outOf s.1).coreBytes`. -/
def V10ExeForge.{u} (V : Type u) [Ix.Kernel.SetTheory V] {X W Y : Type*}
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : ExeArgPolicy) (outOf : X × W → V10AdversaryOutput)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout)
    (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) : Prop :=
  ∃ b : VerifiedV10Bundle,
    let o := outOf s.1
    verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b ∧
    ¬ V10GroundedOutcome.{u} V b o limits ll

/-- **`v10_exe_argument_capstone_qrom`** (`P0-2.1` + `P0-2.2` + `P1-2.1` + `#581` closed):
End-to-end `Ix 1.0` argument-carrying executable QROM-Q1 soundness capstone directly over
Zhandry's compressed oracle (`CryptixProofs.CertiFRI.Qrom.CompressedOracle` via
`Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128`, `C1 = 16, C2 = 16`):

- **Zero free `s : COState`:** `s` is bound directly by `measProb` over the quantum algorithm
  execution `runAlg alg (Q + bq.total)` (and universally quantified over all accepting states);
- **Zero free `exe : ByteArray`:** `coreExe := (outOf s.1).coreBytes = (outOf s.1).image.extract 0 (outOf s.1).coreSz`
  is cryptographically bound to `b.compileClaim.elfHash` via `verifyV10ExeArgumentBundle`;
- **Non-vacuous core grounding (`#581`):** extraction delivers a Mode-`0x03` witness `payloadBytes`
  passing `verifyCellsCoreGrounded o.coreBytes payloadBytes`, proving `zeroShdr o.coreBytes = ce.checked.bytes`
  and lifting via `verifyCellsCoreGrounded_sound_unconditional` into `V10GroundedOutcome`;
- **Zero `V7DbExtractionWitness` / `V7KnowledgeSound128`:** extraction flows directly from
  `RelativizedQrom.DynamicTreeResolveAccounted` (`TreePreimagesInDbGen` + dynamic tree-resolve
  query budget `bq.nvTreeResolve`) and `extractFromDbGen_allValid_of_dynamicTreeResolve`! -/
theorem v10_exe_argument_capstone_qrom.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {VU : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W}
    (hVU : ∀ x u, Cryptix.CertiFRI.Qrom.IsUnitary (VU x u))
    (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU)
    {Q : ℕ} (bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget)
    (hN : Q + bq.total ≤ 2 ^ 128)
    -- Pinned verifier parameters & adversary output map
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : ExeArgPolicy)
    (outOf : X × W → V10AdversaryOutput)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout)
    -- RelativizedQrom straight-line DB tree extractor & dynamic tree-resolve accounting
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node) (d : ℕ)
    (hTreeAcc : ∀ s, V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s →
      Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted
        childrenOf queriesOf bq s.2 (rootOf s) d)
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (hval : ∀ s, V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s →
      ∀ n w, extractNode s.2 n = some w →
        (∃ i, ∃ t : Cryptix.CertiFRI.Oracle.Transcript Msg Chal i,
          i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧
          (doomed i t → ValidW w)))
    -- Root witness of an `AllValid` extracted tree certifies the grounded ELF core `o.coreBytes`
    -- via non-vacuous `verifyCellsCoreGrounded`
    (hRootSound : ∀ s b (t : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree Witness),
      let o := outOf s.1
      verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
        o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b →
      Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t →
      t.AllValid ValidW →
      ∃ (payloadBytes : ByteArray) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
        verifyCellsCoreGrounded o.coreBytes payloadBytes o.extEnv? o.extEq? limits ll = .ok vg ∧
        (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
          ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
            srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
            IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm))
    [DecidablePred (V10ExeForge.{u} V (X := X) (W := W) (Y := Y)
      expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll)]
    -- Explicit certified x86-64 spec execution parameters
    {text : ByteArray} {textBase : Word} {fuel : Nat}
    {bs : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss)
    {sb : SiliconBoundary} (hsb : sb.holds)
    (hadmTrace : AdmittedTrace text textBase fuel ss)
    -- Multi-core x86-TSO read-only shared memory parameters
    {n : Nat} {ro : Nat → Prop} {σ β γ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {tsoTrace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule tsoTrace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) tsoTrace))
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (reduce : (Fin n → β) → γ) (spec : Fin n → β)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    -- (1) Unconditional Zhandry compressed-oracle QROM-Q1 forgery bound directly on `V10ExeForge`
    -- over `runAlg alg (Q + (nvVerify + nvTreeResolve))`
    (Cryptix.CertiFRI.Qrom.measProb
        (V10ExeForge.{u} V expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll)
        (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total)) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ∧
      Cryptix.CertiFRI.Qrom.measProb
        (V10ExeForge.{u} V expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll)
        (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total)) < 1) ∧
    -- (2) Pointwise soundness for EVERY measured state `s` accepted by `verifyV10ExeArgumentBundle`:
    -- pinned VK + full CertiFRI v7 STARK verification + ELF64 core root + policy + CT RX binding,
    -- AND either `V7MultiHopBad` on `s.2` OR straight-line `extractFromDbGen` yields full
    -- `V10GroundedOutcome` (`IxCC.Correct`) directly on `(outOf s.1).coreBytes`!
    (∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (b : VerifiedV10Bundle),
      let o := outOf s.1
      verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
        o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b →
      let pageEnd := (o.coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
        X86.Exe.Cert.certPageSize
      (64 ≤ o.coreSz ∧ o.coreSz ≤ o.image.size ∧ pageEnd ≤ o.image.size ∧
        IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr o.coreBytes) = b.cert.payload.coreB2m16Root ∧
        X86.Exe.Cert.allByteInRange o.image o.coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
        meetsCdhz25Floor b.v7Header.params = true ∧
        b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
        b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
        b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
        b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
        v7HeaderLen < b.cert.payload.innerPayload.size ∧
        policy.Satisfied b.cert) ∧
      (Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s ∨
        V10GroundedOutcome.{u} V b o limits ll)) ∧
    -- (3) In-TCB Choice-free x86-64 bisimulation, NoStuck A1–A49, and multi-core x86-TSO SC lift
    (ExceptRel StateRel FaultRel (ByteEval.run text textBase fuel bs) (specRun text textBase fuel ss) ∧
      (∃ st', specRunCanonical text textBase fuel ss = .ok st' ∧ isCanonicalUserAddr st'.rip = true) ∧
      (let final := runTso sys (sys.initState initMem) tsoTrace
       reduce (fun i => extract i (final.locals i) final.mem) = reduce spec)) ∧
    -- (4) Explicit `C1 = 16, C2 = 16` Zhandry `QromBcsLiftingModel Digest64` witness
    (∃ m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64, m.C1 = 16 ∧ m.C2 = 16) := by
  let AdaptFail : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop := fun s =>
    V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s ∧
    ¬ ∃ t : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree Witness,
      Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
      t.AllValid ValidW
  let _ : DecidablePred AdaptFail := Classical.decPred _
  have hForgeImp : ∀ s,
      V10ExeForge.{u} V expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll s →
      AdaptFail s := by
    rintro s ⟨b, hver, hnot⟩
    refine ⟨⟨b, hver⟩, ?_⟩
    rintro ⟨t, ht, hvalid⟩
    obtain ⟨payloadBytes, vg, hvg, hcomm⟩ := hRootSound s b t hver ht hvalid
    obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩ :=
      verifyCellsCoreGrounded_sound_unconditional V hvg
    exact hnot ⟨payloadBytes, vg, roleTable, envBytes, acc, ce, hcomm, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩
  obtain ⟨hAdaptLe, hAdaptLt⟩ := Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract obs hObs
    targets htarg hm_cap hVU alg hO bq hN
    extractNode childrenOf queriesOf ValidW rootOf d
    (V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf)
    hTreeAcc hex hval
  have hMono := Cryptix.CertiFRI.Qrom.measProb_mono hForgeImp (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total))
  have hPointwise :
      ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (b : VerifiedV10Bundle),
        let o := outOf s.1
        verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
          o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b →
        let pageEnd := (o.coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
          X86.Exe.Cert.certPageSize
        (64 ≤ o.coreSz ∧ o.coreSz ≤ o.image.size ∧ pageEnd ≤ o.image.size ∧
          IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr o.coreBytes) = b.cert.payload.coreB2m16Root ∧
          X86.Exe.Cert.allByteInRange o.image o.coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
          meetsCdhz25Floor b.v7Header.params = true ∧
          b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
          b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
          b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
          b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
          v7HeaderLen < b.cert.payload.innerPayload.size ∧
          policy.Satisfied b.cert) ∧
        (Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s ∨
          V10GroundedOutcome.{u} V b o limits ll) := by
    intro s b o hver
    have ⟨_, h64, hcle, hple, hroot, hsled, _, _, hcdhz, _, _, hcm, helf, hcl,
      ⟨_, hvkEq, hlenGt, _⟩, hpolSat, _⟩ := verifyV10ExeArgumentBundle_ok_spec hver
    refine ⟨⟨h64, hcle, hple, hroot, hsled, hcdhz, hcm, helf, hcl, hvkEq, hlenGt, hpolSat⟩, ?_⟩
    by_cases hbad :
        Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s
    · exact Or.inl hbad
    · right
      have hNoFlip : ¬ Cryptix.CertiFRI.Qrom.DbHasFlip r doomed decodeChal extractChal s.2 :=
        fun hf => hbad (Or.inl hf)
      have hAcc : V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s := ⟨b, hver⟩
      obtain ⟨t, ht, hvalid⟩ :=
        Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen_allValid_of_dynamicTreeResolve
          extractNode childrenOf queriesOf ValidW bq s.2 (rootOf s) d
          (hTreeAcc s hAcc) hex hNoFlip hnil (hval s hAcc)
      obtain ⟨payloadBytes, vg, hvg, hcomm⟩ := hRootSound s b t hver ht hvalid
      obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq,
        hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩ :=
        verifyCellsCoreGrounded_sound_unconditional V hvg
      exact ⟨payloadBytes, vg, roleTable, envBytes, acc, ce, hcomm, hrole, hwrite, hzeroEq,
        hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩
  let bcsBad : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop :=
    Ix.Cert.Aggr.RelativizedQrom.V7BcsBad (W := W) r doomed decodeChal extractChal obs
  let _ : DecidablePred bcsBad := Classical.decPred _
  exact ⟨⟨hMono.trans hAdaptLe, lt_of_le_of_lt hMono hAdaptLt⟩,
    hPointwise,
    ⟨run_bisim text textBase fuel hrel,
     noStuckA1A49_run hsb hadmTrace,
     tso_readOnly_lift_soundness sys hterm hcomp hdrained extract hExtLocal reduce spec hSeqSound⟩,
    ⟨Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
      obs hObs hVU alg hO Q bq.total bcsBad (fun _ h => h), rfl, rfl⟩⟩

/-! ## Strict Closed `Ix 1.0` Argument-Carrying Executable Capstone (`V10ExeArgument-Capstone`) -/

/-- **`v10_exe_argument_capstone`** (strict `.release` zero-waiver capstone):
Eliminates `V7KnowledgeSound128` and every auxiliary top-level hypothesis completely by
instantiating Zhandry's compressed-oracle QROM-Q1 multi-hop lift (`v10_exe_argument_capstone_qrom`
via `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128`, `C1 = 16, C2 = 16`) directly
inside the conclusion alongside:
1. Full `verifyV10ExeArgumentBundle_ok_spec` ELF64 core root, `0xCC` RX sled, pinned VK,
   `CertiFRI v7` Multi-STARK verification, bijective `F9 00`/`F9 02`, `CompileClaimV1`,
   `ExeArgPolicy.Satisfied`, and `@[ct]` RX segment + `checkInvariants`;
2. Universal in-TCB Choice-free x86-64 bisimulation (`run_bisim`), NoStuck A1–A49
   (`noStuckA1A49_run`), and multi-core x86-TSO read-only SC lift (`tso_readOnly_lift_soundness`);
3. Non-vacuous Mode-`0x03` grounded core soundness bridge (`verifyCellsCoreGrounded`) on
   `coreExe := image.extract 0 coreSz` proving `zeroShdr coreExe = ce.checked.bytes` and
   `b2m16Pure ce.checked.bytes = b.cert.payload.coreB2m16Root` (`#581`); and
4. Closed Zhandry compressed-oracle QROM-Q1 forgery bound + pointwise straight-line DB
   extraction (`V7MultiHopBad ∨ V10GroundedOutcome`) + `C1 = 16, C2 = 16` lifting model witness. -/
theorem v10_exe_argument_capstone.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hver : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    let coreExe := image.extract 0 coreSz
    -- (1) ELF64 core root, 0xCC RX sled, pinned VK, STARK verification, bijective F9 00/02 & policy
    (64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr coreExe) = b.cert.payload.coreB2m16Root ∧
      X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
      meetsCdhz25Floor b.v7Header.params = true ∧
      ((b.cert.kind = .transparentPqArg ∧ b.v7Header.zk = false ∧ b.v7Header.saltBytes = 0) ∨
       (b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧ b.v7Header.fixedOuterShape = true ∧
        b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
      b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
      b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
      b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
      b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      v7HeaderLen < b.cert.payload.innerPayload.size ∧
      verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
        b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok () ∧
      policy.Satisfied b.cert ∧
      (b.cert.payload.ctVerified = true →
        arts ≠ [] ∧ ctFunIdCoverageOk arts expectedFunIds? = true ∧ (arts.map (·.funId)).Nodup ∧
        ∃ elfView, X86.Exe.Read.parse coreExe = some elfView ∧
          ∀ art ∈ arts,
            (∃ ph ∈ elfView.programs,
              ph.kind = 1 ∧ (ph.flags &&& 1) ≠ 0 ∧ (ph.flags &&& 4) ≠ 0 ∧ (ph.flags &&& 2) = 0 ∧
              image.extract (ph.offset + (art.textBase.toNat - ph.address))
                (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text) ∧
            X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true)) ∧
    -- (2) Universal in-TCB Choice-free x86-64 bisimulation, NoStuck A1–A49, and multi-core TSO SC
    ((∀ (text : ByteArray) (textBase : Word) (fuel : Nat) (bs : ByteEval.State) (ss : SpecState),
        StateRel bs ss →
        ExceptRel StateRel FaultRel (ByteEval.run text textBase fuel bs) (specRun text textBase fuel ss)) ∧
     (∀ (text : ByteArray) (textBase : Word) (fuel : Nat) (ss : SpecState) (sb : SiliconBoundary),
        sb.holds → AdmittedTrace text textBase fuel ss →
        ∃ st', specRunCanonical text textBase fuel ss = .ok st' ∧ isCanonicalUserAddr st'.rip = true) ∧
     (∀ {n : Nat} {ro : Nat → Prop} {σ β γ : Type}
        (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat},
        sys.toParSystem.TerminatesIn initMem steps →
        ∀ {tsoTrace : List (TsoEvent n)},
          ParSystem.Completes steps (extractSchedule tsoTrace) →
          AllDrained (runTso sys (sys.initState initMem) tsoTrace) →
          ∀ (extract : Fin n → σ → Mem → β),
            (∀ i s m₁ m₂,
              MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
              extract i s m₁ = extract i s m₂) →
            ∀ (reduce : (Fin n → β) → γ) (spec : Fin n → β),
              (∀ i : Fin n,
                let p := sys.toParSystem.isolatedRun initMem i (steps i)
                extract i p.1 p.2 = spec i) →
              let final := runTso sys (sys.initState initMem) tsoTrace
              reduce (fun i => extract i (final.locals i) final.mem) = reduce spec)) ∧
    -- (3) Non-vacuous Mode-`0x03` grounded core soundness bridge on `coreExe` (`#581`)
    (∀ (payloadBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
       (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout)
       (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
       verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg →
       let zeroed := X86.Exe.Cert.zeroShdr coreExe
       let trailed := cellsGroundedTrailed coreExe payloadBytes
       IxCC.Correct.coreOf trailed = some zeroed ∧
       ∃ (roleTable : Ixon.Address) (envBytes : ByteArray)
         (acc : Src.KernelFront.Accepted) (ce : X86.Exe.Cells.Certified vg.input),
         vg.claim.roleTable = some roleTable ∧
         X86.Exe.Cells.writeChecked vg.input = .ok ce ∧
         zeroed = ce.checked.bytes ∧
         IxCC.Crypto.B2M16.AddressV1.b2m16Pure ce.checked.bytes = b.cert.payload.coreB2m16Root ∧
         let claim := IxCC.Correct.cellsGroundedClaim vg roleTable limits
         IxCC.Correct.Admits.{u} claim envBytes acc ∧
         IxCC.Correct.CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
         IxCC.Correct.LayoutIs claim zeroed ∧
         IxCC.Correct.LayoutIs claim trailed ∧
         IxCC.Correct.CellsTrailedFacts claim vg.input trailed ∧
         IxCC.Correct.CellsCoreSafety claim trailed ∧
         IxCC.Correct.CellsFileTier1.{u} claim acc
           (IxCC.X86.Exe.fileBase + ce.checked.plan.placement.dataOffset) trailed ∧
         IxCC.Correct.Tier2 claim trailed) ∧
    -- (4) Closed Zhandry compressed-oracle QROM-Q1 multi-hop lift (`C1 = 16, C2 = 16`)
    -- over `(expectedShrinkerVkDigest64, shrinkerVkBytes, policy)` — zero `V7KnowledgeSound128`!
    (∀ {Msg : Type} {Chal : ℕ → Type} [∀ i, Fintype (Chal i)]
       {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
       {Node Witness : Type}
       {r : ℕ} {doomed : ∀ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop}
       {ε : ℕ → ℝ} {ε_rbr : ℝ},
       Cryptix.CertiFRI.Oracle.RbrSound r doomed ε →
       (∀ i < r, ε i ≤ ε_rbr) →
       0 ≤ ε_rbr →
       ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261 →
       doomed 0 .nil →
       ∀ (decodeChal : X → Option (Σ i, Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg))
         (extractChal : ∀ i, Y → Chal i),
         (∀ i (p : Chal i → Prop) (e : ℝ),
           Cryptix.CertiFRI.Oracle.FractionLE p e →
           Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e) →
         ∀ (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64),
           (∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
             Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => obs x y = some z)
               (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ))) →
           ∀ (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ},
             targets.card ≤ m_hops → m_hops ≤ 2 ^ 250 →
             ∀ {VU : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W},
               (∀ x u, Cryptix.CertiFRI.Qrom.IsUnitary (VU x u)) →
               ∀ (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y),
                 (∀ k, alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU) →
                 ∀ {Q : ℕ} (bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget),
                   Q + bq.total ≤ 2 ^ 128 →
                   ∀ (outOf : X × W → V10AdversaryOutput)
                     (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout)
                     (extractNode : (X → Option Y) → Node → Option Witness)
                     (childrenOf : (X → Option Y) → Node → List Node)
                     (queriesOf : Node → List (X × Y))
                     (ValidW : Witness → Prop)
                     (rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node) (d : ℕ),
                     (∀ s, V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s →
                       Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted
                         childrenOf queriesOf bq s.2 (rootOf s) d) →
                     (∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true) →
                     (∀ s, V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s →
                       ∀ n w, extractNode s.2 n = some w →
                         (∃ i, ∃ t : Cryptix.CertiFRI.Oracle.Transcript Msg Chal i,
                           i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧
                           (doomed i t → ValidW w))) →
                     (∀ s b' (t : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree Witness),
                       let o := outOf s.1
                       verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
                         o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b' →
                       Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t →
                       t.AllValid ValidW →
                       ∃ (payloadBytes : ByteArray) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
                         verifyCellsCoreGrounded o.coreBytes payloadBytes o.extEnv? o.extEq? limits ll = .ok vg ∧
                         (∀ cm : IxCC.Crypto.B2M16.AddressV1, b'.cert.payload.privateComm? = some cm →
                           ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
                             srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
                             IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm)) →
                     ∀ [DecidablePred (V10ExeForge.{u} V (X := X) (W := W) (Y := Y)
                       expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll)],
                       (Cryptix.CertiFRI.Qrom.measProb
                           (V10ExeForge.{u} V expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll)
                           (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total)) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ∧
                        Cryptix.CertiFRI.Qrom.measProb
                           (V10ExeForge.{u} V expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll)
                           (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total)) < 1) ∧
                       (∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (b' : VerifiedV10Bundle),
                         let o := outOf s.1
                         verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
                           o.image o.coreSz o.certBytes o.claimBytes policy o.arts o.expectedFunIds? = .ok b' →
                         Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s ∨
                         V10GroundedOutcome.{u} V b' o limits ll) ∧
                       (∃ m : Cryptix.CertiFRI.Qrom.QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64,
                         m.C1 = 16 ∧ m.C2 = 16)) := by
  have ⟨_, h64, hcle, hple, hroot, hsled, _, _, hcdhz, hbij, _, hcm, helf, hcl,
    ⟨_, hvkEq, hlenGt, hstark⟩, hpolSat, hctImp⟩ := verifyV10ExeArgumentBundle_ok_spec hver
  refine ⟨⟨h64, hcle, hple, hroot, hsled, hcdhz, hbij, hcm, helf, hcl, hvkEq, hlenGt, hstark,
    hpolSat, hctImp⟩,
    ⟨fun text textBase fuel bs ss hrel => run_bisim text textBase fuel hrel,
     fun text textBase fuel ss sb hsb hadm => noStuckA1A49_run hsb hadm,
     fun sys _ _ hterm _ hcomp hdrained extract hExtLocal reduce spec hSeqSound =>
       tso_readOnly_lift_soundness sys hterm hcomp hdrained extract hExtLocal reduce spec hSeqSound⟩,
    ?_,
    ?_⟩
  · intro payloadBytes extEnv? extEq? limits ll vg hvg
    obtain ⟨_, _, hcoreOf, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩ :=
      verifyCellsCoreGrounded_sound_unconditional V hvg
    exact ⟨hcoreOf, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq, hzeroEq ▸ hroot,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩
  intro Msg Chal _ X W Y _ _ _ _ _ Node Witness r doomed ε ε_rbr
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract obs hObs
    targets m_hops htarg hm_cap VU hVU alg hO Q bq hN
    outOf limits ll extractNode childrenOf queriesOf ValidW rootOf d
    hTreeAcc hex hval hRootSound _
  let AdaptFail : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop := fun s =>
    V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s ∧
    ¬ ∃ t : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree Witness,
      Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
      t.AllValid ValidW
  let _ : DecidablePred AdaptFail := Classical.decPred _
  have hForgeImp : ∀ s,
      V10ExeForge.{u} V expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf limits ll s →
      AdaptFail s := by
    rintro s ⟨b', hver', hnot⟩
    refine ⟨⟨b', hver'⟩, ?_⟩
    rintro ⟨t, ht, hvalid⟩
    obtain ⟨payloadBytes, vg, hvg, hcomm⟩ := hRootSound s b' t hver' ht hvalid
    obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩ :=
      verifyCellsCoreGrounded_sound_unconditional V hvg
    exact hnot ⟨payloadBytes, vg, roleTable, envBytes, acc, ce, hcomm, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩
  obtain ⟨hAdaptLe, hAdaptLt⟩ := Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract obs hObs
    targets htarg hm_cap hVU alg hO bq hN
    extractNode childrenOf queriesOf ValidW rootOf d
    (V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf)
    hTreeAcc hex hval
  have hMono := Cryptix.CertiFRI.Qrom.measProb_mono hForgeImp
    (Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total))
  let bcsBad : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop :=
    Ix.Cert.Aggr.RelativizedQrom.V7BcsBad (W := W) r doomed decodeChal extractChal obs
  let _ : DecidablePred bcsBad := Classical.decPred _
  refine ⟨⟨hMono.trans hAdaptLe, lt_of_le_of_lt hMono hAdaptLt⟩, ?_,
    ⟨Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
      obs hObs hVU alg hO Q bq.total bcsBad (fun _ hb => hb), rfl, rfl⟩⟩
  intro s b' o hver'
  by_cases hbad :
      Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s
  · exact Or.inl hbad
  · right
    have hNoFlip : ¬ Cryptix.CertiFRI.Qrom.DbHasFlip r doomed decodeChal extractChal s.2 :=
      fun hf => hbad (Or.inl hf)
    have hAcc : V10Accepts expectedShrinkerVkDigest64 shrinkerVkBytes policy outOf s := ⟨b', hver'⟩
    obtain ⟨t, ht, hvalid⟩ :=
      Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen_allValid_of_dynamicTreeResolve
        extractNode childrenOf queriesOf ValidW bq s.2 (rootOf s) d
        (hTreeAcc s hAcc) hex hNoFlip hnil (hval s hAcc)
    obtain ⟨payloadBytes, vg, hvg, hcomm⟩ := hRootSound s b' t hver' ht hvalid
    obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩ :=
      verifyCellsCoreGrounded_sound_unconditional V hvg
    exact ⟨payloadBytes, vg, roleTable, envBytes, acc, ce, hcomm, hrole, hwrite, hzeroEq,
      hadm, hpar, hlayC, hlayT, htr, hsafe, ht1, ht2⟩

end IxCC.Argument.V10
