import Ix.Cert.MultiStark.PinnedVerifier

/-! # The `BatchLogDegLE 23` verifier gate that `ix verify` runs (`Ix.Cert.MultiStark.BatchLogDeg23Core`)

The executable half of `Ix.Cert.MultiStark.BatchLogDeg23`: the fail-closed pinned batch verifier
`verifyBatchBytesPinnedLogDeg23` (installed by `Ix.Cli.BatchVerifierLean` for `ix verify --qrom64`)
and the definitions it runs. This module imports neither Mathlib nor `CryptixProofs.CertiFRI`, so the
`ix` executable links it without compiling either (the Nix packages stub both).
`Ix.Cert.MultiStark.BatchLogDeg23` imports this module and proves its soundness statements about
these same definitions; the names keep the `Ix.Cert.MultiStark.BatchLogDeg23` namespace.

Two definitions elaborate to different terms than they did in that Mathlib-importing module, with
the same values:
* the key shape check `keyIxVmC2p23ShapeOkB` reads CertiFRI's executable bounds
  (`Cryptix.CertiFRI.Stark.Admissible.maxWidthBound`, `constraintBound`, `zetaBound`, `cosetBound`,
  `lenBound`), which CertiFRI proves equal to the proof-side bounds by `rfl`
  (`Cryptix.CertiFRI.Stark.Admissible.*_eq`); `BatchLogDeg23.keyIxVmC2p23ShapeOkB_eq` restates the check
  over the proof-side bounds;
* in `keyPreprocessedHeightLeB`, `2 ^ cap` is core's `Nat` power rather than Mathlib's
  `Monoid.npow`, which is definitionally the same; `BatchLogDeg23.keyPreprocessedHeightLeB_iff`
  states the check with Mathlib's. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.BatchLogDeg23

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
  Ix.Cert.MultiStark.Pinned

/-! ## 1. Canonical Cap and Structural Log-Degree Predicates -/

/-- Canonical maximum active trace log-degree enforced for `64.0`-bit post-quantum QROM soundness
on inner pinned `v6` batches (`BatchLogDegLE 23`, matching `QROM64_MAX_LOG_DEGREE` in
`compact_codec.rs`). For 1-shard outer compact proofs, use the per-preset ceiling
`outerCompact64MaxLogDegree` (`balanced`: `22`/`21`, `fast`: `24`/`23`, `compact`: `19`/`18`). -/
def qrom64MaxLogDegree : Nat := 23

/-- Canonical maximum shard count enforced for `64.0`-bit post-quantum QROM soundness on inner
pinned `v6` batches (`IxVmC2p23_4096ShShape`, `shards ≤ 4096`). -/
def qrom64MaxShards : Nat := 4096

/-- Concrete `IxVmC2p23_4096ShShape` ceilings matching `Ix.Cert.Security.IxVmC2p23_4096ShShape`. -/
def ixVmC2p23MaxCircuits : Nat := 910
def ixVmC2p23MaxWidth : Nat := 4096
def ixVmC2p23MaxConstraint : Nat := 32768
def ixVmC2p23MaxZeta : Nat := 68719476736
def ixVmC2p23MaxCoset : Nat := 31267361914880
def ixVmC2p23MaxRows : Nat := 31267361914880
def ixVmC2p23MaxRowItems : Nat := 562949953421312
def ixVmC2p23MaxLen : Nat := 256

/-- Tightened `BatchBounds` for compiled `IxVM-C` (`IxVmC2p23_4096ShShape`): `shards = 4096`,
`claims = 1`, `messages = 2 * MAX_CLOSURE_PAIRS`, `len = max 3 (maxLookupLen key)`,
`rows = 31267361914880`, and `lookupRows` sized so `rowItemBound = 562949953421312`. -/
def ixVmC2p23Bounds (key : Key) : BatchBounds where
  shards := qrom64MaxShards
  claims := Pinned.MAX_SHARD_CLAIMS
  messages := 2 * MAX_CLOSURE_PAIRS
  len := max 3 (Pinned.maxLookupLen key)
  rows := ixVmC2p23MaxRows
  lookupRows :=
    ixVmC2p23MaxRowItems - (qrom64MaxShards * Pinned.MAX_SHARD_CLAIMS + 2 * MAX_CLOSURE_PAIRS)

/-- Check that a decoded pinned batch has at most `maxShards` shard headers and shard proofs. -/
def pinnedBatchShardsLeB (maxShards : Nat) (pb : PinnedBatch) : Bool :=
  decide (pb.batch.preamble.headers.size ≤ maxShards) &&
    decide (pb.batch.proofs.size ≤ maxShards)

/-- Byte-level shard-count cap check on `proofBytes`. -/
def batchShardsLeB (maxShards : Nat) (proofBytes : ByteArray) : Bool :=
  match decodeBatchPinned proofBytes with
  | some pb => pinnedBatchShardsLeB maxShards pb
  | none => false

/-- Check that every log-degree entry in `logDegrees` is at most `cap`. -/
def logDegreesLeB (cap : Nat) (logDegrees : Array Nat) : Bool :=
  logDegrees.toList.all fun k => decide (k ≤ cap)

/-- Check that every shard header in `pre` has all `logDegrees ≤ cap`. -/
def preambleLogDegLeB (cap : Nat) (pre : Stark.BatchPreamble Goldilocks Digest) : Bool :=
  pre.headers.toList.all fun hdr => logDegreesLeB cap hdr.logDegrees

/-- Check that every shard header AND every shard proof in a decoded pinned batch `pb` has all
`logDegrees ≤ cap`. -/
def pinnedBatchLogDegLeB (cap : Nat) (pb : PinnedBatch) : Bool :=
  preambleLogDegLeB cap pb.batch.preamble &&
    pb.batch.proofs.toList.all fun p => logDegreesLeB cap p.logDegrees

/-- Check that every circuit in `key.circuits` has `preprocessedHeight ≤ 2 ^ cap`
(including inactive preprocessed circuits in the verifying key, discharging `SecurityAudit`'s
`hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ cap`). -/
def keyPreprocessedHeightLeB (cap : Nat) (key : Key) : Bool :=
  key.circuits.toList.all fun c => decide (c.preprocessedHeight ≤ 2 ^ cap)

/-! ## 2. Byte-Level Decoders & Header Checks (Pinned Batch) -/

/-- **Byte-level pinned batch log-degree cap predicate**: decodes `proofBytes` via
`Wire.decodeBatchPinned` and checks that every active shard's `logDegrees` (in both preamble
headers and shard proofs) is `≤ cap`. Fails closed (`false`) if `proofBytes` fails to decode or
any active log-degree exceeds `cap`. -/
def batchLogDegLeB (cap : Nat) (proofBytes : ByteArray) : Bool :=
  match decodeBatchPinned proofBytes with
  | some pb => pinnedBatchLogDegLeB cap pb
  | none => false

/-- **Byte-level pinned key preprocessed-height cap predicate**: decodes `vkBytes` via
`Wire.decodeKey` and checks that every circuit in `key.circuits` satisfies
`c.preprocessedHeight ≤ 2 ^ cap`. Fails closed (`false`) if `vkBytes` fails to decode or any
circuit (including inactive preprocessed circuits) has `preprocessedHeight > 2 ^ cap`. -/
def batchKeyPreprocessedHeightLeB (cap : Nat) (vkBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | some key => keyPreprocessedHeightLeB cap key
  | none => false

/-- Runtime check of EVERY key-level ceiling required by `Ix.Cert.Security.IxVmC2p23_4096ShShape`
at `ixVmC2p23Bounds key`: preprocessed heights `≤ 2^23`, circuits `≤ 910`, `maxWidthBound ≤ 4096`,
`constraintBound ≤ 32768`, `zetaBound ≤ 68719476736`, `cosetBound ≤ 31267361914880`,
`lenBound ≤ 256`, and `Admissible.boundsMax < Goldilocks.order`. The bounds are CertiFRI's
executable ones (`Admissible.*`); `BatchLogDeg23.keyIxVmC2p23ShapeOkB_eq` states this check over
the proof-side bounds the shape statement uses. -/
def keyIxVmC2p23ShapeOkB (key : Key) : Bool :=
  keyPreprocessedHeightLeB qrom64MaxLogDegree key &&
    match key.toPinnedSystem with
    | none => false
    | some sys =>
      let B := ixVmC2p23Bounds key
      decide (sys.circuits.size ≤ ixVmC2p23MaxCircuits) &&
        decide (Admissible.maxWidthBound sys 3 ≤ ixVmC2p23MaxWidth) &&
        decide (Admissible.constraintBound sys 3 ≤ ixVmC2p23MaxConstraint) &&
        decide (Admissible.zetaBound sys ≤ ixVmC2p23MaxZeta) &&
        decide (Admissible.cosetBound sys ≤ ixVmC2p23MaxCoset) &&
        decide (Admissible.lenBound sys B ≤ ixVmC2p23MaxLen) &&
        decide (Admissible.boundsMax sys B < Goldilocks.order)

/-- Byte-level `IxVmC2p23_4096ShShape` key check on `vkBytes`. -/
def batchKeyIxVmC2p23ShapeOkB (vkBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | some key => keyIxVmC2p23ShapeOkB key
  | none => false

/-- Byte-level `IxVmC2p23_4096ShShape` batch shard-cap (`≤ 4096`) and row-budget check on
`(vkBytes, proofBytes)`. -/
def batchIxVmC2p23RowBudgetOkB (vkBytes proofBytes : ByteArray) : Bool :=
  match decodeKey vkBytes, decodeBatchPinned proofBytes with
  | some key, some pb =>
    match key.toPinnedSystem with
    | some sys =>
      pinnedBatchShardsLeB qrom64MaxShards pb &&
        Admissible.rowBudgetOk sys (ixVmC2p23Bounds key) pb.batch.preamble
    | none => false
  | _, _ => false

/-! ## 3. Fail-Closed `LogDeg23` Runtime Verifier -/

/-- **Fail-closed pinned batch verifier for a statement with explicit log-degree cap `cap`**:
enforces `batchKeyPreprocessedHeightLeB cap vkBytes` (`∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ cap`)
and `batchLogDegLeB cap proofBytes` before running `Pinned.verifyBatchBytesPinnedWith`. -/
def verifyBatchBytesPinnedWithLogDegCap (cap : Nat)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  batchKeyPreprocessedHeightLeB cap vkBytes &&
    batchLogDegLeB cap proofBytes &&
    Pinned.verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes

/-- **Fail-closed 64.0-bit PQ pinned batch verifier for a statement (`IX-21`)**: enforces the
full `IxVmC2p23_4096ShShape` key ceilings (`preprocessedHeight ≤ 2^23`, `circuits ≤ 910`, width,
constraint/zeta/coset/len/boundsMax), shard cap (`≤ 4096`), tightened `ixVmC2p23Bounds` row budget,
active trace `BatchLogDegLE 23`, and `Pinned.verifyBatchBytesPinnedWith`. -/
def verifyBatchBytesPinnedWithLogDeg23
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  batchKeyIxVmC2p23ShapeOkB vkBytes &&
    batchIxVmC2p23RowBudgetOkB vkBytes proofBytes &&
    verifyBatchBytesPinnedWithLogDegCap qrom64MaxLogDegree vkBytes claimsBytes messagesBytes proofBytes

/-- **Fail-closed 64.0-bit PQ pinned batch verifier (`IX-21`)**: `verifyBatchBytesPinnedWithLogDeg23`
at the proof's own `MEMSEG` closure messages (`Pinned.proofMessagesBytes`). -/
def verifyBatchBytesPinnedLogDeg23
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytesPinnedWithLogDeg23 vkBytes claimsBytes
    (Pinned.proofMessagesBytes proofBytes) proofBytes

end Ix.Cert.MultiStark.BatchLogDeg23
