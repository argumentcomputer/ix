import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.Security.SecurityAudit
import CertiFriProofs.Qrom.StarkPinnedQrom
import CertiFriProofs.P3.CompactOracle
import CertiFriProofs.P3.CompactZkTransfer

/-! # Runtime `BatchLogDegLE 23` Verifier Gate for 64.0-Bit Post-Quantum QROM (`Ix.Cert.MultiStark.BatchLogDeg23`)

CertiFRI's tightened `64.0`-bit post-quantum standard-QRO soundness theorems
(`Ix.Cert.Security.ixVm2p23_*_stdQro64_uncond`, `ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`,
`aggr2p22_16sh_stdQro64_uncond`, `rec2p22_1sh_stdQro64_uncond`, `ep1V6Hop4_stdQro64_uncond`)
require `CertiFri.Qrom.BatchLogDegLE 23` on the verified batch, whereas the unguarded runtime
verifiers (`Pinned.verifyBatchBytesPinned`, `OuterCompact.outerAcceptsStrict`) accept traces up to
full Goldilocks capacity (`2^30` inner / `2^28` EP1, covered unconditionally at `~61.5` bits).

This module provides fail-closed pure-Lean verifier gates enforcing `log_degree ≤ 23` at verify
time and mechanically proves that acceptance discharges `CertiFri.Qrom.BatchLogDegLE 23` directly:

1. **Core & byte-level predicates:**
   - `qrom64MaxLogDegree : Nat := 23`
   - `logDegreesLeB`, `preambleLogDegLeB`, `pinnedBatchLogDegLeB`
   - `batchLogDegLeB (cap : Nat) (proofBytes : ByteArray) : Bool` (decodes `decodeBatchPinned` and
     checks every shard header's and shard proof's `logDegrees` is `≤ cap`)
   - `compactHeaderLogDegLeB (cap numCircuits : Nat) (compactBytes : ByteArray) : Bool`
     (header-only `compact-v1` decoder matching `crates/stark-shrinker/src/compact_codec.rs`,
     proved exact against `decodeCompactWith` / `decodeCompactV6` / `decodeCompactV6Zk`)
   - `compactLogDegLeB (cap : Nat) (zk : Bool) (keyBytes compactBytes : ByteArray) : Bool`
2. **Fail-closed `cap = 23` verifier wrappers:**
   - `verifyBatchBytesPinnedWithLogDeg23` / `verifyBatchBytesPinnedLogDeg23`
   - `outerAcceptsStrictLogDeg23` / `outerAcceptsLogDeg23`
3. **Soundness bridge theorems:**
   - `verifyBatchBytesPinnedLogDeg23_sound` / `verifyBatchBytesPinnedWithLogDeg23_sound`:
     acceptance implies BOTH `Pinned.verifyBatchBytesPinned` (`With`) AND
     `CertiFri.Qrom.BatchLogDegLE 23 pb` (plus `∀ k ∈ hdr.logDegrees, k ≤ 23` and
     `∀ k ∈ p.logDegrees, k ≤ 23`).
   - `outerAcceptsStrictLogDeg23_transparent_sound` & `outerAcceptsStrictLogDeg23_zk_sound`:
     acceptance implies BOTH `OuterCompact.outerAcceptsStrict` AND every active circuit's
     `log_degree ≤ 23` (including `BatchLogDegLE 23 ⟨oneShardBatch cs p, #[]⟩` for transparent
     outer proofs and the active-index bound for hiding outer proofs).
4. **Unconditional `64.0`-bit QROM bridge (zero `BatchLogDegLE 23` side condition on the adversary):**
   - `batchPinnedPrunedSpongeAcceptsLogDeg23`: gated ideal-sponge verifier enforcing
     `pinnedBatchLogDegLeB 23 a`.
   - `ixVm2p23_4096sh_logDeg23_stdQro64_uncond`,
     `ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond`, and
     `ep1V6Hop4_logDeg23_stdQro64_uncond`: discharge `BatchLogDegLE 23` directly from the runtime
     verifier gate into CertiFRI's `64.0`-bit standard-QRO theorems.
5. **Positive/negative boundary controls & `#guard_msgs #print axioms` audit:**
   Every headline theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.BatchLogDeg23

open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark CertiFri.Stark.Model
  CertiFri.Qrom CertiFri.Exec.Stark CertiFri.P3.GoldilocksExt3
  Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.OuterCompact Ix.Cert.Security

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
def ixVmC2p23MaxZeta : Nat := 42949672960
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

/-- Per-preset `64.0`-bit post-quantum QROM active trace log-degree cap keyed by `(zk, fri)`
(matching CertiFRI's 133-bit joint multi-arity PCS RBR bounds in `GoldilocksExt3QromCompact` and
`outer_qrom64_max_log_degree_for_fri` in `crates/stark-shrinker/src/compact_codec.rs`):
- `FriParams.compact400KBBalanced` (`"balanced"`): transparent `22`, hiding (`--stark-zk`) `21`;
- `FriParams.compact400KBFast` (`"fast"`): transparent `24`, hiding (`--stark-zk`) `23`;
- `FriParams.ultraCompact400KBZk` (`"compact"`): transparent `19`, hiding (`--stark-zk`) `18`. -/
def outerCompact64MaxLogDegreeOfFri (zk : Bool) (fri : FriParams) : Option Nat :=
  if fri == FriParams.compact400KBBalanced then some (if zk then 21 else 22)
  else if fri == FriParams.compact400KBFast then some (if zk then 23 else 24)
  else if fri == FriParams.ultraCompact400KBZk then some (if zk then 18 else 19)
  else none

/-- Per-preset `64.0`-bit post-quantum QROM active trace log-degree cap keyed by `(zk, profile)`
(matching `OuterCompact.outerProfile` and `outer_qrom64_max_log_degree_for_profile` in
`crates/stark-shrinker/src/compact_codec.rs`). -/
def outerCompact64MaxLogDegree (zk : Bool) : String → Option Nat
  | "balanced" => some (if zk then 21 else 22)
  | "fast" => some (if zk then 23 else 24)
  | "compact" => some (if zk then 18 else 19)
  | _ => none

theorem outerCompact64MaxLogDegreeOfFri_eq_of_outerProfile {zk : Bool} {profile : String}
    {P : Profile} (hP : OuterCompact.outerProfile zk profile = some P) :
    outerCompact64MaxLogDegreeOfFri zk P.fri = outerCompact64MaxLogDegree zk profile := by
  unfold OuterCompact.outerProfile at hP
  split at hP <;> cases hP <;> cases zk <;> decide

theorem outerCompact64MaxLogDegreeOfFri_eq_of_outerProfileStrict {zk : Bool} {profile : String}
    {P : Profile} (hP : OuterCompact.outerProfileStrict zk profile = some P) :
    outerCompact64MaxLogDegreeOfFri zk P.fri = outerCompact64MaxLogDegree zk profile := by
  unfold OuterCompact.outerProfileStrict at hP
  cases h0 : OuterCompact.outerProfile zk profile with
  | none => simp [h0] at hP
  | some P0 =>
    simp only [h0, Option.map_some, Option.some.injEq] at hP
    subst hP
    exact outerCompact64MaxLogDegreeOfFri_eq_of_outerProfile (P := P0) h0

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

theorem logDegreesLeB_iff (cap : Nat) (logDegrees : Array Nat) :
    logDegreesLeB cap logDegrees = true ↔ ∀ k ∈ logDegrees, k ≤ cap := by
  unfold logDegreesLeB
  simp only [List.all_eq_true, decide_eq_true_eq, Array.mem_def]

theorem logDegreesLeB_getD_le {cap : Nat} {logDegrees : Array Nat}
    (h : logDegreesLeB cap logDegrees = true) (pos : Nat) :
    logDegrees.getD pos 0 ≤ cap := by
  by_cases hpos : pos < logDegrees.size
  · have hget : logDegrees.getD pos 0 = logDegrees[pos] := by
      simp [Array.getD, hpos]
    rw [hget]
    exact (logDegreesLeB_iff cap logDegrees).mp h logDegrees[pos] (Array.getElem_mem hpos)
  · have hget : logDegrees.getD pos 0 = 0 := by
      simp [Array.getD, hpos]
    rw [hget]
    exact Nat.zero_le cap

theorem preambleLogDegLeB_iff (cap : Nat) (pre : Stark.BatchPreamble Goldilocks Digest) :
    preambleLogDegLeB cap pre = true ↔
      ∀ hdr ∈ pre.headers, ∀ k ∈ hdr.logDegrees, k ≤ cap := by
  unfold preambleLogDegLeB
  simp only [List.all_eq_true, Array.mem_def, logDegreesLeB_iff]

/-- `preambleLogDegLeB cap pb.batch.preamble = true` directly discharges
`CertiFri.Qrom.BatchLogDegLE cap pb`. -/
theorem preambleLogDegLeB_implies_BatchLogDegLE {cap : Nat} {pb : PinnedBatch}
    (h : preambleLogDegLeB cap pb.batch.preamble = true) :
    BatchLogDegLE cap pb := by
  intro hdr hhdr pos _
  have hhdr' : logDegreesLeB cap hdr.logDegrees = true :=
    List.all_eq_true.mp h hdr (Array.mem_def.mp hhdr)
  exact logDegreesLeB_getD_le hhdr' pos

/-- `pinnedBatchLogDegLeB cap pb = true` directly discharges `CertiFri.Qrom.BatchLogDegLE cap pb`
and bounds every header and shard proof log-degree by `cap`. -/
theorem pinnedBatchLogDegLeB_spec {cap : Nat} {pb : PinnedBatch}
    (h : pinnedBatchLogDegLeB cap pb = true) :
    BatchLogDegLE cap pb ∧
      (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ cap) ∧
      (∀ p ∈ pb.batch.proofs, ∀ k ∈ p.logDegrees, k ≤ cap) := by
  simp only [pinnedBatchLogDegLeB, Bool.and_eq_true] at h
  refine ⟨preambleLogDegLeB_implies_BatchLogDegLE h.1,
    (preambleLogDegLeB_iff cap pb.batch.preamble).mp h.1, ?_⟩
  intro p hp k hk
  exact (logDegreesLeB_iff cap p.logDegrees).mp (List.all_eq_true.mp h.2 p (Array.mem_def.mp hp)) k hk

/-- Check that every circuit in `key.circuits` has `preprocessedHeight ≤ 2 ^ cap`
(including inactive preprocessed circuits in the verifying key, discharging `SecurityAudit`'s
`hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ cap`). -/
def keyPreprocessedHeightLeB (cap : Nat) (key : Key) : Bool :=
  key.circuits.toList.all fun c => decide (c.preprocessedHeight ≤ 2 ^ cap)

theorem keyPreprocessedHeightLeB_iff (cap : Nat) (key : Key) :
    keyPreprocessedHeightLeB cap key = true ↔
      ∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ cap := by
  unfold keyPreprocessedHeightLeB
  simp only [List.all_eq_true, decide_eq_true_eq, Array.mem_def]

private theorem nat_log2_le_of_le_pow {n cap : Nat} (hn : n ≤ 2 ^ cap) :
    Nat.log2 n ≤ cap := by
  by_cases h0 : n = 0
  · subst h0
    simp [Nat.log2]
  · have hpos : 0 < 2 ^ cap := Nat.pow_pos (by omega)
    have hlt : n < 2 ^ (cap + 1) := by
      rw [Nat.pow_succ]
      omega
    have hlog : Nat.log2 n < cap + 1 := (Nat.log2_lt h0).mpr hlt
    omega

private theorem Key.buildSystem_circuits {k : Key} {maxLogDegree : Nat}
    {sys : System Goldilocks Digest}
    (h : k.buildSystem maxLogDegree = some sys) :
    sys.circuits = k.circuits.map KeyCircuit.toCircuit := by
  unfold Key.buildSystem at h
  split at h
  · exact absurd h (by simp)
  · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

theorem Key.toPinnedSystem_circuits {k : Key} {sys : System Goldilocks Digest}
    (h : k.toPinnedSystem = some sys) :
    sys.circuits = k.circuits.map KeyCircuit.toCircuit := by
  unfold Key.toPinnedSystem at h
  split at h
  · exact Key.buildSystem_circuits h
  · exact absurd h (by simp)

/-- `keyPreprocessedHeightLeB cap key = true` on a key with `key.toPinnedSystem = some sys`
directly discharges the exact `hpreH` hypothesis shape required by
`Ix.Cert.Security.SecurityAudit` (`InnerV6ShapeBounds.hpreH` / `Ep1V6ShapeBounds.hpreH`):
`∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ cap`. -/
theorem keyPreprocessedHeightLeB_implies_hpreH {cap : Nat} {key : Key}
    {sys : System Goldilocks Digest}
    (hpre : keyPreprocessedHeightLeB cap key = true)
    (hsys : key.toPinnedSystem = some sys) :
    ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ cap := by
  have hcircs := Key.toPinnedSystem_circuits hsys
  have hall := (keyPreprocessedHeightLeB_iff cap key).mp hpre
  intro ci
  by_cases hci : ci < sys.circuits.size
  · have hget : sys.circuits.getD ci default = sys.circuits[ci] := by
      simp [Array.getD, hci]
    rw [hget]
    have hci' : ci < key.circuits.size := by
      rw [hcircs, Array.size_map] at hci
      exact hci
    have heq : sys.circuits[ci] = (key.circuits[ci]).toCircuit := by
      simp [hcircs]
    rw [heq]
    exact nat_log2_le_of_le_pow (hall key.circuits[ci] (Array.getElem_mem hci'))
  · have hget : sys.circuits.getD ci default = default := by
      simp [Array.getD, hci]
    rw [hget]
    have hdef : (default : Circuit Goldilocks).preprocessedHeight = 0 := rfl
    rw [hdef]
    simp [Nat.log2]

/-! ## 2. Byte-Level Decoders & Header Checks (Pinned Batch + Compact Outer) -/

/-- **Byte-level pinned batch log-degree cap predicate**: decodes `proofBytes` via
`Wire.decodeBatchPinned` and checks that every active shard's `logDegrees` (in both preamble
headers and shard proofs) is `≤ cap`. Fails closed (`false`) if `proofBytes` fails to decode or
any active log-degree exceeds `cap`. -/
def batchLogDegLeB (cap : Nat) (proofBytes : ByteArray) : Bool :=
  match decodeBatchPinned proofBytes with
  | some pb => pinnedBatchLogDegLeB cap pb
  | none => false

/-- Specification of `batchLogDegLeB`: returning `true` guarantees `decodeBatchPinned` succeeds,
`CertiFri.Qrom.BatchLogDegLE cap pb` holds, and every header and proof log-degree is `≤ cap`. -/
theorem batchLogDegLeB_spec {cap : Nat} {proofBytes : ByteArray}
    (h : batchLogDegLeB cap proofBytes = true) :
    ∃ pb, decodeBatchPinned proofBytes = some pb ∧
      BatchLogDegLE cap pb ∧
      (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ cap) ∧
      (∀ p ∈ pb.batch.proofs, ∀ k ∈ p.logDegrees, k ≤ cap) := by
  unfold batchLogDegLeB at h
  cases hdec : decodeBatchPinned proofBytes with
  | none => simp [hdec] at h
  | some pb =>
    simp only [hdec] at h
    obtain ⟨hdeg, hhdr, hpr⟩ := pinnedBatchLogDegLeB_spec h
    exact ⟨pb, rfl, hdeg, hhdr, hpr⟩

/-- Direct bridge: if `batchLogDegLeB cap proofBytes = true` and `decodeBatchPinned proofBytes = some pb`,
then `BatchLogDegLE cap pb` holds. -/
theorem batchLogDegLeB_implies_BatchLogDegLE {cap : Nat} {proofBytes : ByteArray} {pb : PinnedBatch}
    (h : batchLogDegLeB cap proofBytes = true)
    (hdec : decodeBatchPinned proofBytes = some pb) :
    BatchLogDegLE cap pb := by
  obtain ⟨pb', hdec', hdeg, -, -⟩ := batchLogDegLeB_spec h
  rw [hdec] at hdec'
  cases hdec'
  exact hdeg

/-- **Byte-level pinned key preprocessed-height cap predicate**: decodes `vkBytes` via
`Wire.decodeKey` and checks that every circuit in `key.circuits` satisfies
`c.preprocessedHeight ≤ 2 ^ cap`. Fails closed (`false`) if `vkBytes` fails to decode or any
circuit (including inactive preprocessed circuits) has `preprocessedHeight > 2 ^ cap`. -/
def batchKeyPreprocessedHeightLeB (cap : Nat) (vkBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | some key => keyPreprocessedHeightLeB cap key
  | none => false

/-- Specification of `batchKeyPreprocessedHeightLeB`: returning `true` guarantees `decodeKey`
succeeds and every circuit in `key.circuits` has `preprocessedHeight ≤ 2 ^ cap`. -/
theorem batchKeyPreprocessedHeightLeB_spec {cap : Nat} {vkBytes : ByteArray}
    (h : batchKeyPreprocessedHeightLeB cap vkBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧
      ∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ cap := by
  unfold batchKeyPreprocessedHeightLeB at h
  cases hk : decodeKey vkBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk] at h
    exact ⟨key, rfl, (keyPreprocessedHeightLeB_iff cap key).mp h⟩

/-- Direct bridge: if `batchKeyPreprocessedHeightLeB cap vkBytes = true`, `decodeKey vkBytes =
some key`, and `key.toPinnedSystem = some sys`, then `SecurityAudit`'s `hpreH` hypothesis
`∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ cap` holds. -/
theorem batchKeyPreprocessedHeightLeB_implies_hpreH {cap : Nat} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest}
    (h : batchKeyPreprocessedHeightLeB cap vkBytes = true)
    (hk : decodeKey vkBytes = some key)
    (hsys : key.toPinnedSystem = some sys) :
    ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ cap := by
  unfold batchKeyPreprocessedHeightLeB at h
  rw [hk] at h
  exact keyPreprocessedHeightLeB_implies_hpreH h hsys

/-- Runtime check of EVERY key-level ceiling required by `Ix.Cert.Security.IxVmC2p23_4096ShShape`
at `ixVmC2p23Bounds key`: preprocessed heights `≤ 2^23`, circuits `≤ 910`, `maxWidthBound ≤ 4096`,
`constraintBound ≤ 32768`, `zetaBound ≤ 42949672960`, `cosetBound ≤ 31267361914880`,
`lenBound ≤ 256`, and `Admissible.boundsMax < Goldilocks.order`. -/
def keyIxVmC2p23ShapeOkB (key : Key) : Bool :=
  keyPreprocessedHeightLeB qrom64MaxLogDegree key &&
    match key.toPinnedSystem with
    | none => false
    | some sys =>
      let B := ixVmC2p23Bounds key
      decide (sys.circuits.size ≤ ixVmC2p23MaxCircuits) &&
        decide (maxWidthBound sys 3 ≤ ixVmC2p23MaxWidth) &&
        decide (constraintBound sys 3 ≤ ixVmC2p23MaxConstraint) &&
        decide (zetaBound sys ≤ ixVmC2p23MaxZeta) &&
        decide (cosetBound sys ≤ ixVmC2p23MaxCoset) &&
        decide (lenBound sys B.toBounds ≤ ixVmC2p23MaxLen) &&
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

/-- `Pinned.keyOk key = true` together with `keyIxVmC2p23ShapeOkB key = true` directly discharges
the ENTIRE `Ix.Cert.Security.IxVmC2p23_4096ShShape sys (ixVmC2p23Bounds key)` structure! -/
theorem keyIxVmC2p23ShapeOkB_implies_shape {key : Key} {sys : System Goldilocks Digest}
    (hkey : Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hsh : keyIxVmC2p23ShapeOkB key = true) :
    IxVmC2p23_4096ShShape sys (ixVmC2p23Bounds key) := by
  obtain ⟨hbl, hqn, hqpow, _, hadm, _, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  unfold keyIxVmC2p23ShapeOkB at hsh
  simp only [hsys, Bool.and_eq_true, decide_eq_true_eq] at hsh
  obtain ⟨hpre, ⟨⟨⟨⟨⟨⟨hcircs, hmaxW⟩, hC⟩, hZ⟩, hcoset⟩, hlen⟩, hNp⟩⟩ := hsh
  refine
    { hlogBlowup := hbl
      hnumQueries := hqn
      hqueryPow := hqpow
      hadm := hadm
      hmainOk := hmainOk
      hpreH := keyPreprocessedHeightLeB_implies_hpreH hpre hsys
      hcircs := hcircs
      hmaxWidth := hmaxW
      hconstraint := hC
      hzeta := hZ
      hcoset := hcoset
      hrows := Nat.le_refl _
      hrowItem := by
        dsimp only [rowItemBound, BatchBounds.toBounds, ixVmC2p23Bounds,
          qrom64MaxShards, Pinned.MAX_SHARD_CLAIMS, MAX_CLOSURE_PAIRS, ixVmC2p23MaxRowItems]
        decide
      hlen := hlen
      hNp := hNp }

/-- Lightweight `compact-v1` header decoder reading ONLY `(version, active, logDegrees)` off the
front of a compact proof byte stream (exact Lean mirror of `check_compact_log_degree_cap` in
`crates/stark-shrinker/src/compact_codec.rs`). -/
def compactHeaderLogDegrees (numCircuits : Nat) : Wire.Decoder (Array Nat) := do
  let version ← Wire.u8
  Wire.Decoder.ensure (version == Wire.compactVersion)
  let active ← Wire.activeBits numCircuits
  let act := Stark.activeIndices active
  Wire.Decoder.ensure (!act.isEmpty)
  Wire.many Wire.u8 act.length

/-- Header-only `compact-v1` log-degree cap check: decodes `version == 1`, the canonical
`numCircuits`-bit `active` bitmap (rejecting non-zero padding bits and empty bitmaps), and each
active circuit's `log_degree` byte, returning `true` iff every active `log_degree ≤ cap`. -/
def compactHeaderLogDegLeB (cap numCircuits : Nat) (compactBytes : ByteArray) : Bool :=
  match compactHeaderLogDegrees numCircuits compactBytes.data.toList with
  | some (logDegrees, _) => logDegreesLeB cap logDegrees
  | none => false

/-- Key-aware compact proof log-degree cap check (transparent or hiding): decodes the verifying key
to obtain the exact circuit count and runs `compactHeaderLogDegLeB` on `compactBytes`. -/
def compactLogDegLeB (cap : Nat) (zk : Bool) (keyBytes compactBytes : ByteArray) : Bool :=
  if zk then
    match decodeZkKey keyBytes with
    | some k => compactHeaderLogDegLeB cap k.key.circuits.size compactBytes
    | none => false
  else
    match decodeKey keyBytes with
    | some k => compactHeaderLogDegLeB cap k.circuits.size compactBytes
    | none => false

private theorem decBind_some {α β : Type} {p : Wire.Decoder α} {f : α → Wire.Decoder β}
    {bs : List UInt8} {x : β × List UInt8} (h : Wire.Decoder.bind p f bs = some x) :
    ∃ a r, p bs = some (a, r) ∧ f a r = some x := by
  unfold Wire.Decoder.bind at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

private theorem compactProof_header_eq {IP CP : Type} {sh : CompactShape}
    {ip : Wire.Decoder IP} {cp : Wire.Decoder CP}
    {bs : List UInt8} {p : Proof Goldilocks GoldilocksExt3 Digest IP CP} {rest : List UInt8}
    (h : Wire.compactProof sh ip cp bs = some (p, rest)) :
    ∃ r, compactHeaderLogDegrees sh.circuits.size bs = some (p.logDegrees, r) := by
  unfold Wire.compactProof at h
  simp only [Bind.bind, Wire.Decoder.bind, Wire.Decoder.ensure, Pure.pure] at h
  cases h0 : Wire.u8 bs with
  | none => simp [h0] at h
  | some p0 =>
    rcases p0 with ⟨ver, r0⟩
    simp only [h0] at h
    cases hver : (ver == Wire.compactVersion) with
    | false => simp [hver] at h
    | true =>
      simp only [hver, ↓reduceIte] at h
      cases hcap : (sh.capHeight == 0) with
      | false => simp [hcap] at h
      | true =>
        simp only [hcap, ↓reduceIte] at h
        cases hact : Wire.activeBits sh.circuits.size r0 with
        | none => simp [hact] at h
        | some p1 =>
          rcases p1 with ⟨active, r1⟩
          simp only [hact] at h
          cases hne : !(Stark.activeIndices active).isEmpty with
          | false => simp [hne] at h
          | true =>
            simp only [hne, ↓reduceIte] at h
            cases hlds : Wire.many Wire.u8 (Stark.activeIndices active).length r1 with
            | none => simp [hlds] at h
            | some p2 =>
              rcases p2 with ⟨lds, r2⟩
              simp only [hlds] at h
              -- Every remaining decoder step preserves `logDegrees := lds` in the returned `Proof`.
              have hld : p.logDegrees = lds := by
                split at h; swap; cases h
                split at h; swap; cases h
                split at h; swap; cases h
                split at h; swap; cases h
                split at h; swap; cases h
                split at h; swap; cases h
                split at h; swap; cases h
                split at h <;> (
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  obtain ⟨_, _, _, h⟩ := decBind_some h
                  simp only [Wire.Decoder.pure, Option.some.injEq, Prod.mk.injEq] at h
                  rw [← h.1])
              rw [hld]
              refine ⟨r2, ?_⟩
              unfold compactHeaderLogDegrees
              simp only [Bind.bind, Wire.Decoder.bind, Wire.Decoder.ensure,
                h0, hver, ↓reduceIte, hact, hne, hlds]

/-- **Exact parity between header-only `compactHeaderLogDegLeB` and full `decodeCompactWith`**:
whenever a compact proof decodes to `p` (transparent `v6` or hiding `v6-zk`), the O(numCircuits)
header-only check `compactHeaderLogDegLeB cap sh.circuits.size bytes` returns the exact same
boolean as `logDegreesLeB cap p.logDegrees`. -/
theorem compactHeaderLogDegLeB_eq_of_decodeCompactWith {IP CP : Type} {sh : CompactShape}
    {ip : Wire.Decoder IP} {cp : Wire.Decoder CP}
    {encIP : IP → List UInt8} {encCP : CP → List UInt8}
    {bytes : ByteArray} {p : Proof Goldilocks GoldilocksExt3 Digest IP CP}
    (h : Wire.decodeCompactWith sh ip cp encIP encCP bytes = some p) (cap : Nat) :
    compactHeaderLogDegLeB cap sh.circuits.size bytes = logDegreesLeB cap p.logDegrees := by
  unfold Wire.decodeCompactWith at h
  cases hrun : Wire.Decoder.run (Wire.compactProof sh ip cp) bytes with
  | none => simp [hrun] at h
  | some p' =>
    simp only [hrun] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      unfold Wire.Decoder.run Wire.Decoder.runList at hrun
      cases hcp : Wire.compactProof sh ip cp bytes.data.toList with
      | none => simp [hcp] at hrun
      | some res =>
        rcases res with ⟨p'', rest⟩
        cases rest with
        | nil =>
          simp only [hcp, Option.some.injEq] at hrun
          subst hrun
          obtain ⟨r, hhdr⟩ := compactProof_header_eq hcp
          simp only [compactHeaderLogDegLeB, hhdr]
        | cons _ _ => simp [hcp] at hrun
    · cases h

theorem Key.compactShape_circuits_size (k : Key) :
    k.compactShape.circuits.size = k.circuits.size := by
  simp [Key.compactShape]

theorem ZkKey.compactShape_circuits_size (k : ZkKey) :
    k.compactShape.circuits.size = k.key.circuits.size := by
  simp [ZkKey.compactShape]

theorem compactLogDegLeB_transparent_eq {cap : Nat} {keyBytes compactBytes : ByteArray}
    {k : Key} {p : Wire.ShardProof}
    (hk : decodeKey keyBytes = some k)
    (hp : decodeCompactV6 k.compactShape compactBytes = some p) :
    compactLogDegLeB cap false keyBytes compactBytes = logDegreesLeB cap p.logDegrees := by
  unfold compactLogDegLeB
  simp only [Bool.false_eq_true, ↓reduceIte, hk]
  rw [← Key.compactShape_circuits_size k]
  exact compactHeaderLogDegLeB_eq_of_decodeCompactWith hp cap

theorem compactLogDegLeB_zk_eq {cap : Nat} {keyBytes compactBytes : ByteArray}
    {k : ZkKey} {p : ZkShardProof}
    (hk : decodeZkKey keyBytes = some k)
    (hp : decodeCompactV6Zk k.compactShape compactBytes = some p) :
    compactLogDegLeB cap true keyBytes compactBytes = logDegreesLeB cap p.logDegrees := by
  unfold compactLogDegLeB
  simp only [↓reduceIte, hk]
  rw [← ZkKey.compactShape_circuits_size k]
  exact compactHeaderLogDegLeB_eq_of_decodeCompactWith hp cap

/-! ## 3. Fail-Closed `LogDeg23` Runtime Verifier Wrappers -/

/-- **Fail-closed pinned batch verifier for a statement with explicit log-degree cap `cap`**:
enforces `batchKeyPreprocessedHeightLeB cap vkBytes` (`∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ cap`)
and `batchLogDegLeB cap proofBytes` before running `Pinned.verifyBatchBytesPinnedWith`. -/
def verifyBatchBytesPinnedWithLogDegCap (cap : Nat)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  batchKeyPreprocessedHeightLeB cap vkBytes &&
    batchLogDegLeB cap proofBytes &&
    Pinned.verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes

/-- **Fail-closed pinned batch verifier with explicit log-degree cap `cap`**:
enforces `batchKeyPreprocessedHeightLeB cap vkBytes` (`∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ cap`)
and `batchLogDegLeB cap proofBytes` before running `Pinned.verifyBatchBytesPinned`. -/
def verifyBatchBytesPinnedLogDegCap (cap : Nat)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  batchKeyPreprocessedHeightLeB cap vkBytes &&
    batchLogDegLeB cap proofBytes &&
    Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes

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

/-- **Fail-closed outer compact verifier with explicit log-degree cap `cap` (non-strict)**. -/
def outerAcceptsLogDegCap (cap : Nat) (zk : Bool) (profile : String)
    (key claims proof : ByteArray) : Bool :=
  compactLogDegLeB cap zk key proof &&
    OuterCompact.outerAccepts zk profile key claims proof

/-- **Fail-closed strict outer compact verifier with explicit log-degree cap `cap`**
(`rejectInactivePreprocessed := true`). -/
def outerAcceptsStrictLogDegCap (cap : Nat) (zk : Bool) (profile : String)
    (key claims proof : ByteArray) : Bool :=
  compactLogDegLeB cap zk key proof &&
    OuterCompact.outerAcceptsStrict zk profile key claims proof

/-- **Fail-closed `log_degree ≤ 23` outer compact verifier** (uniform cap `23`; for per-preset
`64.0`-bit outer QROM enforcement matching `GoldilocksExt3QromCompact`, prefer
`outerAcceptsQrom64`). -/
def outerAcceptsLogDeg23 (zk : Bool) (profile : String)
    (key claims proof : ByteArray) : Bool :=
  outerAcceptsLogDegCap qrom64MaxLogDegree zk profile key claims proof

/-- **Fail-closed `log_degree ≤ 23` strict outer compact verifier** (`rejectInactivePreprocessed := true`;
for per-preset `64.0`-bit outer QROM enforcement matching `GoldilocksExt3QromCompact`, prefer
`outerAcceptsStrictQrom64`). -/
def outerAcceptsStrictLogDeg23 (zk : Bool) (profile : String)
    (key claims proof : ByteArray) : Bool :=
  outerAcceptsStrictLogDegCap qrom64MaxLogDegree zk profile key claims proof

/-- **Fail-closed per-preset `64.0`-bit PQ outer compact verifier**: enforces the exact per-preset
active trace log-degree cap `outerCompact64MaxLogDegree zk profile` (`balanced`: `22`/`21`,
`fast`: `24`/`23`, `compact`: `19`/`18`) before running `OuterCompact.outerAccepts`. -/
def outerAcceptsQrom64 (zk : Bool) (profile : String)
    (key claims proof : ByteArray) : Bool :=
  match outerCompact64MaxLogDegree zk profile with
  | some cap => outerAcceptsLogDegCap cap zk profile key claims proof
  | none => false

/-- **Fail-closed per-preset `64.0`-bit PQ strict outer compact verifier**
(`rejectInactivePreprocessed := true`): enforces the exact per-preset active trace log-degree cap
`outerCompact64MaxLogDegree zk profile` (`balanced`: `22`/`21`, `fast`: `24`/`23`,
`compact`: `19`/`18`) before running `OuterCompact.outerAcceptsStrict`. -/
def outerAcceptsStrictQrom64 (zk : Bool) (profile : String)
    (key claims proof : ByteArray) : Bool :=
  match outerCompact64MaxLogDegree zk profile with
  | some cap => outerAcceptsStrictLogDegCap cap zk profile key claims proof
  | none => false

/-! ## 4. Soundness Bridge Theorems (`verifyBatchBytesPinnedLogDeg23` & `outerAcceptsStrictLogDeg23`) -/

/-- **Soundness bridge for `verifyBatchBytesPinnedWithLogDeg23`**: acceptance implies BOTH
`Pinned.verifyBatchBytesPinnedWith` AND `CertiFri.Qrom.BatchLogDegLE 23 pb` on the unique decoded
pinned batch `pb` (plus `≤ 23` on every header and shard-proof log-degree). -/
theorem verifyBatchBytesPinnedWithLogDeg23_sound
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWithLogDeg23 vkBytes claimsBytes messagesBytes proofBytes = true) :
    Pinned.verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes = true ∧
      ∃ key sys pb,
        decodeKey vkBytes = some key ∧
        key.toPinnedSystem = some sys ∧
        decodeBatchPinned proofBytes = some pb ∧
        BatchLogDegLE 23 pb ∧
        (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ 23) ∧
        (∀ p ∈ pb.batch.proofs, ∀ k ∈ p.logDegrees, k ≤ 23) := by
  unfold verifyBatchBytesPinnedWithLogDeg23 verifyBatchBytesPinnedWithLogDegCap
    qrom64MaxLogDegree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_hshB, _hbudB⟩, ⟨_hpreB, hdegB⟩, hver⟩ := h
  refine ⟨hver, ?_⟩
  obtain ⟨key, hk, -, -, hvp⟩ := Pinned.verifyBatchBytesPinnedWith_eq_true hver
  obtain ⟨-, -, key', sys, -, -, pb, hk', -, hsys, -, -, -, hdec, -⟩ :=
    Profile.verifyBytesPinned_eq_true hvp
  rw [hk] at hk'
  cases hk'
  obtain ⟨pb', hdec', hdeg, hhdr, hpr⟩ := batchLogDegLeB_spec hdegB
  rw [hdec] at hdec'
  cases hdec'
  exact ⟨key, sys, pb, hk, hsys, hdec, hdeg, hhdr, hpr⟩

/-- **Soundness bridge for `verifyBatchBytesPinnedLogDeg23`**: acceptance implies BOTH
`Pinned.verifyBatchBytesPinned` AND `CertiFri.Qrom.BatchLogDegLE 23 pb` on the decoded pinned
batch `pb` (directly discharging the `BatchLogDegLE 23` hypothesis of CertiFRI's `64.0`-bit QROM
theorems). -/
theorem verifyBatchBytesPinnedLogDeg23_sound
    {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true) :
    Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true ∧
      ∃ key sys pb,
        decodeKey vkBytes = some key ∧
        key.toPinnedSystem = some sys ∧
        decodeBatchPinned proofBytes = some pb ∧
        BatchLogDegLE 23 pb ∧
        (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ 23) ∧
        (∀ p ∈ pb.batch.proofs, ∀ k ∈ p.logDegrees, k ≤ 23) :=
  verifyBatchBytesPinnedWithLogDeg23_sound h

/-- **Preprocessed-height (`hpreH`) bridge for `verifyBatchBytesPinnedWithLogDeg23`**: acceptance
directly implies BOTH `∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23` AND the exact `hpreH`
hypothesis shape consumed by `Ix.Cert.Security.SecurityAudit` (`InnerV6ShapeBounds.hpreH` /
`Ep1V6ShapeBounds.hpreH`):
`∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23`. -/
theorem verifyBatchBytesPinnedWithLogDeg23_hpreH
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest}
    (h : verifyBatchBytesPinnedWithLogDeg23 vkBytes claimsBytes messagesBytes proofBytes = true)
    (hk : decodeKey vkBytes = some key)
    (hsys : key.toPinnedSystem = some sys) :
    (∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23) ∧
      (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) := by
  unfold verifyBatchBytesPinnedWithLogDeg23 verifyBatchBytesPinnedWithLogDegCap
    qrom64MaxLogDegree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_, _⟩, ⟨hpreB, -⟩, -⟩ := h
  obtain ⟨key', hk', hraw⟩ := batchKeyPreprocessedHeightLeB_spec hpreB
  rw [hk] at hk'
  cases hk'
  exact ⟨hraw, batchKeyPreprocessedHeightLeB_implies_hpreH hpreB hk hsys⟩

/-- **Preprocessed-height (`hpreH`) bridge for `verifyBatchBytesPinnedLogDeg23`**: acceptance
directly implies BOTH `∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23` AND the exact `hpreH`
hypothesis shape consumed by `Ix.Cert.Security.SecurityAudit`:
`∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23`. -/
theorem verifyBatchBytesPinnedLogDeg23_hpreH
    {vkBytes claimsBytes proofBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest}
    (h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true)
    (hk : decodeKey vkBytes = some key)
    (hsys : key.toPinnedSystem = some sys) :
    (∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23) ∧
      (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) :=
  verifyBatchBytesPinnedWithLogDeg23_hpreH h hk hsys

/-- **Combined soundness + `hpreH` bridge for `verifyBatchBytesPinnedLogDeg23`**: acceptance
simultaneously yields `Pinned.verifyBatchBytesPinned`, `BatchLogDegLE 23 pb`, the raw key bound
`∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23`, and `SecurityAudit`'s exact `hpreH` shape
`∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23`. -/
theorem verifyBatchBytesPinnedLogDeg23_sound_hpreH
    {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true) :
    Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true ∧
      ∃ key sys pb,
        decodeKey vkBytes = some key ∧
        key.toPinnedSystem = some sys ∧
        decodeBatchPinned proofBytes = some pb ∧
        BatchLogDegLE 23 pb ∧
        (∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23) ∧
        (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
        (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ 23) ∧
        (∀ p ∈ pb.batch.proofs, ∀ k ∈ p.logDegrees, k ≤ 23) := by
  obtain ⟨hver, key, sys, pb, hk, hsys, hdec, hdeg, hhdr, hpr⟩ :=
    verifyBatchBytesPinnedLogDeg23_sound h
  obtain ⟨hraw, hpreH⟩ := verifyBatchBytesPinnedLogDeg23_hpreH h hk hsys
  exact ⟨hver, key, sys, pb, hk, hsys, hdec, hdeg, hraw, hpreH, hhdr, hpr⟩

/-- **Full `IxVmC2p23_4096ShShape` soundness bridge (`IX-21`) for
`verifyBatchBytesPinnedWithLogDeg23`**: acceptance directly discharges EVERY hypothesis required by
`ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond` — `Pinned.keyOk`, `IxVmC2p23_4096ShShape`,
`BatchLogDegLE 23`, `shards ≤ 4096`, `Admissible.rowBudgetOk` at `ixVmC2p23Bounds`, and
`preprocessedHeight ≤ 2^23`. -/
theorem verifyBatchBytesPinnedWithLogDeg23_ixVmC2p23_sound
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWithLogDeg23 vkBytes claimsBytes messagesBytes proofBytes = true) :
    Pinned.verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes = true ∧
      ∃ key sys pb,
        decodeKey vkBytes = some key ∧
        Pinned.keyOk key = true ∧
        key.toPinnedSystem = some sys ∧
        decodeBatchPinned proofBytes = some pb ∧
        IxVmC2p23_4096ShShape sys (ixVmC2p23Bounds key) ∧
        BatchLogDegLE 23 pb ∧
        pb.batch.preamble.headers.size ≤ qrom64MaxShards ∧
        pb.batch.proofs.size ≤ qrom64MaxShards ∧
        Admissible.rowBudgetOk sys (ixVmC2p23Bounds key) pb.batch.preamble = true ∧
        (∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23) := by
  have h' := h
  unfold verifyBatchBytesPinnedWithLogDeg23 at h'
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨hshB, hbudB⟩, _⟩ := h'
  obtain ⟨hver, key, sys, pb, hk, hsys, hdec, hdeg, _, _⟩ :=
    verifyBatchBytesPinnedWithLogDeg23_sound h
  obtain ⟨hraw, _⟩ := verifyBatchBytesPinnedWithLogDeg23_hpreH h hk hsys
  obtain ⟨key', hk', hkeyOk, _, _⟩ := Pinned.verifyBatchBytesPinnedWith_eq_true hver
  rw [hk] at hk'; cases hk'
  unfold batchKeyIxVmC2p23ShapeOkB at hshB
  rw [hk] at hshB
  have hshape : IxVmC2p23_4096ShShape sys (ixVmC2p23Bounds key) :=
    keyIxVmC2p23ShapeOkB_implies_shape hkeyOk hsys hshB
  unfold batchIxVmC2p23RowBudgetOkB at hbudB
  simp only [hk, hdec, hsys, pinnedBatchShardsLeB, Bool.and_eq_true, decide_eq_true_eq] at hbudB
  exact ⟨hver, key, sys, pb, hk, hkeyOk, hsys, hdec, hshape, hdeg,
    hbudB.1.1, hbudB.1.2, hbudB.2, hraw⟩

/-- **Full `IxVmC2p23_4096ShShape` soundness bridge (`IX-21`) for `verifyBatchBytesPinnedLogDeg23`**. -/
theorem verifyBatchBytesPinnedLogDeg23_ixVmC2p23_sound
    {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true) :
    Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true ∧
      ∃ key sys pb,
        decodeKey vkBytes = some key ∧
        Pinned.keyOk key = true ∧
        key.toPinnedSystem = some sys ∧
        decodeBatchPinned proofBytes = some pb ∧
        IxVmC2p23_4096ShShape sys (ixVmC2p23Bounds key) ∧
        BatchLogDegLE 23 pb ∧
        pb.batch.preamble.headers.size ≤ qrom64MaxShards ∧
        pb.batch.proofs.size ≤ qrom64MaxShards ∧
        Admissible.rowBudgetOk sys (ixVmC2p23Bounds key) pb.batch.preamble = true ∧
        (∀ c ∈ key.circuits, c.preprocessedHeight ≤ 2 ^ 23) :=
  verifyBatchBytesPinnedWithLogDeg23_ixVmC2p23_sound h

private theorem verifyCompactSingleBytes_eq_true {P : Profile}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true) :
    P.zk = false ∧ P.stage1Pinning = false ∧
      ∃ key sys claims p,
        decodeKey vkBytes = some key ∧
        key.toSystem = some sys ∧
        sys.fri = P.fri ∧
        Wire.decodeClaims claimsBytes = some claims ∧
        decodeCompactV6 key.compactShape compactBytes = some p ∧
        P.singleCheck key sys claims p = true ∧
        P.statementAdmitted sys claims #[] = true := by
  unfold Profile.verifyCompactSingleBytes at h
  cases hzk : P.zk <;> cases hpin : P.stage1Pinning <;>
    simp only [hzk, hpin, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, rfl, ?_⟩
  cases hk : decodeKey vkBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk] at h
    cases hs : key.toSystem with
    | none => simp [hs] at h
    | some sys =>
      simp only [hs] at h
      by_cases hfri : sys.fri = P.fri
      · simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hc : Wire.decodeClaims claimsBytes with
        | none => simp [hc] at h
        | some claims =>
          cases hp : decodeCompactV6 key.compactShape compactBytes with
          | none => simp [hc, hp] at h
          | some p =>
            simp only [hc, hp, Bool.and_eq_true] at h
            exact ⟨key, sys, claims, p, rfl, hs, hfri, rfl, hp, h.1, h.2⟩
      · simp only [hfri, ne_eq, not_false_eq_true, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-- **Soundness bridge for `outerAcceptsStrictLogDegCap` (arbitrary `cap`, `zk`)**: acceptance
implies BOTH `OuterCompact.outerAcceptsStrict` AND `compactLogDegLeB cap zk key proof = true`. -/
theorem outerAcceptsStrictLogDegCap_sound {cap : Nat} {zk : Bool} {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictLogDegCap cap zk profile key claims proof = true) :
    OuterCompact.outerAcceptsStrict zk profile key claims proof = true ∧
      compactLogDegLeB cap zk key proof = true := by
  unfold outerAcceptsStrictLogDegCap at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.2, h.1⟩

/-- **Transparent soundness bridge for `outerAcceptsStrictLogDegCap`**: acceptance implies BOTH
`OuterCompact.outerAcceptsStrict false` AND that the decoded compact proof `p` satisfies
`∀ d ∈ p.logDegrees, d ≤ cap` as well as `BatchLogDegLE cap ⟨Wire.oneShardBatch cs p, #[]⟩`. -/
theorem outerAcceptsStrictLogDegCap_transparent_sound {cap : Nat} {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictLogDegCap cap false profile key claims proof = true) :
    OuterCompact.outerAcceptsStrict false profile key claims proof = true ∧
      ∃ P k sys cs p,
        OuterCompact.outerProfileStrict false profile = some P ∧
        decodeKey key = some k ∧
        k.toSystem = some sys ∧
        Wire.decodeClaims claims = some cs ∧
        decodeCompactV6 k.compactShape proof = some p ∧
        P.verifyCompactSingleBytes key claims proof = true ∧
        (∀ d ∈ p.logDegrees, d ≤ cap) ∧
        BatchLogDegLE cap ⟨Wire.oneShardBatch cs p, #[]⟩ := by
  obtain ⟨hstrict, hcap⟩ := outerAcceptsStrictLogDegCap_sound h
  refine ⟨hstrict, ?_⟩
  have hstrict' := hstrict
  unfold OuterCompact.outerAcceptsStrict at hstrict'
  cases hP : OuterCompact.outerProfileStrict false profile with
  | none => simp [hP] at hstrict'
  | some P =>
    simp only [hP, Bool.false_eq_true, ↓reduceIte] at hstrict'
    obtain ⟨-, -, k, sys, cs, p, hk, hsys, -, hcs, hp, -, -⟩ :=
      verifyCompactSingleBytes_eq_true hstrict'
    have hlog : logDegreesLeB cap p.logDegrees = true := by
      rwa [compactLogDegLeB_transparent_eq hk hp] at hcap
    have hmem : ∀ d ∈ p.logDegrees, d ≤ cap := (logDegreesLeB_iff cap p.logDegrees).mp hlog
    have hbatch : BatchLogDegLE cap ⟨Wire.oneShardBatch cs p, #[]⟩ := by
      intro hdr hhdr pos _
      simp only [Wire.oneShardBatch, Array.mem_singleton] at hhdr
      subst hhdr
      exact logDegreesLeB_getD_le hlog pos
    exact ⟨P, k, sys, cs, p, rfl, hk, hsys, hcs, hp, hstrict', hmem, hbatch⟩

/-- **Hiding (`--stark-128-zk`) soundness bridge for `outerAcceptsStrictLogDegCap`**: acceptance
implies BOTH `OuterCompact.outerAcceptsStrict true` AND that the decoded hiding compact proof `p`
satisfies `∀ d ∈ p.logDegrees, d ≤ cap` and `∀ pos < (activeIndices p.active).length,
p.logDegrees.getD pos 0 ≤ cap`. -/
theorem outerAcceptsStrictLogDegCap_zk_sound {cap : Nat} {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictLogDegCap cap true profile key claims proof = true) :
    OuterCompact.outerAcceptsStrict true profile key claims proof = true ∧
      ∃ P k p,
        OuterCompact.outerProfileStrict true profile = some P ∧
        decodeZkKey key = some k ∧
        decodeCompactV6Zk k.compactShape proof = some p ∧
        Wire.zkSingleWireOk p = true ∧
        P.verifyCompactZkBytes key claims proof = true ∧
        (∀ d ∈ p.logDegrees, d ≤ cap) ∧
        (∀ pos < (Stark.activeIndices p.active).length, p.logDegrees.getD pos 0 ≤ cap) := by
  obtain ⟨hstrict, hcap⟩ := outerAcceptsStrictLogDegCap_sound h
  refine ⟨hstrict, ?_⟩
  have hstrict' := hstrict
  unfold OuterCompact.outerAcceptsStrict at hstrict'
  cases hP : OuterCompact.outerProfileStrict true profile with
  | none => simp [hP] at hstrict'
  | some P =>
    simp only [hP, ↓reduceIte] at hstrict'
    obtain ⟨k, proofBytes, hk, hcomp, -⟩ :=
      CertiFri.P3.CompactZkTransfer.Profile.verifyCompactZkBytesOf_eq_true hstrict'
    unfold Wire.compactZkToSingleBytes at hcomp
    cases hp : decodeCompactV6Zk k.compactShape proof with
    | none => simp [hp] at hcomp
    | some p =>
      simp only [hp] at hcomp
      cases hw : Wire.zkSingleWireOk p with
      | false => simp [hw] at hcomp
      | true =>
        have hlog : logDegreesLeB cap p.logDegrees = true := by
          rwa [compactLogDegLeB_zk_eq hk hp] at hcap
        exact ⟨P, k, p, rfl, hk, hp, hw, hstrict',
          (logDegreesLeB_iff cap p.logDegrees).mp hlog,
          fun pos _ => logDegreesLeB_getD_le hlog pos⟩

/-- **Soundness bridge for `outerAcceptsStrictLogDeg23` (arbitrary `zk`)**: acceptance implies BOTH
`OuterCompact.outerAcceptsStrict` AND `compactLogDegLeB 23 zk key proof = true`. -/
theorem outerAcceptsStrictLogDeg23_sound {zk : Bool} {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictLogDeg23 zk profile key claims proof = true) :
    OuterCompact.outerAcceptsStrict zk profile key claims proof = true ∧
      compactLogDegLeB 23 zk key proof = true :=
  outerAcceptsStrictLogDegCap_sound h

/-- **Transparent soundness bridge for `outerAcceptsStrictLogDeg23`**: acceptance implies BOTH
`OuterCompact.outerAcceptsStrict false` AND that the decoded compact proof `p` satisfies
`∀ d ∈ p.logDegrees, d ≤ 23` as well as `BatchLogDegLE 23 ⟨Wire.oneShardBatch cs p, #[]⟩`
(and every active log-degree of `Wire.compactSingleOf k.compactShape claims proof` is `≤ 23`). -/
theorem outerAcceptsStrictLogDeg23_transparent_sound {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictLogDeg23 false profile key claims proof = true) :
    OuterCompact.outerAcceptsStrict false profile key claims proof = true ∧
      ∃ P k sys cs p,
        OuterCompact.outerProfileStrict false profile = some P ∧
        decodeKey key = some k ∧
        k.toSystem = some sys ∧
        Wire.decodeClaims claims = some cs ∧
        decodeCompactV6 k.compactShape proof = some p ∧
        P.verifyCompactSingleBytes key claims proof = true ∧
        (∀ d ∈ p.logDegrees, d ≤ 23) ∧
        BatchLogDegLE 23 ⟨Wire.oneShardBatch cs p, #[]⟩ :=
  outerAcceptsStrictLogDegCap_transparent_sound h

/-- **Hiding (`--stark-128-zk`) soundness bridge for `outerAcceptsStrictLogDeg23`**: acceptance
implies BOTH `OuterCompact.outerAcceptsStrict true` AND that the decoded hiding compact proof `p`
satisfies `∀ d ∈ p.logDegrees, d ≤ 23` and `∀ pos < (activeIndices p.active).length,
p.logDegrees.getD pos 0 ≤ 23`. -/
theorem outerAcceptsStrictLogDeg23_zk_sound {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictLogDeg23 true profile key claims proof = true) :
    OuterCompact.outerAcceptsStrict true profile key claims proof = true ∧
      ∃ P k p,
        OuterCompact.outerProfileStrict true profile = some P ∧
        decodeZkKey key = some k ∧
        decodeCompactV6Zk k.compactShape proof = some p ∧
        Wire.zkSingleWireOk p = true ∧
        P.verifyCompactZkBytes key claims proof = true ∧
        (∀ d ∈ p.logDegrees, d ≤ 23) ∧
        (∀ pos < (Stark.activeIndices p.active).length, p.logDegrees.getD pos 0 ≤ 23) :=
  outerAcceptsStrictLogDegCap_zk_sound h

/-- **Per-preset `64.0`-bit PQ outer compact soundness bridge (arbitrary `zk`)**: acceptance by
`outerAcceptsStrictQrom64` implies `outerCompact64MaxLogDegree zk profile = some cap`,
`OuterCompact.outerAcceptsStrict`, AND `compactLogDegLeB cap zk key proof = true`. -/
theorem outerAcceptsStrictQrom64_sound {zk : Bool} {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictQrom64 zk profile key claims proof = true) :
    ∃ cap, outerCompact64MaxLogDegree zk profile = some cap ∧
      OuterCompact.outerAcceptsStrict zk profile key claims proof = true ∧
      compactLogDegLeB cap zk key proof = true := by
  unfold outerAcceptsStrictQrom64 at h
  cases hcap : outerCompact64MaxLogDegree zk profile with
  | none => simp [hcap] at h
  | some cap =>
    simp only [hcap] at h
    obtain ⟨hstrict, hle⟩ := outerAcceptsStrictLogDegCap_sound h
    exact ⟨cap, rfl, hstrict, hle⟩

/-- **Per-preset `64.0`-bit PQ transparent outer compact soundness bridge**: acceptance by
`outerAcceptsStrictQrom64 false profile` discharges the exact per-preset active log-degree cap
(`balanced ≤ 22`, `fast ≤ 24`, `compact ≤ 19`). -/
theorem outerAcceptsStrictQrom64_transparent_sound {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictQrom64 false profile key claims proof = true) :
    ∃ cap P k sys cs p,
      outerCompact64MaxLogDegree false profile = some cap ∧
      outerCompact64MaxLogDegreeOfFri false P.fri = some cap ∧
      OuterCompact.outerProfileStrict false profile = some P ∧
      OuterCompact.outerAcceptsStrict false profile key claims proof = true ∧
      decodeKey key = some k ∧
      k.toSystem = some sys ∧
      Wire.decodeClaims claims = some cs ∧
      decodeCompactV6 k.compactShape proof = some p ∧
      P.verifyCompactSingleBytes key claims proof = true ∧
      (∀ d ∈ p.logDegrees, d ≤ cap) ∧
      BatchLogDegLE cap ⟨Wire.oneShardBatch cs p, #[]⟩ := by
  unfold outerAcceptsStrictQrom64 at h
  cases hcap : outerCompact64MaxLogDegree false profile with
  | none => simp [hcap] at h
  | some cap =>
    simp only [hcap] at h
    obtain ⟨hstrict, P, k, sys, cs, p, hP, hk, hsys, hcs, hp, hv, hmem, hbatch⟩ :=
      outerAcceptsStrictLogDegCap_transparent_sound h
    exact ⟨cap, P, k, sys, cs, p, rfl,
      (outerCompact64MaxLogDegreeOfFri_eq_of_outerProfileStrict hP).trans hcap,
      hP, hstrict, hk, hsys, hcs, hp, hv, hmem, hbatch⟩

/-- **Per-preset `64.0`-bit PQ hiding (`--stark-128-zk`) outer compact soundness bridge**: acceptance
by `outerAcceptsStrictQrom64 true profile` discharges the exact per-preset active log-degree cap
(`balanced ≤ 21`, `fast ≤ 23`, `compact ≤ 18`). -/
theorem outerAcceptsStrictQrom64_zk_sound {profile : String}
    {key claims proof : ByteArray}
    (h : outerAcceptsStrictQrom64 true profile key claims proof = true) :
    ∃ cap P k p,
      outerCompact64MaxLogDegree true profile = some cap ∧
      outerCompact64MaxLogDegreeOfFri true P.fri = some cap ∧
      OuterCompact.outerProfileStrict true profile = some P ∧
      OuterCompact.outerAcceptsStrict true profile key claims proof = true ∧
      decodeZkKey key = some k ∧
      decodeCompactV6Zk k.compactShape proof = some p ∧
      Wire.zkSingleWireOk p = true ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      (∀ d ∈ p.logDegrees, d ≤ cap) ∧
      (∀ pos < (Stark.activeIndices p.active).length, p.logDegrees.getD pos 0 ≤ cap) := by
  unfold outerAcceptsStrictQrom64 at h
  cases hcap : outerCompact64MaxLogDegree true profile with
  | none => simp [hcap] at h
  | some cap =>
    simp only [hcap] at h
    obtain ⟨hstrict, P, k, p, hP, hk, hp, hw, hv, hmem, hpos⟩ :=
      outerAcceptsStrictLogDegCap_zk_sound h
    exact ⟨cap, P, k, p, rfl,
      (outerCompact64MaxLogDegreeOfFri_eq_of_outerProfileStrict hP).trans hcap,
      hP, hstrict, hk, hp, hw, hv, hmem, hpos⟩

/-! ## 5. Direct `64.0`-Bit Post-Quantum Standard-QRO Bridge (Unconditional on Gated Verifier)

Replacing `batchPinnedPrunedSpongeAccepts` with the `pinnedBatchLogDegLeB 23`-gated verifier
`batchPinnedPrunedSpongeAcceptsLogDeg23` eliminates the external `BatchLogDegLE 23` side condition
from the adversary's forgery event completely: any attempt accepted by the gated verifier
automatically satisfies `BatchLogDegLE 23`. -/

section Qrom64Bridge

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- Ideal-sponge pinned batch verifier gated by `pinnedBatchLogDegLeB 23`: rejects any batch
whose active trace log-degree exceeds `23` before invoking `batchPinnedPrunedSpongeAccepts`. -/
noncomputable def batchPinnedPrunedSpongeAcceptsLogDeg23
    (s₀ : Digest) (sys : System Goldilocks Digest) (multiArity : Bool)
    (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
      fslots slots width x)
    (a : PAttemptPruned Goldilocks GoldilocksExt3 Digest) : Bool :=
  pinnedBatchLogDegLeB qrom64MaxLogDegree a &&
    batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity f a

theorem batchPinnedPrunedSpongeAcceptsLogDeg23_spec
    {s₀ : Digest} {sys : System Goldilocks Digest} {multiArity : Bool}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
      fslots slots width x}
    {a : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys multiArity f a = true) :
    batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity f a = true ∧
      BatchLogDegLE 23 a := by
  unfold batchPinnedPrunedSpongeAcceptsLogDeg23 qrom64MaxLogDegree at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.2, (pinnedBatchLogDegLeB_spec h.1).1⟩

/-- **Unconditional `64.0`-bit concrete-bridge standard-QRO soundness for `ixvm-2p23` (4,096 shards)
with the runtime `LogDeg23` verifier gate** — ZERO external `BatchLogDegLE 23` assumption on the
adversary's attempt! -/
theorem ixVm2p23_4096sh_logDeg23_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  classical
  have hsum :
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) := by
    apply Finset.sum_le_sum
    intro H _
    apply measProb_mono
    rintro a ⟨hacc, hcov, hnowit⟩
    obtain ⟨hacc', hdeg⟩ := batchPinnedPrunedSpongeAcceptsLogDeg23_spec hacc
    exact ⟨hacc', hcov, hdeg, hnowit⟩
  have hnonneg :
      (0 : ℝ) ≤ 1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hsum hnonneg).trans
    (ixVm2p23_4096sh_stdQro64_uncond s₀ sys B hshape hfslots hslots hcommit hquery hwidth
      hAdvU hψ0 hQ hNv attempt)

/-- **Unconditional `64.0`-bit pre-adversary honest classical keygen standard-QRO soundness for
`ixvm-2p23` (4,096 shards) with the runtime `LogDeg23` verifier gate** binding
`BatchStatementHoldsBase starkModel sys T B` — ZERO external `BatchLogDegLE 23` assumption on the
adversary's attempt! -/
theorem ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hbal : balanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  have hsum :
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    apply Finset.sum_le_sum
    intro H _
    apply measProb_mono
    rintro a ⟨hacc, hcov, hst, hnowit⟩
    obtain ⟨hacc', hdeg⟩ := batchPinnedPrunedSpongeAcceptsLogDeg23_spec hacc
    exact ⟨hacc', hcov, hdeg, hst, hnowit⟩
  have hnonneg :
      (0 : ℝ) ≤ 1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hsum hnonneg).trans
    (ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond s₀ sys T B hshape hbal hT
      hfslots hslots hcommit hquery hwidth hAdvU hψ0 hQ hNv attempt)

/-- **Unconditional `64.0`-bit keyed field-plain-base QROM soundness for compiled `IxVM-C`
(`IxVmC2p23_4096ShShape`, `Pinned.keyOk key = true`, 4,096 shards) with the runtime `LogDeg23`
verifier gate (`IX-21`)** — binding `BatchStatementHoldsFieldPlainBase starkModel sys T
Goldilocks.toZMod B` with ZERO external `BatchLogDegLE 23`, ZERO `balanceKeyOk`, and ZERO
`statementOk`! -/
theorem ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedKeygen.FixedTrace Goldilocks) (B : BatchBounds)
    (hkey : Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
            (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  have hsum :
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) := by
    apply Finset.sum_le_sum
    intro H _
    apply measProb_mono
    rintro a ⟨hacc, hcov, hnowit⟩
    obtain ⟨hacc', hdeg⟩ := batchPinnedPrunedSpongeAcceptsLogDeg23_spec hacc
    exact ⟨hacc', hcov, hdeg, hnowit⟩
  have hnonneg :
      (0 : ℝ) ≤ 1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hsum hnonneg).trans
    (ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond s₀ key sys T B hkey hsys hshape hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)

/-- **Unconditional `64.0`-bit concrete-bridge standard-QRO soundness for transparent Endpoint 1
`ep1-v6-hop4` with the runtime `LogDeg23` verifier gate** — ZERO external `BatchLogDegLE 23`
assumption on the adversary's attempt! -/
theorem ep1V6Hop4_logDeg23_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  classical
  have hsum :
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) := by
    apply Finset.sum_le_sum
    intro H _
    apply measProb_mono
    rintro a ⟨hacc, hcov, hnowit⟩
    obtain ⟨hacc', hdeg⟩ := batchPinnedPrunedSpongeAcceptsLogDeg23_spec hacc
    exact ⟨hacc', hcov, hdeg, hnowit⟩
  have hnonneg :
      (0 : ℝ) ≤ 1 / (Fintype.card
        (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hsum hnonneg).trans
    (ep1V6Hop4_stdQro64_uncond s₀ sys B hshape hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)

end Qrom64Bridge

/-! ## 6. Positive & Negative Boundary Controls (`≤ 23` Accepted, `24` Rejected Fail-Closed) -/

/-- Positive boundary control: active log-degrees `[0, 12, 23]` pass `logDegreesLeB 23`. -/
theorem posControl_logDegreesLeB_23 :
    logDegreesLeB qrom64MaxLogDegree #[0, 12, 23] = true := by decide

/-- Negative boundary control: active log-degree `24` fails `logDegreesLeB 23`. -/
theorem negControl_logDegreesLeB_24 :
    logDegreesLeB qrom64MaxLogDegree #[23, 24] = false := by decide

private theorem decoder_lawfulMonad : LawfulMonad Wire.Decoder :=
  LawfulMonad.mk' Wire.Decoder
    (id_map := fun x => by
      funext bs
      change (match x bs with | some (a, r) => some (a, r) | none => none) = x bs
      cases x bs <;> rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun x f g => by
      funext bs
      change (match (match x bs with | some (a, r) => f a r | none => none) with
        | some (b, r') => g b r' | none => none) =
        (match x bs with | some (a, r) => (f a >>= g) r | none => none)
      cases x bs with
      | none => rfl
      | some p => rfl)

private theorem activeBits_three_5 (tail : List UInt8) :
    Wire.activeBits 3 (0x05 :: tail) = some (#[true, false, true], tail) := by
  let _ : LawfulMonad Wire.Decoder := decoder_lawfulMonad
  have hr : (Array.range ((3 + 7) / 8)).toList = [0] := by decide
  have hbyte : Wire.activeByte (min 8 (3 - 8 * 0)) (0x05 :: tail) =
      some (#[true, false, true], tail) := by
    unfold Wire.activeByte Wire.u8 Wire.uLE
    simp only [Bind.bind, Pure.pure, Wire.Decoder.bind, Wire.Decoder.pure, Wire.Decoder.ensure,
      Wire.uLEAux]
    have hlt : decide ((0x05 : UInt8).toNat + 256 * 0 < 2 ^ min 8 (3 - 8 * 0)) = true := by decide
    rw [hlt]
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
    apply Array.toList_inj.mp
    simp only [Array.toList_map, Array.toList_range]
    decide
  unfold Wire.activeBits
  rw [Array.mapM_eq_mapM_toList, hr]
  simp only [Functor.map, List.mapM, List.mapM.loop, Bind.bind, Pure.pure,
    Wire.Decoder.bind, Wire.Decoder.pure, hbyte, List.reverse_cons, List.reverse_nil,
    List.nil_append, Function.comp_apply, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, Array.empty_append]

/-- Positive boundary control: compact-v1 header with 2 active circuits at log-degrees `[16, 23]`
passes `compactHeaderLogDegLeB 23 3`. -/
theorem posControl_compactHeaderLogDegLeB_23 :
    compactHeaderLogDegLeB qrom64MaxLogDegree 3 ⟨#[1, 0x05, 16, 23]⟩ = true := by
  have hact := activeBits_three_5 [16, 23]
  have hver : ((1 : UInt8).toNat + 256 * 0 == Wire.compactVersion) = true := by decide
  unfold compactHeaderLogDegLeB compactHeaderLogDegrees qrom64MaxLogDegree
  simp only [Bind.bind, Wire.Decoder.bind, Wire.Decoder.ensure, Wire.u8, Wire.uLE, Wire.uLEAux,
    hver, ↓reduceIte, hact]
  decide

/-- Negative boundary control: compact-v1 header with an active circuit at log-degree `24` fails
`compactHeaderLogDegLeB 23 3` fail-closed. -/
theorem negControl_compactHeaderLogDegLeB_24 :
    compactHeaderLogDegLeB qrom64MaxLogDegree 3 ⟨#[1, 0x05, 23, 24]⟩ = false := by
  have hact := activeBits_three_5 [23, 24]
  have hver : ((1 : UInt8).toNat + 256 * 0 == Wire.compactVersion) = true := by decide
  unfold compactHeaderLogDegLeB compactHeaderLogDegrees qrom64MaxLogDegree
  simp only [Bind.bind, Wire.Decoder.bind, Wire.Decoder.ensure, Wire.u8, Wire.uLE, Wire.uLEAux,
    hver, ↓reduceIte, hact]
  decide

/-- Negative control: empty proof bytes fail `batchLogDegLeB 23` fail-closed. -/
theorem negControl_batchLogDegLeB_empty :
    batchLogDegLeB qrom64MaxLogDegree ByteArray.empty = false := rfl

/-- Negative control: empty key bytes fail `batchKeyPreprocessedHeightLeB 23` fail-closed. -/
theorem negControl_batchKeyPreprocessedHeightLeB_empty :
    batchKeyPreprocessedHeightLeB qrom64MaxLogDegree ByteArray.empty = false := rfl

/-- Negative control: any pinned key containing a circuit (active or inactive) with
`preprocessedHeight > 2 ^ 23` is rejected fail-closed by `verifyBatchBytesPinnedLogDeg23`. -/
theorem negControl_verifyBatchBytesPinnedLogDeg23_rejects_preH_gt2p23
    {vkBytes claimsBytes proofBytes : ByteArray} {key : Key} {c : KeyCircuit}
    (hk : decodeKey vkBytes = some key)
    (hc : c ∈ key.circuits) (hgt : 2 ^ 23 < c.preprocessedHeight) :
    verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = false := by
  cases h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨-, key', _, _, hk', -, -, -, hraw, -, -, -⟩ :=
      verifyBatchBytesPinnedLogDeg23_sound_hpreH h
    rw [hk] at hk'
    cases hk'
    have hle := hraw c hc
    omega

/-- Negative control (`IX-21`): any pinned batch proof exceeding the `4096`-shard cap
(`qrom64MaxShards`) is rejected fail-closed by `verifyBatchBytesPinnedLogDeg23`. -/
theorem negControl_verifyBatchBytesPinnedLogDeg23_rejects_shards_gt4096
    {vkBytes claimsBytes proofBytes : ByteArray} {pb : PinnedBatch}
    (hdec : decodeBatchPinned proofBytes = some pb)
    (hgt : qrom64MaxShards < pb.batch.preamble.headers.size) :
    verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = false := by
  cases h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨-, _, _, pb', -, -, -, hdec', -, -, hsh, -, -, -⟩ :=
      verifyBatchBytesPinnedLogDeg23_ixVmC2p23_sound h
    rw [hdec] at hdec'
    cases hdec'
    omega

/-- Negative control: any pinned batch proof whose header contains a log-degree `> 23` is rejected
fail-closed by `verifyBatchBytesPinnedLogDeg23`. -/
theorem negControl_verifyBatchBytesPinnedLogDeg23_rejects_gt23
    {vkBytes claimsBytes proofBytes : ByteArray} {pb : PinnedBatch}
    {hdr : Stark.ShardHeader Goldilocks Digest} {k : Nat}
    (hdec : decodeBatchPinned proofBytes = some pb)
    (hhdr : hdr ∈ pb.batch.preamble.headers)
    (hk : k ∈ hdr.logDegrees) (hgt : 23 < k) :
    verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = false := by
  cases h : verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨-, _, _, pb', -, -, hdec', -, hbound, -⟩ :=
      verifyBatchBytesPinnedLogDeg23_sound h
    rw [hdec] at hdec'
    cases hdec'
    have hle := hbound hdr hhdr k hk
    omega

/-- Negative control: any transparent compact outer proof containing an active log-degree `> 23`
is rejected fail-closed by `outerAcceptsStrictLogDeg23`. -/
theorem negControl_outerAcceptsStrictLogDeg23_rejects_gt23
    {profile : String} {key claims proof : ByteArray} {k : Key} {p : Wire.ShardProof} {d : Nat}
    (hk : decodeKey key = some k)
    (hp : decodeCompactV6 k.compactShape proof = some p)
    (hd : d ∈ p.logDegrees) (hgt : 23 < d) :
    outerAcceptsStrictLogDeg23 false profile key claims proof = false := by
  cases h : outerAcceptsStrictLogDeg23 false profile key claims proof with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨-, _, k', _, _, p', -, hk', -, -, hp', -, hbound, -⟩ :=
      outerAcceptsStrictLogDeg23_transparent_sound h
    rw [hk] at hk'
    cases hk'
    rw [hp] at hp'
    cases hp'
    have hle := hbound d hd
    omega

/-- Per-preset cap table sanity check: exact caps for all 6 `(zk, preset)` combinations. -/
theorem posControl_outerCompact64MaxLogDegree_all6 :
    outerCompact64MaxLogDegree false "balanced" = some 22 ∧
    outerCompact64MaxLogDegree false "fast" = some 24 ∧
    outerCompact64MaxLogDegree false "compact" = some 19 ∧
    outerCompact64MaxLogDegree true "balanced" = some 21 ∧
    outerCompact64MaxLogDegree true "fast" = some 23 ∧
    outerCompact64MaxLogDegree true "compact" = some 18 ∧
    outerCompact64MaxLogDegreeOfFri false FriParams.compact400KBBalanced = some 22 ∧
    outerCompact64MaxLogDegreeOfFri false FriParams.compact400KBFast = some 24 ∧
    outerCompact64MaxLogDegreeOfFri false FriParams.ultraCompact400KBZk = some 19 ∧
    outerCompact64MaxLogDegreeOfFri true FriParams.compact400KBBalanced = some 21 ∧
    outerCompact64MaxLogDegreeOfFri true FriParams.compact400KBFast = some 23 ∧
    outerCompact64MaxLogDegreeOfFri true FriParams.ultraCompact400KBZk = some 18 := by
  decide

/-- Negative control: any transparent compact outer proof exceeding the per-preset `64.0`-bit cap
(`balanced > 22`, `fast > 24`, `compact > 19` — in particular `d = 23` on `"balanced"` or
`"compact"`) is rejected fail-closed by `outerAcceptsStrictQrom64 false`. -/
theorem negControl_outerAcceptsStrictQrom64_transparent_rejects_over_cap
    {profile : String} {cap : Nat} {key claims proof : ByteArray} {k : Key} {p : Wire.ShardProof}
    {d : Nat}
    (hcap : outerCompact64MaxLogDegree false profile = some cap)
    (hk : decodeKey key = some k)
    (hp : decodeCompactV6 k.compactShape proof = some p)
    (hd : d ∈ p.logDegrees) (hgt : cap < d) :
    outerAcceptsStrictQrom64 false profile key claims proof = false := by
  cases h : outerAcceptsStrictQrom64 false profile key claims proof with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨cap', _, k', _, _, p', hcap', -, -, -, hk', -, -, hp', -, hbound, -⟩ :=
      outerAcceptsStrictQrom64_transparent_sound h
    rw [hcap] at hcap'; cases hcap'
    rw [hk] at hk'; cases hk'
    rw [hp] at hp'; cases hp'
    have hle := hbound d hd
    omega

/-- Negative control: any hiding (`--stark-128-zk`) compact outer proof exceeding the per-preset
`64.0`-bit cap (`balanced > 21`, `fast > 23`, `compact > 18` — in particular `d = 22` on
`"balanced"` or `d = 19` on `"compact"`) is rejected fail-closed by `outerAcceptsStrictQrom64 true`. -/
theorem negControl_outerAcceptsStrictQrom64_zk_rejects_over_cap
    {profile : String} {cap : Nat} {key claims proof : ByteArray} {k : ZkKey} {p : ZkShardProof}
    {d : Nat}
    (hcap : outerCompact64MaxLogDegree true profile = some cap)
    (hk : decodeZkKey key = some k)
    (hp : decodeCompactV6Zk k.compactShape proof = some p)
    (hd : d ∈ p.logDegrees) (hgt : cap < d) :
    outerAcceptsStrictQrom64 true profile key claims proof = false := by
  cases h : outerAcceptsStrictQrom64 true profile key claims proof with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨cap', _, k', p', hcap', -, -, -, hk', hp', -, -, hbound, -⟩ :=
      outerAcceptsStrictQrom64_zk_sound h
    rw [hcap] at hcap'; cases hcap'
    rw [hk] at hk'; cases hk'
    rw [hp] at hp'; cases hp'
    have hle := hbound d hd
    omega

/-! ## 7. Machine-Checked Axiom Audit (`#guard_msgs #print axioms`) -/

section AxiomAudit

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB_implies_BatchLogDegLE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB_implies_BatchLogDegLE

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.compactHeaderLogDegLeB_eq_of_decodeCompactWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.compactHeaderLogDegLeB_eq_of_decodeCompactWith

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedWithLogDeg23_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedWithLogDeg23_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedWithLogDeg23_hpreH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedWithLogDeg23_hpreH

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_hpreH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_hpreH

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound_hpreH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound_hpreH

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_ixVmC2p23_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_ixVmC2p23_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.negControl_verifyBatchBytesPinnedLogDeg23_rejects_preH_gt2p23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.negControl_verifyBatchBytesPinnedLogDeg23_rejects_preH_gt2p23

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.negControl_verifyBatchBytesPinnedLogDeg23_rejects_shards_gt4096' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.negControl_verifyBatchBytesPinnedLogDeg23_rejects_shards_gt4096

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictLogDeg23_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictLogDeg23_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictLogDeg23_transparent_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictLogDeg23_transparent_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictLogDeg23_zk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictLogDeg23_zk_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_stdQro64_uncond

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.ep1V6Hop4_logDeg23_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.ep1V6Hop4_logDeg23_stdQro64_uncond

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.negControl_verifyBatchBytesPinnedLogDeg23_rejects_gt23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.negControl_verifyBatchBytesPinnedLogDeg23_rejects_gt23

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.negControl_outerAcceptsStrictLogDeg23_rejects_gt23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.negControl_outerAcceptsStrictLogDeg23_rejects_gt23

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64_transparent_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64_transparent_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64_zk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64_zk_sound

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.negControl_outerAcceptsStrictQrom64_transparent_rejects_over_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.negControl_outerAcceptsStrictQrom64_transparent_rejects_over_cap

/-- info: 'Ix.Cert.MultiStark.BatchLogDeg23.negControl_outerAcceptsStrictQrom64_zk_rejects_over_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.MultiStark.BatchLogDeg23.negControl_outerAcceptsStrictQrom64_zk_rejects_over_cap

end AxiomAudit

end Ix.Cert.MultiStark.BatchLogDeg23
