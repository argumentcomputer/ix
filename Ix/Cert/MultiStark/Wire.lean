import Ix.Cert.MultiStark.Types
import Ix.Cert.MultiStark.LookupsPlain
import Cryptix.CertiFRI.P3.DomainSep
import Cryptix.CertiFRI.P3.Wire

/-! # Multi-STARK Binary Wire Decoders (`Ix.Cert.MultiStark.Wire`)

Exact, Mathlib-free binary decoders matching Protocol `v6` (`Fp^3`, `FriBatching::Tensor`):
1. `StarkSystem.fromBytes` — full parity with `crates/stark-key/src/lib.rs` (v6 dense format)
   for keys without stage-1 pinning:
   - strict key layout `proto_ver == 7`, `ext_deg == 3`, `fri_batching == 1`, exact EOF;
   - the eighth header parameter, the stage-1 pinning flag, is `0` (`rawKeyFlagWord`); keys with
     the flag set are verified by `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`;
   - canonical `ConstSmall`/`ConstBig` field encodings (rejecting `ConstBig ≤ 0xFFFF` and `≥ p`);
   - preprocessed width/height consistency and power-of-two height;
   - `1 ≤ lookupGroupSize ≤ MAX_LOOKUP_GROUP` (`8`);
   - topological node order and `u32`-bounded per-node degree recomputation;
   - column and public-input index bounds;
   - `lookupPrefixLen` coverage of all lookup roots;
   - compiler-context enforcement (`checkCompilerContexts`: no `Public`, row selectors, or
     `Stage2` in the lookup prefix; no `Stage2` reachable from `zeros` constraint roots);
   - re-derived combined `maxConstraintDegree` matching serialized metadata and blowup budget;
   - canonical BLAKE3 `derive_key("multi-stark/v6/vk")` `vk_digest` recomputation and check;
   - canonical preprocessed commitment / ranked index trailer validation;
   - proof-of-work ceiling (`≤ 32` bits).
2. `BatchProof.fromBytes` — `multi-stark/src/{prover.rs,batch.rs}` (bincode v2 `LittleEndian + Fixint`,
   strict canonical Goldilocks `< p`, 3-limb `GoldilocksExt3`, strict `bool`/`Option` tag checks, exact EOF).
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-- Maximum proof-of-work bits permitted in either FRI grinding phase
(`crates/stark-key/src/security.rs`, `Aiur.maxProofOfWorkBits`). -/
def MAX_PROOF_OF_WORK_BITS : Nat := 32

/-- Maximum per-node degree multiple matching `recompute_degrees`'s `u32` arithmetic
(`crates/stark-key/src/lib.rs`). -/
def MAX_NODE_DEGREE : Nat := 0xFFFFFFFF

/-- Offset of the stage-1 pinning flag in a dense `v6` key: the protocol version, the extension
degree and the batching tag (`u16` each), the 32-byte `vk_digest`, then seven `u16` parameters. -/
def KEY_FLAG_OFFSET : Nat := 52

/-- The eighth header parameter of a dense `v6` key, the stage-1 pinning flag, read as a
little-endian `u16` at `KEY_FLAG_OFFSET`; `none` for a key too short to have one. -/
def rawKeyFlagWord (bytes : ByteArray) : Option Nat :=
  match bytes.data.toList.drop KEY_FLAG_OFFSET with
  | b0 :: b1 :: _ => some (b0.toNat + 256 * b1.toNat)
  | _ => none

/-- Simple immutable byte-slice cursor. -/
private structure Cursor where
  bytes : ByteArray
  pos : Nat
  deriving Inhabited

private abbrev DecodeM := StateT Cursor (Except String)

private def readU8 : DecodeM UInt8 := do
  let c ← get
  if h : c.pos < c.bytes.size then
    set { c with pos := c.pos + 1 }
    pure c.bytes[c.pos]
  else
    throw s!"eof: need 1 byte at offset {c.pos}"

private def readBool : DecodeM Bool := do
  match ← readU8 with
  | 0 => pure false
  | 1 => pure true
  | b => throw s!"invalid bool byte {b}"

private def readU16LE : DecodeM Nat := do
  let b0 ← readU8
  let b1 ← readU8
  pure (b0.toNat + (b1.toNat <<< 8))

private def readU32LE : DecodeM Nat := do
  let b0 ← readU8
  let b1 ← readU8
  let b2 ← readU8
  let b3 ← readU8
  pure (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))

private def readU64LE : DecodeM UInt64 := do
  let lo ← readU32LE
  let hi ← readU32LE
  pure (UInt64.ofNat (lo + (hi <<< 32)))

private def readLen : DecodeM Nat := do
  let n ← readU64LE
  pure n.toNat

private def readBytes (n : Nat) : DecodeM ByteArray := do
  let c ← get
  if c.pos + n ≤ c.bytes.size then
    set { c with pos := c.pos + n }
    pure (c.bytes.extract c.pos (c.pos + n))
  else
    throw s!"eof: need {n} bytes at offset {c.pos}"

private def readDigest : DecodeM D := do
  let bs ← readBytes 32
  match Digest.ofBytes? bs with
  | some d => pure d
  | none => throw "internal error: 32-byte digest decode failed"

private def readCanonicalF : DecodeM F := do
  let w ← readU64LE
  match Goldilocks.ofCanonical? w with
  | some x => pure x
  | none => throw s!"non-canonical Goldilocks element {w}"

private def readEF : DecodeM EF := do
  let c0 ← readCanonicalF
  let c1 ← readCanonicalF
  let c2 ← readCanonicalF
  pure ⟨c0, c1, c2⟩

private def readArray (n : Nat) (f : DecodeM α) : DecodeM (Array α) := do
  let c ← get
  if n > c.bytes.size - c.pos then
    throw s!"length {n} exceeds remaining {c.bytes.size - c.pos} bytes at offset {c.pos}"
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (← f)
  pure out

private def readVec (f : DecodeM α) : DecodeM (Array α) := do
  let n ← readLen
  readArray n f

private def readOption (f : DecodeM α) : DecodeM (Option α) := do
  match ← readU8 with
  | 0 => pure none
  | 1 => some <$> f
  | b => throw s!"invalid option tag {b}"

private def ensureEOF : DecodeM Unit := do
  let c ← get
  unless c.pos == c.bytes.size do
    throw s!"trailing bytes: {c.bytes.size - c.pos} unread at offset {c.pos}"

/-! ## 1. Canonical Degree Recomputation, Blowup Budget, & `vk_digest` -/

private def pushU16LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  buf.push ((n >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 8) &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 16) &&& 0xFF).toUInt8
  buf.push ((n >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf n) (n >>> 32)

/-- Recompute per-node degree multiples in topological node order
(`crates/stark-key/src/lib.rs`, `recompute_degrees`), rejecting out-of-order child
references and `u32` degree overflow (`> MAX_NODE_DEGREE`). -/
def recomputeDegrees? (nodes : Array GraphNode) : Except String (Array Nat) := do
  let mut degrees : Array Nat := Array.mkEmpty nodes.size
  for idx in [0:nodes.size] do
    let some node := nodes[idx]? | throw "internal error: node index out of bounds"
    let d ← match node with
      | .const _ | .publicInput _ | .isTransition => pure 0
      | .var _ _ _ | .isFirstRow | .isLastRow => pure 1
      | .add a b | .sub a b =>
        match degrees[a]?, degrees[b]? with
        | some da, some db => pure (max da db)
        | _, _ => throw s!"vk: node child out of topological order ({a}, {b}) at node {idx}"
      | .mul a b =>
        match degrees[a]?, degrees[b]? with
        | some da, some db =>
          let sum := da + db
          if sum > MAX_NODE_DEGREE then
            throw s!"vk: constraint node degree overflow at node {idx}"
          pure sum
        | _, _ => throw s!"vk: node child out of topological order ({a}, {b}) at node {idx}"
      | .neg a =>
        match degrees[a]? with
        | some da => pure da
        | none => throw s!"vk: node child out of topological order ({a}) at node {idx}"
    degrees := degrees.push d
  pure degrees

/-- Total degree sweep used by `computeVkDigest` (agrees with `recomputeDegrees?` on every
topological, overflow-free circuit). -/
def sweepDegreesTotal (nodes : Array GraphNode) : Array Nat := Id.run do
  let mut degrees : Array Nat := Array.mkEmpty nodes.size
  for node in nodes do
    let d := match node with
      | .const _ | .publicInput _ | .isTransition => 0
      | .var _ _ _ | .isFirstRow | .isLastRow => 1
      | .add a b | .sub a b => max (degrees.getD a 0) (degrees.getD b 0)
      | .mul a b => min (degrees.getD a 0 + degrees.getD b 0) (MAX_NODE_DEGREE + 1)
      | .neg a => degrees.getD a 0
    degrees := degrees.push d
  return degrees

/-- Maximum degree multiple over user constraint roots (`zeros`). -/
def userMaxDegreeFrom (degrees : Array Nat) (zeros : Array Nat) : Nat :=
  zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0

/-- Analytically derive the maximum degree multiple over grouped LogUp constraints
(`multi-stark/src/lookup.rs`, `logup_max_degree`; `crates/stark-key/src/lib.rs:496-518`). -/
def deriveLookupDegree (degrees : Array Nat) (lookups : Array CompiledLookup)
    (groupSize : Nat) : Nat := Id.run do
  let k := max 1 groupSize
  let numGroups := (lookups.size + k - 1) / k
  let mut lookupDeg := 1
  for g in [0:numGroups] do
    let start := g * k
    let stop := min (start + k) lookups.size
    let mut mDegs : Array Nat := Array.mkEmpty (stop - start)
    let mut sum := 0
    for j in [start:stop] do
      if let some l := lookups[j]? then
        let md := l.args.foldl (fun acc n => max acc (degrees.getD n 0)) 0
        sum := sum + md
        mDegs := mDegs.push md
    lookupDeg := max lookupDeg (sum + 1)
    for offset in [0:(stop - start)] do
      if let some l := lookups[start + offset]? then
        let md := mDegs.getD offset 0
        let multTerm := degrees.getD l.multiplicity 0 + (sum - md)
        lookupDeg := max lookupDeg multTerm
  return lookupDeg

/-- Whether `c.quotientDegree ≤ 2 ^ logBlowup` (the PCS blowup degree budget enforced by
`multi-stark/src/system.rs`), checked without overflowing bit shifts on arbitrary `logBlowup`. -/
def respectsBlowupBudget (logBlowup : Nat) (c : SysCircuit) : Bool :=
  let n := max c.maxConstraintDegree 2 - 1
  decide (n ≤ 1) || decide (Nat.log2 (n - 1) < logBlowup)

theorem respectsBlowupBudget_iff (logBlowup : Nat) (c : SysCircuit) :
    respectsBlowupBudget logBlowup c = true ↔ c.quotientDegree ≤ 2 ^ logBlowup := by
  unfold respectsBlowupBudget SysCircuit.quotientDegree
  dsimp only
  generalize max c.maxConstraintDegree 2 - 1 = n
  by_cases h1 : n ≤ 1
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte, true_iff]
    exact Nat.one_le_two_pow
  · simp only [h1, decide_false, Bool.false_or, decide_eq_true_eq, ↓reduceIte]
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    constructor
    · intro hlt
      exact Nat.pow_le_pow_right (by decide) hlt
    · intro hle
      by_cases hlt : Nat.log2 (n - 1) + 1 ≤ logBlowup
      · omega
      · have hgt : logBlowup < Nat.log2 (n - 1) + 1 := by omega
        have hpow : 2 ^ logBlowup < 2 ^ (Nat.log2 (n - 1) + 1) :=
          Nat.pow_lt_pow_right (by decide) hgt
        omega

/-- Canonical byte preimage hashed by `multi_stark::system::compute_vk_digest::<Val, ExtVal3>`
(`multi-stark/src/system.rs:426-548`) under `BLAKE3_derive_key("multi-stark/v6/vk")`. -/
def vkDigestPreimage (circuits : Array SysCircuit) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  -- EF::D = 3 (u64 LE), EF::MODULUS = CubicTrinomial (tag = 2, u8)
  buf := pushU64LE buf 3
  buf := buf.push 2
  buf := pushU64LE buf circuits.size
  for c in circuits do
    let degrees := sweepDegreesTotal c.nodes
    let userMaxDeg := userMaxDegreeFrom degrees c.zeros
    buf := pushU64LE buf c.mainWidth
    buf := pushU64LE buf c.preprocessedWidth
    buf := pushU64LE buf c.preprocessedHeight
    buf := pushU64LE buf c.lookups.size
    buf := pushU64LE buf c.stage2Width
    buf := pushU64LE buf LOOKUP_NUM_PUBLICS
    buf := pushU64LE buf c.lookupGroupSize
    buf := pushU64LE buf c.constraintCount
    buf := pushU64LE buf c.maxConstraintDegree
    buf := pushU64LE buf c.lookupPrefixLen
    buf := pushU32LE buf userMaxDeg
    buf := pushU64LE buf c.nodes.size
    for node in c.nodes do
      match node with
      | .const v =>
        buf := Goldilocks.pushBytes (buf.push 0) v
      | .var src off col =>
        let srcTag : UInt8 := match src with
          | .preprocessed => 0
          | .main => 1
          | .stage2 => 2
        let offTag : UInt8 := match off with
          | .current => 0
          | .next => 1
        buf := pushU32LE (((buf.push 1).push srcTag).push offTag) col
      | .publicInput idx =>
        buf := pushU32LE (buf.push 2) idx
      | .isFirstRow => buf := buf.push 3
      | .isLastRow => buf := buf.push 4
      | .isTransition => buf := buf.push 5
      | .add a b => buf := pushU32LE (pushU32LE (buf.push 6) a) b
      | .sub a b => buf := pushU32LE (pushU32LE (buf.push 7) a) b
      | .mul a b => buf := pushU32LE (pushU32LE (buf.push 8) a) b
      | .neg a => buf := pushU32LE (buf.push 9) a
    buf := pushU64LE buf c.zeros.size
    for z in c.zeros do
      buf := pushU32LE buf z
    buf := pushU64LE buf c.lookups.size
    for lk in c.lookups do
      buf := pushU32LE buf lk.multiplicity
      buf := pushU64LE buf lk.args.size
      for a in lk.args do
        buf := pushU32LE buf a
  return buf

/-- Canonical Protocol `v6` (`Fp^3`) verifying-key digest under
`BLAKE3_derive_key("multi-stark/v6/vk")` (`Cryptix.CertiFRI.P3.Blake3Domain.verifyingKey`). -/
def computeVkDigest (circuits : Array SysCircuit) : D :=
  Blake3Domain.verifyingKey.hash (vkDigestPreimage circuits)

/-! ## 2. Circuit & Verifying-Key Structural Validation -/

/-- Capped degree sweep matching `Cryptix.CertiFRI.Stark.Admissible.sweepDeg` /
`StarkKey.sweepDegCapped` / `crates/stark-key/src/lib.rs::check_quotient_fits`,
with true `.isTransition` degree `1`. Capping at `cap` prevents `Nat` blowup on
adversarial DAGs while preserving exact `< cap` decisions. -/
def wireSweepDegCapped (cap dcol dsel : Nat) (nodes : Array GraphNode) : Array Nat := Id.run do
  let mut degs : Array Nat := Array.mkEmpty nodes.size
  for node in nodes do
    let d := match node with
      | .const _ | .publicInput _ => 0
      | .var _ _ _ => min cap dcol
      | .isFirstRow | .isLastRow => min cap dsel
      | .isTransition => min cap 1
      | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
      | .mul a b => min cap (degs.getD a 0 + degs.getD b 0)
      | .neg a => degs.getD a 0
    degs := degs.push d
  return degs

/-- Check `Graph.quotientFits` at trace height `n = 2^k` (`k ∈ 0..=32`):
every zero and every lookup group polynomial fits strictly below `(quotientDegree + 1) * n`. -/
def wireQuotientFitsAt (c : SysCircuit) (k : Nat) : Bool := Id.run do
  let n := 2 ^ k
  let cap := (c.quotientDegree + 1) * n
  let degs := wireSweepDegCapped cap (n - 1) (n - 1) c.nodes
  for z in c.zeros do
    if !(degs.getD z 0 < cap) then
      return false
  let size := max c.lookupGroupSize 1
  let groups := max ((c.lookups.size + (size - 1)) / size) 1
  for g in [0:groups] do
    let start := min (g * size) c.lookups.size
    let stop := min (start + size) c.lookups.size
    let mut argDegs : Array Nat := Array.mkEmpty (stop - start)
    let mut s := 0
    for idx in [start:stop] do
      let l := c.lookups.getD idx { multiplicity := 0, args := #[] }
      let md := l.args.foldl (fun acc a => max acc (degs.getD a 0)) 0
      argDegs := argDegs.push md
      s := min cap (s + md)
    if !(s + (n - 1) < cap) then
      return false
    for off in [0:(stop - start)] do
      let l := c.lookups.getD (start + off) { multiplicity := 0, args := #[] }
      let md := argDegs.getD off 0
      if !(degs.getD l.multiplicity 0 + (s - md) < cap) then
        return false
  return true

/-- `Graph.quotientFits` over all Goldilocks trace heights `2^k` (`k ∈ 0..=32`), matching
`StarkKey.quotientFits`, `OuterCompiled.quotientFitsLoop32`, and
`crates/stark-key/src/lib.rs::check_quotient_fits`. -/
def wireQuotientFits (c : SysCircuit) : Bool :=
  allRange 0 33 (wireQuotientFitsAt c)

private def checkCircuitMeta (logBlowup : Nat) (c : SysCircuit) : Except String Unit := do
  unless c.mainWidth > 0 do
    throw "vk: circuit has main_width == 0 (violates Admissible.mainWidthOk)"
  if c.preprocessedHeight == 0 then
    unless c.preprocessedWidth == 0 do
      throw s!"vk: nonzero preprocessed_width {c.preprocessedWidth} with zero preprocessed_height"
  else
    unless c.preprocessedWidth > 0 do
      throw s!"vk: zero preprocessed_width with nonzero preprocessed_height {c.preprocessedHeight}"
    unless c.preprocessedHeight &&& (c.preprocessedHeight - 1) == 0 do
      throw s!"vk: preprocessed_height {c.preprocessedHeight} is not a power of two"
    unless Nat.log2 c.preprocessedHeight + logBlowup ≤ 32 do
      throw s!"vk: preprocessed_height {c.preprocessedHeight} (log2 {Nat.log2 c.preprocessedHeight}) + log_blowup {logBlowup} exceeds Goldilocks 2-adicity 32"
  unless 1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ MAX_LOOKUP_GROUP do
    throw s!"vk: bad lookup group size {c.lookupGroupSize} (expected 1..={MAX_LOOKUP_GROUP})"
  unless c.lookupPrefixLen ≤ c.nodes.size do
    throw s!"vk: lookup_prefix_len {c.lookupPrefixLen} exceeds node_count {c.nodes.size}"

private def checkCircuitNodeBounds (c : SysCircuit) : Except String Unit := do
  let s2Width := c.stage2Width
  for node in c.nodes do
    match node with
    | .publicInput idx =>
      unless idx < LOOKUP_NUM_PUBLICS do
        throw s!"vk: public index {idx} out of bounds ({LOOKUP_NUM_PUBLICS})"
    | .var src _ col =>
      let width := match src with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2Width
      unless col < width do
        throw s!"vk: {repr src} column index {col} out of bounds ({width})"
    | _ => pure ()

private def checkCircuitZeroDegrees (c : SysCircuit) (degrees : Array Nat) : Except String Nat := do
  let mut userMaxDeg := 0
  for z in c.zeros do
    let some d := degrees[z]?
      | throw s!"vk: zero node id {z} out of bounds ({c.nodes.size})"
    userMaxDeg := max userMaxDeg d
  pure userMaxDeg

/-- Validate every per-circuit invariant enforced by `crates/stark-key/src/lib.rs`
(`decode_circuit`, `check_compiler_contexts`, `check_quotient_fits`) and `multi-stark/src/system.rs`:
positive `mainWidth`, preprocessed width/height consistency & power-of-two height with
`Nat.log2 preprocessedHeight + logBlowup ≤ 32`, lookup group size `1..=8`, topological order +
`u32` degree recomputation, column/public bounds, zero-root bounds, `checkCompilerContexts` (`LookupsPlain` + exact `Admissible.constraintsPlainOk`
requiring every zero root `< plainPrefixLen`, excluding both `Stage2` and `Public` in or before
`zeros`), derived `maxConstraintDegree` equality, PCS blowup degree budget, and `wireQuotientFits`
(with true `.isTransition` degree `1`). -/
def validateSysCircuit (logBlowup : Nat) (c : SysCircuit) : Except String Unit := do
  checkCircuitMeta logBlowup c
  unless checkTopological c.nodes do
    throw "vk: circuit graph is not in topological order"
  let degrees ← recomputeDegrees? c.nodes
  checkCircuitNodeBounds c
  let userMaxDeg ← checkCircuitZeroDegrees c degrees
  checkCompilerContexts c
  let lookupDeg := deriveLookupDegree degrees c.lookups c.lookupGroupSize
  let expectedMaxDeg := max userMaxDeg lookupDeg
  unless expectedMaxDeg == c.maxConstraintDegree do
    throw s!"vk: max_constraint_degree {c.maxConstraintDegree} does not match derived {expectedMaxDeg}"
  unless respectsBlowupBudget logBlowup c do
    throw s!"vk: max_constraint_degree {c.maxConstraintDegree} (quotient degree {c.quotientDegree}) exceeds blowup budget 2^{logBlowup}"
  unless wireQuotientFits c do
    throw s!"vk: circuit constraints or lookups do not fit {c.quotientDegree} quotient chunks (quotientFits failed)"

private def checkPreprocessedTrailer (sys : StarkSystem) : Except String Unit := do
  unless sys.preprocessedIndices.size == sys.circuits.size do
    throw s!"vk: preprocessed_indices length {sys.preprocessedIndices.size} != circuit count {sys.circuits.size}"
  let mut ranked := 0
  let mut maxPrepLog := 0
  for ci in [0:sys.circuits.size] do
    let some c := sys.circuits[ci]? | throw "internal error: circuit index out of bounds"
    let some idxOpt := sys.preprocessedIndices[ci]?
      | throw "internal error: preprocessed index out of bounds"
    let hasPrep := c.preprocessedHeight > 0
    match idxOpt with
    | none =>
      if hasPrep then
        throw s!"vk: circuit {ci} has preprocessed_height {c.preprocessedHeight} but no preprocessed index"
    | some v =>
      if !hasPrep then
        throw s!"vk: circuit {ci} has preprocessed index {v} but zero preprocessed_height"
      unless v == ranked do
        throw s!"vk: preprocessed index {v} is not the circuit's rank {ranked}"
      ranked := ranked + 1
      maxPrepLog := max maxPrepLog (Nat.log2 c.preprocessedHeight)
  match sys.preprocessedCommit, ranked != 0 with
  | some cap, true =>
    unless cap.size > 0 && cap.size &&& (cap.size - 1) == 0 do
      throw s!"vk: preprocessed commitment has {cap.size} roots, not a power of two"
    let maxPrepLdeLog := maxPrepLog + sys.params.logBlowup
    let shift := min sys.params.capHeight maxPrepLdeLog
    unless shift < 32 do
      throw s!"vk: preprocessed cap root count overflow (shift {shift})"
    let expectedRoots := 1 <<< shift
    unless cap.size == expectedRoots do
      throw s!"vk: preprocessed commitment has {cap.size} roots, expected {expectedRoots}"
  | none, false => pure ()
  | some _, false =>
    throw "vk: preprocessed commitment present with no preprocessed circuits"
  | none, true =>
    throw s!"vk: missing preprocessed commitment for {ranked} preprocessed circuits"

/-- Validate every structural invariant of a decoded `StarkSystem` matching
`crates/stark-key/src/lib.rs` (everything enforced by `from_bytes_below_floor`, plus the
blowup budget and compiler-context checks; security-floor checks live in `Preamble.lean`). -/
def validateStarkSystemStructural (sys : StarkSystem) : Except String Unit := do
  unless sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: commit proof of work of {sys.params.commitPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  unless sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: query proof of work of {sys.params.queryPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  sys.circuits.toList.forM (validateSysCircuit sys.params.logBlowup)
  let computed := computeVkDigest sys.circuits
  unless sys.vkDigest == computed do
    throw "vk: vk_digest mismatch: serialized header digest does not match decoded circuits"
  checkPreprocessedTrailer sys

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {r : β} (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem forM_except_ok_forall {α : Type} {f : α → Except String Unit} :
    ∀ {l : List α}, l.forM f = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _, _, hx => nomatch hx
  | hd :: tl, h, x, hx => by
    change (f hd >>= fun _ => tl.forM f) = .ok () at h
    obtain ⟨_, hhd, htl⟩ := except_bind_ok h
    cases hx with
    | head => exact hhd
    | tail _ hmem => exact forM_except_ok_forall htl x hmem

/-- Every circuit accepted by `validateSysCircuit` satisfies `Topological`, `checkLookupsPlain`,
`LookupsPlain`, and `respectsBlowupBudget`. -/
theorem validateSysCircuit_sound {logBlowup : Nat} {c : SysCircuit}
    (h : validateSysCircuit logBlowup c = .ok ()) :
    c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
      c.quotientDegree ≤ 2 ^ logBlowup := by
  unfold validateSysCircuit at h
  obtain ⟨_, _, h1⟩ := except_bind_ok h
  have htopo : checkTopological c.nodes = true := by
    cases ht : checkTopological c.nodes with
    | true => rfl
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h1
      cases h1
  simp only [htopo, ↓reduceIte] at h1
  obtain ⟨degs, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨umd, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, hcc, h5⟩ := except_bind_ok h4
  have hdegEq : (max umd (deriveLookupDegree degs c.lookups c.lookupGroupSize) == c.maxConstraintDegree) = true := by
    cases hd : (max umd (deriveLookupDegree degs c.lookups c.lookupGroupSize) == c.maxConstraintDegree) with
    | true => rfl
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h5
      cases h5
  simp only [hdegEq, ↓reduceIte] at h5
  have hbb : respectsBlowupBudget logBlowup c = true := by
    cases hb : respectsBlowupBudget logBlowup c with
    | true => rfl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h5
      cases h5
  exact ⟨checkTopological_sound htopo,
    checkCompilerContexts_implies_checkLookupsPlain hcc,
    checkCompilerContexts_implies_lookupsPlain hcc,
    (respectsBlowupBudget_iff logBlowup c).mp hbb⟩

/-- Every circuit accepted by `validateSysCircuit` satisfies exact
`Admissible.constraintsPlainOk` (`checkConstraintsPlain c = true`). -/
theorem validateSysCircuit_constraintsPlain {logBlowup : Nat} {c : SysCircuit}
    (h : validateSysCircuit logBlowup c = .ok ()) :
    checkConstraintsPlain c = true := by
  unfold validateSysCircuit at h
  obtain ⟨_, _, h1⟩ := except_bind_ok h
  have htopo : checkTopological c.nodes = true := by
    cases ht : checkTopological c.nodes with
    | true => rfl
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h1
      cases h1
  simp only [htopo, ↓reduceIte] at h1
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, hcc, _⟩ := except_bind_ok h4
  exact checkCompilerContexts_implies_checkConstraintsPlain hcc

/-- Every system accepted by `validateStarkSystemStructural` has a matching canonical `vk_digest`
and every circuit in it satisfies `Topological`, `LookupsPlain`, and the blowup degree budget. -/
theorem validateStarkSystemStructural_sound {sys : StarkSystem}
    (h : validateStarkSystemStructural sys = .ok ()) :
    sys.vkDigest = computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits,
        c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
          c.quotientDegree ≤ 2 ^ sys.params.logBlowup := by
  unfold validateStarkSystemStructural at h
  have hcp : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hc : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hc
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
  simp only [hcp, ↓reduceIte] at h
  have hqp : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hq : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hq
    · simp only [hq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
  simp only [hqp, ↓reduceIte] at h
  obtain ⟨_, hcs, h1⟩ := except_bind_ok h
  have hvk : (sys.vkDigest == computeVkDigest sys.circuits) = true := by
    cases hv : (sys.vkDigest == computeVkDigest sys.circuits) with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h1
      cases h1
  refine ⟨beq_iff_eq.mp hvk, fun c hc => ?_⟩
  have hmem : c ∈ sys.circuits.toList := Array.mem_toList_iff.mpr hc
  exact validateSysCircuit_sound (forM_except_ok_forall hcs c hmem)

/-! ## 3. Verifying-Key (`StarkSystem`) Wire Codec (Protocol `v6` dense format) -/

private def readGraphNode (nodeIdx : Nat) : DecodeM GraphNode := do
  let tag ← readU8
  match tag.toNat with
  | 0 =>
    let v ← readU16LE
    pure (.const (Goldilocks.ofUInt64 (UInt64.ofNat v)))
  | 1 =>
    let raw ← readU64LE
    if raw.toNat ≤ 0xFFFF then
      throw s!"vk: non-canonical ConstBig encoding for {raw}"
    match Goldilocks.ofCanonical? raw with
    | some v => pure (.const v)
    | none => throw s!"vk: non-canonical Goldilocks constant {raw}"
  | 2 =>
    let idx ← readU8
    pure (.publicInput idx.toNat)
  | 3 => pure .isFirstRow
  | 4 => pure .isLastRow
  | 5 => pure .isTransition
  | 6 =>
    let a ← readU16LE
    let b ← readU16LE
    unless a < nodeIdx && b < nodeIdx do
      throw s!"vk: add child out of topological order ({a}, {b}) at node {nodeIdx}"
    pure (.add a b)
  | 7 =>
    let a ← readU16LE
    let b ← readU16LE
    unless a < nodeIdx && b < nodeIdx do
      throw s!"vk: sub child out of topological order ({a}, {b}) at node {nodeIdx}"
    pure (.sub a b)
  | 8 =>
    let a ← readU16LE
    let b ← readU16LE
    unless a < nodeIdx && b < nodeIdx do
      throw s!"vk: mul child out of topological order ({a}, {b}) at node {nodeIdx}"
    pure (.mul a b)
  | 9 =>
    let a ← readU16LE
    unless a < nodeIdx do
      throw s!"vk: neg child out of topological order ({a}) at node {nodeIdx}"
    pure (.neg a)
  | t =>
    if 10 ≤ t && t ≤ 15 then
      let code := t - 10
      let src := match code / 2 with
        | 0 => ColSource.preprocessed
        | 1 => ColSource.main
        | _ => ColSource.stage2
      let off := if code % 2 == 0 then RowOffset.current else RowOffset.next
      let col ← readU16LE
      pure (.var src off col)
    else
      throw s!"unknown GraphNode tag {t}"

private def readSysCircuit : DecodeM SysCircuit := do
  let mainWidth ← readU16LE
  let preprocessedWidth ← readU16LE
  let preprocessedHeight ← readU32LE
  let maxConstraintDegree ← readU16LE
  let lookupGroupSize := (← readU8).toNat
  let nodeCount ← readU16LE
  let lookupPrefixLen ← readU16LE
  unless lookupPrefixLen ≤ nodeCount do
    throw s!"vk: lookup_prefix_len {lookupPrefixLen} exceeds node_count {nodeCount}"
  let mut nodes := Array.mkEmpty nodeCount
  for idx in [0:nodeCount] do
    nodes := nodes.push (← readGraphNode idx)
  let zeroCount ← readU16LE
  let zeros ← readArray zeroCount readU16LE
  let lookupCount ← readU16LE
  let lookups ← readArray lookupCount do
    let multiplicity ← readU16LE
    let argCount ← readU16LE
    let args ← readArray argCount readU16LE
    pure { multiplicity, args }
  pure {
    mainWidth, preprocessedWidth, preprocessedHeight, maxConstraintDegree
    lookupGroupSize, lookupPrefixLen, nodes, zeros, lookups
  }

private def readStarkSystemRaw : DecodeM StarkSystem := do
  let protoVer ← readU16LE
  unless protoVer == 7 do
    throw s!"vk: only key layout 7 (Protocol v6 with the pinning flag) is accepted, got {protoVer}"
  let extDeg ← readU16LE
  unless extDeg == 3 do
    throw s!"vk: only Fp^3 cubic extension (degree 3) is accepted, got {extDeg}"
  let friBatching ← readU16LE
  unless friBatching == 1 do
    throw s!"vk: only FriBatching::Tensor (tag 1) is accepted, got {friBatching}"
  let vkDigest ← readDigest
  let params : StarkParams := {
    logBlowup := ← readU16LE
    capHeight := ← readU16LE
    logFinalPolyLen := ← readU16LE
    maxLogArity := ← readU16LE
    numQueries := ← readU16LE
    commitPowBits := ← readU16LE
    queryPowBits := ← readU16LE
  }
  let stage1Pinning ← readU16LE
  unless stage1Pinning == 0 do
    throw s!"vk: stage-1 pinning flag {stage1Pinning}; only keys without pinning are accepted here"
  let circuitCount ← readU16LE
  let circuits ← readArray circuitCount readSysCircuit
  let preprocessedCommit ← match ← readU8 with
    | 0 => pure none
    | 1 =>
      let capLen ← readU16LE
      let cap ← readArray capLen readDigest
      unless capLen > 0 && capLen &&& (capLen - 1) == 0 do
        throw s!"vk: preprocessed commitment has {capLen} roots, not a power of two"
      pure (some cap)
    | b => throw s!"invalid preprocessed commit flag {b}"
  let preprocessedIndices ← readArray circuitCount do
    let idx ← readU16LE
    pure (if idx == 0xFFFF then none else some idx)
  ensureEOF
  pure ({ vkDigest, params, circuits, preprocessedCommit, preprocessedIndices } : StarkSystem)

/-- Decode a Protocol `v6` Multi-STARK verifying key (`crates/stark-key/src/lib.rs`,
`SystemDeserialize.lean:319-348`), enforcing every structural invariant, compiler context,
derived degree, blowup budget, canonical `vk_digest`, and preprocessed trailer check. -/
def StarkSystem.fromBytes (bytes : ByteArray) : Except String StarkSystem :=
  if rawKeyFlagWord bytes = some 0 then do
    let (sys, _) ← readStarkSystemRaw.run { bytes, pos := 0 }
    validateStarkSystemStructural sys
    pure sys
  else .error "vk: the stage-1 pinning flag is not 0"

/-- A key accepted by `StarkSystem.fromBytes` has the stage-1 pinning flag `0`. -/
theorem StarkSystem.fromBytes_rawKeyFlag {bytes : ByteArray} {sys : StarkSystem}
    (h : StarkSystem.fromBytes bytes = .ok sys) : rawKeyFlagWord bytes = some 0 := by
  unfold StarkSystem.fromBytes at h
  split at h
  · assumption
  · cases h

/-- Soundness of `StarkSystem.fromBytes`: any successfully decoded key has a verified canonical
`vk_digest` and every circuit in it satisfies `Topological`, `checkLookupsPlain`, `LookupsPlain`,
and the PCS blowup degree budget. -/
theorem StarkSystem.fromBytes_sound {bytes : ByteArray} {sys : StarkSystem}
    (h : StarkSystem.fromBytes bytes = .ok sys) :
    sys.vkDigest = computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits,
        c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
          c.quotientDegree ≤ 2 ^ sys.params.logBlowup := by
  unfold StarkSystem.fromBytes at h
  split at h
  case isFalse => cases h
  obtain ⟨⟨s, _⟩, _, h1⟩ := except_bind_ok h
  obtain ⟨_, hv, h2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  subst h2
  exact validateStarkSystemStructural_sound hv

/-- Serialize a `StarkSystem` in the Protocol `v6` dense verifying-key wire format, key layout `7`
(`crates/stark-key/src/lib.rs`, `to_bytes`). -/
def StarkSystem.toBytes (sys : StarkSystem) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 7
  buf := pushU16LE buf 3
  buf := pushU16LE buf 1
  buf := buf ++ sys.vkDigest.toBytes
  buf := pushU16LE buf sys.params.logBlowup
  buf := pushU16LE buf sys.params.capHeight
  buf := pushU16LE buf sys.params.logFinalPolyLen
  buf := pushU16LE buf sys.params.maxLogArity
  buf := pushU16LE buf sys.params.numQueries
  buf := pushU16LE buf sys.params.commitPowBits
  buf := pushU16LE buf sys.params.queryPowBits
  buf := pushU16LE buf 0
  buf := pushU16LE buf sys.circuits.size
  for c in sys.circuits do
    buf := pushU16LE buf c.mainWidth
    buf := pushU16LE buf c.preprocessedWidth
    buf := pushU32LE buf c.preprocessedHeight
    buf := pushU16LE buf c.maxConstraintDegree
    buf := buf.push c.lookupGroupSize.toUInt8
    buf := pushU16LE buf c.nodes.size
    buf := pushU16LE buf c.lookupPrefixLen
    for node in c.nodes do
      match node with
      | .const v =>
        if v.toNat ≤ 0xFFFF then
          buf := pushU16LE (buf.push 0) v.toNat
        else
          buf := Goldilocks.pushBytes (buf.push 1) v
      | .publicInput idx =>
        buf := (buf.push 2).push idx.toUInt8
      | .isFirstRow => buf := buf.push 3
      | .isLastRow => buf := buf.push 4
      | .isTransition => buf := buf.push 5
      | .add a b => buf := pushU16LE (pushU16LE (buf.push 6) a) b
      | .sub a b => buf := pushU16LE (pushU16LE (buf.push 7) a) b
      | .mul a b => buf := pushU16LE (pushU16LE (buf.push 8) a) b
      | .neg a => buf := pushU16LE (buf.push 9) a
      | .var src off col =>
        let srcCode : Nat := match src with
          | .preprocessed => 0
          | .main => 1
          | .stage2 => 2
        let offCode : Nat := match off with
          | .current => 0
          | .next => 1
        buf := pushU16LE (buf.push (10 + 2 * srcCode + offCode).toUInt8) col
    buf := pushU16LE buf c.zeros.size
    for z in c.zeros do
      buf := pushU16LE buf z
    buf := pushU16LE buf c.lookups.size
    for lk in c.lookups do
      buf := pushU16LE buf lk.multiplicity
      buf := pushU16LE buf lk.args.size
      for a in lk.args do
        buf := pushU16LE buf a
  match sys.preprocessedCommit with
  | none => buf := buf.push 0
  | some cap =>
    buf := pushU16LE (buf.push 1) cap.size
    for d in cap do
      buf := buf ++ d.toBytes
  for idxOpt in sys.preprocessedIndices do
    match idxOpt with
    | none => buf := pushU16LE buf 0xFFFF
    | some idx => buf := pushU16LE buf idx
  return buf

/-! ## 4. `BatchProof` Decoder (bincode v2 `LittleEndian + Fixint`) -/

private def readMerkleCap : DecodeM (Array D) :=
  readVec readDigest

private def readPrunedPaths : DecodeM (PrunedPaths D) := do
  let siblingHashes ← readVec readDigest
  pure { siblingHashes }

private def readOpenedRound : DecodeM OpenedRound :=
  readVec (readVec (readVec readEF))

private def readBatchOpening : DecodeM (BatchOpening F (PrunedPaths D)) := do
  let openedValues ← readVec (readVec (readVec readCanonicalF))
  let openingProof ← readPrunedPaths
  pure { openedValues, openingProof }

private def readCommitPhaseStep : DecodeM (CommitPhaseStep EF (PrunedPaths D)) := do
  let logArity := (← readU8).toNat
  let siblingValues ← readVec (readVec readEF)
  let openingProof ← readPrunedPaths
  pure { logArity, siblingValues, openingProof }

private def readFriProof : DecodeM (FriProof F EF D (PrunedPaths D) (PrunedPaths D)) := do
  -- Bincode layout of `p3_fri::TwoAdicFriPcsProof` / `FriProof` (mirrors `ProofDeserialize.lean`):
  -- commit_phase_commits : Vec<MerkleCap> (for cap_height = 0 each cap has length 1)
  let commitCaps ← readVec readMerkleCap
  let mut commitPhaseCommits := Array.mkEmpty commitCaps.size
  for cap in commitCaps do
    unless cap.size == 1 do
      throw s!"expected cap length 1 in FRI commit phase, got {cap.size}"
    let some root := cap[0]? | throw "internal error: empty FRI commit cap"
    commitPhaseCommits := commitPhaseCommits.push root
  let commitPowWitnesses ← readVec readCanonicalF
  let inputOpenings ← readVec readBatchOpening
  let commitPhaseOpenings ← readVec readCommitPhaseStep
  let finalPoly ← readVec readEF
  let queryPowWitness ← readCanonicalF
  pure {
    commitPhaseCommits
    commitPowWitnesses
    inputOpenings
    commitPhaseOpenings
    finalPoly
    queryPowWitness
  }

/-- The opened values of the fixed traces: absent, or present with at least one matrix. A present
round of no matrices would be a second encoding of the absent one; multi-stark's verifier rejects
it (`None` exactly when the key has no fixed traces), and so does CertiFRI's decoder
(`Wire.preprocessedRound`). -/
private def readPreprocessedRound : DecodeM (Option OpenedRound) := do
  match ← readOption readOpenedRound with
  | some r => if r.isEmpty then throw "proof: empty fixed-trace openings" else pure (some r)
  | none => pure none

private def readShardProof : DecodeM ShardProof := do
  let active ← readVec readBool
  let stage1Trace ← readMerkleCap
  let stage2Trace ← readMerkleCap
  let quotientChunks ← readMerkleCap
  let commitments : ShardCommitments := { stage1Trace, stage2Trace, quotientChunks }
  let intermediateAccumulators ← readVec readEF
  let logDegrees := (← readVec readU8).map UInt8.toNat
  let openingProof ← readFriProof
  let quotientOpenedValues ← readOpenedRound
  let preprocessedOpenedValues ← readPreprocessedRound
  let stage1OpenedValues ← readOpenedRound
  let stage2OpenedValues ← readOpenedRound
  pure {
    active, commitments, intermediateAccumulators, logDegrees, openingProof
    quotientOpenedValues, preprocessedOpenedValues, stage1OpenedValues, stage2OpenedValues
  }

private def readShardHeader : DecodeM ShardHeader := do
  let active ← readVec readBool
  let stage1Trace ← readMerkleCap
  let logDegrees := (← readVec readU8).map UInt8.toNat
  let claims ← readVec (readVec readCanonicalF)
  pure { active, stage1Trace, logDegrees, claims }

private def readBatchMessage : DecodeM BatchMessage := do
  let args ← readVec readCanonicalF
  let multiplicity ← readCanonicalF
  pure { args, multiplicity }

/-- Decode a serialized `BatchProof` (`multi-stark/src/batch.rs`),
enforcing strict canonical Goldilocks values, 3-limb `GoldilocksExt3`, strict tags, and exact EOF. -/
def BatchProof.fromBytes (bytes : ByteArray) : Except String BatchProof := do
  let (batch, _) ← (do
    let headers ← readVec readShardHeader
    let messages ← readVec readBatchMessage
    let proofs ← readVec readShardProof
    ensureEOF
    pure ({ preamble := { headers, messages }, proofs } : BatchProof)
  ).run { bytes, pos := 0 }
  pure batch

/-- Decode serialized expected claims (`Vec<Vec<Val>>` bincode). -/
def decodeClaims (bytes : ByteArray) : Except String (Array (Array F)) := do
  let (claims, _) ← (do
    let cs ← readVec (readVec readCanonicalF)
    ensureEOF
    pure cs
  ).run { bytes, pos := 0 }
  pure claims

private def wireSuf (bs : ByteArray) (pos : Nat) : List UInt8 :=
  bs.data.toList.drop pos

private theorem wireSuf_cons (bs : ByteArray) {pos : Nat} (h : pos < bs.size) :
    wireSuf bs pos = bs[pos] :: wireSuf bs (pos + 1) := by
  unfold wireSuf
  have hi : pos < bs.data.toList.length := by
    rw [Array.length_toList]; exact h
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem wireSuf_eq_nil_of_eq (bs : ByteArray) {pos : Nat} (h : pos = bs.size) :
    wireSuf bs pos = [] := by
  unfold wireSuf
  rw [h]
  unfold ByteArray.size
  apply List.drop_eq_nil_of_le
  rw [Array.length_toList]
  exact Nat.le_refl _

private def DecodeOk {α : Type} (m : DecodeM α) (d : Cryptix.CertiFRI.P3.Wire.Decoder α) : Prop :=
  ∀ c a c', c.pos ≤ c.bytes.size → m.run c = .ok (a, c') →
    c'.bytes = c.bytes ∧ c.pos ≤ c'.pos ∧ c'.pos ≤ c.bytes.size ∧
      d (wireSuf c.bytes c.pos) = some (a, wireSuf c.bytes c'.pos)

private theorem decodeM_bind_ok {α β : Type} {m : DecodeM α} {k : α → DecodeM β}
    {c : Cursor} {b : β} {c' : Cursor}
    (h : (m >>= k).run c = .ok (b, c')) :
    ∃ a c₁, m.run c = .ok (a, c₁) ∧ (k a).run c₁ = .ok (b, c') := by
  change (m.run c >>= fun p => (k p.1).run p.2) = .ok (b, c') at h
  cases hm : m.run c with
  | error e => rw [hm] at h; cases h
  | ok p =>
    rw [hm] at h
    exact ⟨p.1, p.2, rfl, h⟩

private theorem readU8_ok {c : Cursor} {b : UInt8} {c' : Cursor}
    (h : readU8.run c = .ok (b, c')) :
    c'.bytes = c.bytes ∧ c'.pos = c.pos + 1 ∧ c'.pos ≤ c.bytes.size ∧
      wireSuf c.bytes c.pos = b :: wireSuf c.bytes c'.pos := by
  unfold readU8 at h
  obtain ⟨c0, c0', hget, h⟩ := decodeM_bind_ok h
  change Except.ok (c, c) = .ok (c0, c0') at hget
  injection hget with hp; injection hp with hc0 hc0'
  subst hc0; subst hc0'
  by_cases hlt : c.pos < c.bytes.size
  · simp only [hlt, ↓reduceDIte] at h
    obtain ⟨_, c1, hset, hpure⟩ := decodeM_bind_ok h
    change Except.ok ((), { c with pos := c.pos + 1 }) = .ok ((), c1) at hset
    injection hset with hp1; injection hp1 with _ hc1
    subst hc1
    change Except.ok (c.bytes[c.pos], { c with pos := c.pos + 1 }) = .ok (b, c') at hpure
    injection hpure with hp2; injection hp2 with hb hc'
    subst hb; subst hc'
    exact ⟨rfl, rfl, hlt, wireSuf_cons c.bytes hlt⟩
  · simp only [hlt, ↓reduceDIte] at h
    simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h

private theorem readU32LE_ok {c : Cursor} {v : Nat} {c' : Cursor}
    (h : readU32LE.run c = .ok (v, c')) :
    c'.bytes = c.bytes ∧ c.pos ≤ c'.pos ∧ c'.pos ≤ c.bytes.size ∧ v < 2 ^ 32 ∧
      Cryptix.CertiFRI.P3.Wire.u32 (wireSuf c.bytes c.pos) = some (v, wireSuf c.bytes c'.pos) := by
  unfold readU32LE at h
  obtain ⟨b0, c1, h0, h⟩ := decodeM_bind_ok h
  obtain ⟨b1, c2, h1, h⟩ := decodeM_bind_ok h
  obtain ⟨b2, c3, h2, h⟩ := decodeM_bind_ok h
  obtain ⟨b3, c4, h3, h⟩ := decodeM_bind_ok h
  change Except.ok (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24), c4) =
    .ok (v, c') at h
  injection h with hp; injection hp with hv hc
  subst hv; subst hc
  obtain ⟨hb0, hp0, hle0, hs0⟩ := readU8_ok h0
  obtain ⟨hb1, hp1, hle1, hs1⟩ := readU8_ok h1
  obtain ⟨hb2, hp2, hle2, hs2⟩ := readU8_ok h2
  obtain ⟨hb3, hp3, hle3, hs3⟩ := readU8_ok h3
  have hb30 : c3.bytes = c.bytes := hb2.trans (hb1.trans hb0)
  have hbytes : c4.bytes = c.bytes := hb3.trans hb30
  have hle4 : c4.pos ≤ c.bytes.size := by rw [← hb30]; exact hle3
  have hsuf : wireSuf c.bytes c.pos = b0 :: b1 :: b2 :: b3 :: wireSuf c4.bytes c4.pos := by
    rw [hs0, ← hb0, hs1, ← hb1, hs2, ← hb2, hs3, hb3]
  have hlt0 := b0.toNat_lt
  have hlt1 := b1.toNat_lt
  have hlt2 := b2.toNat_lt
  have hlt3 := b3.toNat_lt
  refine ⟨hbytes, by omega, hle4, ?_, ?_⟩
  · simp only [Nat.shiftLeft_eq]; omega
  · rw [hbytes] at hsuf
    rw [hsuf]
    simp only [Cryptix.CertiFRI.P3.Wire.u32, Cryptix.CertiFRI.P3.Wire.uLE, Cryptix.CertiFRI.P3.Wire.uLEAux,
      Option.some.injEq, Prod.mk.injEq, Nat.shiftLeft_eq]
    exact ⟨by omega, trivial⟩

private theorem uLEAux8_split (l : List UInt8) :
    Cryptix.CertiFRI.P3.Wire.uLEAux 8 l =
      match Cryptix.CertiFRI.P3.Wire.uLEAux 4 l with
      | none => none
      | some (lo, r1) =>
        match Cryptix.CertiFRI.P3.Wire.uLEAux 4 r1 with
        | none => none
        | some (hi, r2) => some (lo + 4294967296 * hi, r2) := by
  cases l with
  | nil => rfl
  | cons b0 l1 => cases l1 with
  | nil => rfl
  | cons b1 l2 => cases l2 with
  | nil => rfl
  | cons b2 l3 => cases l3 with
  | nil => rfl
  | cons b3 l4 => cases l4 with
  | nil => rfl
  | cons b4 l5 => cases l5 with
  | nil => rfl
  | cons b5 l6 => cases l6 with
  | nil => rfl
  | cons b6 l7 => cases l7 with
  | nil => rfl
  | cons b7 l8 =>
    simp only [Cryptix.CertiFRI.P3.Wire.uLEAux, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

private theorem readU64LE_ok {c : Cursor} {w : UInt64} {c' : Cursor}
    (h : readU64LE.run c = .ok (w, c')) :
    c'.bytes = c.bytes ∧ c.pos ≤ c'.pos ∧ c'.pos ≤ c.bytes.size ∧
      Cryptix.CertiFRI.P3.Wire.u64 (wireSuf c.bytes c.pos) = some (w.toNat, wireSuf c.bytes c'.pos) := by
  unfold readU64LE at h
  obtain ⟨lo, c1, hlo, h⟩ := decodeM_bind_ok h
  obtain ⟨hi, c2, hhi, h⟩ := decodeM_bind_ok h
  change Except.ok (UInt64.ofNat (lo + (hi <<< 32)), c2) = .ok (w, c') at h
  injection h with hp; injection hp with hw hc
  subst hw; subst hc
  obtain ⟨hb1, hp1, _, hlt1, hu1⟩ := readU32LE_ok hlo
  obtain ⟨hb2, hp2, hle2, hlt2, hu2⟩ := readU32LE_ok hhi
  have hbytes : c2.bytes = c.bytes := hb2.trans hb1
  have hle2' : c2.pos ≤ c.bytes.size := by rw [← hb1]; exact hle2
  have hwNat : (UInt64.ofNat (lo + (hi <<< 32))).toNat = lo + 4294967296 * hi := by
    have hlt64 : lo + (hi <<< 32) < 2 ^ 64 := by
      simp only [Nat.shiftLeft_eq]; omega
    rw [UInt64.toNat_ofNat_of_lt' hlt64, Nat.shiftLeft_eq]
    omega
  refine ⟨hbytes, Nat.le_trans hp1 hp2, hle2', ?_⟩
  rw [hwNat, Cryptix.CertiFRI.P3.Wire.u64, Cryptix.CertiFRI.P3.Wire.uLE, uLEAux8_split]
  change (match Cryptix.CertiFRI.P3.Wire.u32 (wireSuf c.bytes c.pos) with
    | none => none
    | some (lo', r1) => match Cryptix.CertiFRI.P3.Wire.u32 r1 with
      | none => none
      | some (hi', r2) => some (lo' + 4294967296 * hi', r2)) = _
  rw [hu1]
  dsimp only
  rw [← hb1, hu2]

private theorem readLen_ok : DecodeOk readLen Cryptix.CertiFRI.P3.Wire.u64 := by
  intro c n c' _ h
  unfold readLen at h
  obtain ⟨w, c1, hw, h⟩ := decodeM_bind_ok h
  change Except.ok (w.toNat, c1) = .ok (n, c') at h
  injection h with hp; injection hp with hn hc
  subst hn; subst hc
  exact readU64LE_ok hw

private theorem readCanonicalF_ok : DecodeOk readCanonicalF Cryptix.CertiFRI.P3.Wire.felt := by
  intro c x c' _ h
  unfold readCanonicalF at h
  obtain ⟨w, c1, hw, h⟩ := decodeM_bind_ok h
  obtain ⟨hb, hle1, hle2, hu⟩ := readU64LE_ok hw
  cases hcan : Goldilocks.ofCanonical? w with
  | none => rw [hcan] at h; cases h
  | some g =>
    rw [hcan] at h
    change Except.ok (g, c1) = .ok (x, c') at h
    injection h with hp; injection hp with hx hc
    subst hx; subst hc
    unfold Goldilocks.ofCanonical? at hcan
    split at hcan
    · rename_i hltW
      injection hcan with hg
      have hltNat : w.toNat < Goldilocks.order := UInt64.lt_iff_toNat_lt.mp hltW
      have hfelt : Cryptix.CertiFRI.P3.Wire.feltOfNat? w.toNat = some g := by
        rw [← hg]
        simp only [Cryptix.CertiFRI.P3.Wire.feltOfNat?, hltNat, ↓reduceIte, UInt64.ofNat_toNat,
          Goldilocks.ofCanonical?, hltW, ↓reduceDIte]
      refine ⟨hb, hle1, hle2, ?_⟩
      unfold Cryptix.CertiFRI.P3.Wire.felt
      change (Cryptix.CertiFRI.P3.Wire.u64 >>= fun n =>
        match Cryptix.CertiFRI.P3.Wire.feltOfNat? n with
        | some a => pure a
        | none => Cryptix.CertiFRI.P3.Wire.Decoder.fail) (wireSuf c.bytes c.pos) = _
      simp only [bind, Cryptix.CertiFRI.P3.Wire.Decoder.bind, pure]
      rw [hu]
      dsimp only
      rw [hfelt]
      rfl
    · cases hcan

private theorem readArray_loop_ok {α : Type} {f : DecodeM α} {d : Cryptix.CertiFRI.P3.Wire.Decoder α}
    (hf : DecodeOk f d) :
    ∀ (m s : Nat) (acc : Array α) (c : Cursor) (res : Array α) (c' : Cursor),
      c.pos ≤ c.bytes.size →
      (forIn (List.range' s m 1) acc
        (fun _ out => do let a ← f; pure (ForInStep.yield (out.push a)))).run c =
        .ok (res, c') →
      c'.bytes = c.bytes ∧ c.pos ≤ c'.pos ∧ c'.pos ≤ c.bytes.size ∧
        Cryptix.CertiFRI.P3.Wire.manyAux d m acc (wireSuf c.bytes c.pos) =
          some (res, wireSuf c'.bytes c'.pos)
  | 0, s, acc, c, res, c', hle, h => by
    simp only [List.range', List.forIn_nil, pure] at h
    injection h with hp; injection hp with hres hc
    subst hres; subst hc
    exact ⟨rfl, Nat.le_refl _, hle, rfl⟩
  | m + 1, s, acc, c, res, c', hle, h => by
    rw [List.range', List.forIn_cons] at h
    obtain ⟨step, c1, hstep, hrest⟩ := decodeM_bind_ok h
    obtain ⟨a, c1', ha, hstepEq⟩ := decodeM_bind_ok hstep
    change Except.ok (ForInStep.yield (acc.push a), c1') = .ok (step, c1) at hstepEq
    injection hstepEq with hp; injection hp with hst hc1
    subst hst; subst hc1
    obtain ⟨hb1, hp1, hle1, hd1⟩ := hf c a c1' hle ha
    obtain ⟨hb2, hp2, hle2, hmany⟩ :=
      readArray_loop_ok hf m (s + 1) (acc.push a) c1' res c' (by rw [hb1]; exact hle1) hrest
    have hle2' : c'.pos ≤ c.bytes.size := by rw [← hb1]; exact hle2
    refine ⟨hb2.trans hb1, Nat.le_trans hp1 hp2, hle2', ?_⟩
    simp only [Cryptix.CertiFRI.P3.Wire.manyAux]
    rw [hd1]
    dsimp only
    rw [← hb1, hmany, hb2, hb1]

private theorem readArray_ok {α : Type} {f : DecodeM α} {d : Cryptix.CertiFRI.P3.Wire.Decoder α}
    (hf : DecodeOk f d) (n : Nat) :
    DecodeOk (readArray n f) (Cryptix.CertiFRI.P3.Wire.many d n) := by
  intro c res c' hle h
  unfold readArray at h
  obtain ⟨c0, c0', hget, h⟩ := decodeM_bind_ok h
  change Except.ok (c, c) = .ok (c0, c0') at hget
  injection hget with hp; injection hp with hc0 hc0'
  subst hc0; subst hc0'
  by_cases hgt : n > c.bytes.size - c.pos
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨_, _, hthrow, _⟩ := decodeM_bind_ok h
    simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hthrow
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨arr, c1, hloop, hpure⟩ := decodeM_bind_ok h
    change Except.ok (arr, c1) = .ok (res, c') at hpure
    injection hpure with hp; injection hp with hres hc
    subst hres; subst hc
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
    have hrange : ([:n]).start = 0 ∧ ([:n]).size = n ∧ ([:n]).step = 1 :=
      ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
    rw [hrange.1, hrange.2.1, hrange.2.2] at hloop
    have hemp : Array.mkEmpty n = (#[] : Array α) := Array.toList_inj.mp (by simp)
    rw [hemp] at hloop
    obtain ⟨hb1, hp1, hle1, hm⟩ := readArray_loop_ok hf n 0 #[] c arr c1 hle hloop
    rw [hb1] at hm
    exact ⟨hb1, hp1, hle1, hm⟩

private theorem readVec_ok {α : Type} {f : DecodeM α} {d : Cryptix.CertiFRI.P3.Wire.Decoder α}
    (hf : DecodeOk f d) :
    DecodeOk (readVec f) (Cryptix.CertiFRI.P3.Wire.vec d) := by
  intro c res c' hle h
  unfold readVec at h
  obtain ⟨n, c1, hn, hrest⟩ := decodeM_bind_ok h
  obtain ⟨hb1, hp1, hle1, hu⟩ := readLen_ok c n c1 hle hn
  obtain ⟨hb2, hp2, hle2, hm⟩ := readArray_ok hf n c1 res c' (by rw [hb1]; exact hle1) hrest
  have hle2' : c'.pos ≤ c.bytes.size := by rw [← hb1]; exact hle2
  refine ⟨hb2.trans hb1, Nat.le_trans hp1 hp2, hle2', ?_⟩
  unfold Cryptix.CertiFRI.P3.Wire.vec
  change (Cryptix.CertiFRI.P3.Wire.u64 >>= Cryptix.CertiFRI.P3.Wire.many d) (wireSuf c.bytes c.pos) = _
  simp only [bind, Cryptix.CertiFRI.P3.Wire.Decoder.bind]
  rw [hu]
  dsimp only
  rw [← hb1, hm, hb1]

/-- Any claim vector accepted by `Ix.Cert.MultiStark.decodeClaims` is also accepted by
`Cryptix.CertiFRI.P3.Wire.decodeClaims` with the identical `Array (Array Goldilocks)` payload. -/
theorem decodeClaims_ok_implies_wire (bs : ByteArray) (cs : Array (Array Goldilocks))
    (h : decodeClaims bs = .ok cs) :
    Cryptix.CertiFRI.P3.Wire.decodeClaims bs = some cs := by
  unfold decodeClaims at h
  obtain ⟨⟨claims, c_end⟩, hrun, hok⟩ := except_bind_ok h
  change Except.ok claims = .ok cs at hok
  injection hok with hcs
  subst hcs
  obtain ⟨cs', c1, hvec, hrest⟩ := decodeM_bind_ok hrun
  obtain ⟨_, c2, heof, hpure⟩ := decodeM_bind_ok hrest
  change Except.ok (cs', c2) = .ok (claims, c_end) at hpure
  injection hpure with hp; injection hp with hclaims _
  subst hclaims
  obtain ⟨hb1, _, _, hclaimsDec⟩ :=
    readVec_ok (readVec_ok readCanonicalF_ok) { bytes := bs, pos := 0 } cs' c1 (Nat.zero_le _) hvec
  have heofPos : c1.pos = bs.size := by
    unfold ensureEOF at heof
    obtain ⟨c_get, c_g', hg, hchk⟩ := decodeM_bind_ok heof
    change Except.ok (c1, c1) = .ok (c_get, c_g') at hg
    injection hg with hp'; injection hp' with hcg hcg'
    subst hcg; subst hcg'
    dsimp only at hb1
    by_cases he : c1.pos == c1.bytes.size
    · rw [← hb1]; exact beq_iff_eq.mp he
    · simp only [he, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        StateT.run] at hchk
      cases hchk
  have hsuf0 : wireSuf bs 0 = bs.data.toList := rfl
  have hsufEnd : wireSuf bs c1.pos = [] := wireSuf_eq_nil_of_eq bs heofPos
  change Cryptix.CertiFRI.P3.Wire.claims (wireSuf bs 0) = some (cs', wireSuf bs c1.pos) at hclaimsDec
  rw [hsuf0, hsufEnd] at hclaimsDec
  unfold Cryptix.CertiFRI.P3.Wire.decodeClaims Cryptix.CertiFRI.P3.Wire.Decoder.run Cryptix.CertiFRI.P3.Wire.Decoder.runList
  rw [hclaimsDec]

private theorem forIn_except_trajectory {α σ : Type} (R : σ → α → σ → Prop) :
    ∀ (l : List α) (init res : σ) (body : α → σ → Except String (ForInStep σ)),
    forIn l init body = .ok res →
    (∀ a s r, body a s = .ok r → ∃ s', r = .yield s' ∧ R s a s') →
    ∃ st : Nat → σ, st 0 = init ∧ st l.length = res ∧
      ∀ i (hi : i < l.length), R (st i) l[i] (st (i + 1))
  | [], init, res, _, h, _ =>
    ⟨fun _ => init, rfl, Except.ok.inj h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: rest, init, res, body, h, hstep => by
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := except_bind_ok h
    obtain ⟨s', rfl, hR⟩ := hstep a init r hr
    obtain ⟨st, h0, hlen, hall⟩ := forIn_except_trajectory R rest s' res body h hstep
    refine ⟨fun i => if i = 0 then init else st (i - 1), rfl, ?_, ?_⟩
    · simp [hlen]
    · intro i hi
      cases i with
      | zero => simpa [h0] using hR
      | succ j =>
        have := hall j (by simp at hi; omega)
        simpa using this

private theorem forIn_range_eq_list_range_except {β : Type}
    (n : Nat) (init : β) (f : Nat → β → Except String (ForInStep β)) :
    forIn [:n] init f = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h : ([:n]).start = 0 ∧ ([:n]).size = n ∧ ([:n]).step = 1 :=
    ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
  rw [h.1, h.2.1, h.2.2, ← List.range_eq_range']

private theorem checkPreprocessedTrailer_sound {sys : StarkSystem}
    (h : checkPreprocessedTrailer sys = .ok ()) :
    sys.preprocessedIndices.size = sys.circuits.size ∧
      (∀ ci, ci < sys.circuits.size →
        (sys.preprocessedIndices.getD ci none).isSome =
          decide (0 < (sys.circuits.getD ci default).preprocessedHeight)) ∧
      (sys.preprocessedCommit.isNone =
        ((sys.preprocessedIndices.toList.filter Option.isSome).length == 0)) ∧
      (∀ cap, sys.preprocessedCommit = some cap → 0 < cap.size) := by
  unfold checkPreprocessedTrailer at h
  have hsz : sys.preprocessedIndices.size = sys.circuits.size := by
    cases he : (sys.preprocessedIndices.size == sys.circuits.size) with
    | true => exact beq_iff_eq.mp he
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  have hszB : (sys.preprocessedIndices.size == sys.circuits.size) = true := beq_iff_eq.mpr hsz
  simp only [hszB, ↓reduceIte] at h
  obtain ⟨⟨ranked, maxPrepLog⟩, hloop, htail⟩ := except_bind_ok h
  rw [forIn_range_eq_list_range_except] at hloop
  obtain ⟨st, hst0, hstn, hR⟩ := forIn_except_trajectory
    (fun (s : Nat × Nat) (ci : Nat) (s' : Nat × Nat) =>
      (sys.preprocessedIndices.getD ci none).isSome =
        decide (0 < (sys.circuits.getD ci default).preprocessedHeight) ∧
      s'.1 = s.1 + if (sys.preprocessedIndices.getD ci none).isSome then 1 else 0)
    (List.range sys.circuits.size) (0, 0) (ranked, maxPrepLog) _ hloop (by
      intro ci s r hb
      split at hb
      · rename_i c hc
        split at hb
        · rename_i idxOpt hidx
          have hcD : sys.circuits.getD ci default = c := by
            rw [Array.getD_eq_getD_getElem?, hc]; rfl
          have hidxD : sys.preprocessedIndices.getD ci none = idxOpt := by
            rw [Array.getD_eq_getD_getElem?, hidx]; rfl
          cases idxOpt with
          | none =>
            dsimp only at hb
            by_cases hp : c.preprocessedHeight > 0
            · simp only [hp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                bind, Except.bind] at hb
              cases hb
            · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hb
              refine ⟨s, hb.symm, ?_, ?_⟩
              · rw [hcD, hidxD]; simp [hp]
              · rw [hidxD]; simp
          | some v =>
            dsimp only at hb
            by_cases hp : c.preprocessedHeight > 0
            · have hnp : (!decide (c.preprocessedHeight > 0)) = false := by simp [hp]
              simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hb
              cases hv : (v == s.1) with
              | true =>
                simp only [hv, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hb
                refine ⟨(s.1 + 1, max s.2 (Nat.log2 c.preprocessedHeight)), hb.symm, ?_, ?_⟩
                · rw [hcD, hidxD]; simp [hp]
                · rw [hidxD]; simp
              | false =>
                simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                  bind, Except.bind] at hb
                cases hb
            · have hnp : (!decide (c.preprocessedHeight > 0)) = true := by simp [hp]
              simp only [hnp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                  bind, Except.bind] at hb
              cases hb
        · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
          cases hb
      · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
        cases hb)
  have hmatch : ∀ ci, ci < sys.circuits.size →
      (sys.preprocessedIndices.getD ci none).isSome =
        decide (0 < (sys.circuits.getD ci default).preprocessedHeight) := by
    intro ci hci
    have := (hR ci (by simpa using hci)).1
    simpa [List.getElem_range] using this
  have hcount : ∀ k, k ≤ sys.circuits.size →
      (st k).1 = ((sys.preprocessedIndices.toList.take k).filter Option.isSome).length := by
    intro k
    induction k with
    | zero => intro _; simp [hst0]
    | succ k ih =>
      intro hk
      have hk' : k < sys.circuits.size := by omega
      have hstep := (hR k (by simpa using hk')).2
      simp only [List.getElem_range] at hstep
      have hki : k < sys.preprocessedIndices.size := by omega
      have htake : sys.preprocessedIndices.toList.take (k + 1) =
          sys.preprocessedIndices.toList.take k ++ [sys.preprocessedIndices[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hki)]
        simp
      have hgetD : sys.preprocessedIndices.getD k none = sys.preprocessedIndices[k] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hki]; rfl
      rw [hstep, ih (by omega), htake, List.filter_append, List.length_append, hgetD]
      cases sys.preprocessedIndices[k] <;> simp
  have hranked : ranked = (sys.preprocessedIndices.toList.filter Option.isSome).length := by
    have h1 := hcount sys.circuits.size (Nat.le_refl _)
    have h2 : (st sys.circuits.size).1 = ranked := by
      have : st sys.circuits.size = (ranked, maxPrepLog) := by
        simpa [List.length_range] using hstn
      rw [this]
    rw [← h2, h1, ← hsz, List.take_of_length_le (by simp)]
  refine ⟨hsz, hmatch, ?_, ?_⟩
  · cases hpc : sys.preprocessedCommit with
    | none =>
      cases hnz : (ranked != 0) with
      | false =>
        have hzr : (ranked == 0) = true := by
          cases hz : (ranked == 0)
          · simp [bne, hz] at hnz
          · rfl
        simp [← hranked, hzr]
      | true =>
        simp [hpc, hnz, throw, throwThe, MonadExceptOf.throw] at htail
    | some cap =>
      cases hnz : (ranked != 0) with
      | false =>
        simp [hpc, hnz, throw, throwThe, MonadExceptOf.throw] at htail
      | true =>
        have hzr : (ranked == 0) = false := by
          cases hz : (ranked == 0)
          · rfl
          · simp [bne, hz] at hnz
        simp [← hranked, hzr]
  · intro cap hpc
    cases hnz : (ranked != 0) with
    | false =>
      simp [hpc, hnz, throw, throwThe, MonadExceptOf.throw] at htail
    | true =>
      simp only [hpc, hnz] at htail
      cases hpos : (decide (cap.size > 0) && (cap.size &&& (cap.size - 1) == 0)) with
      | true => exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hpos).1
      | false =>
        simp only [hpos, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
          bind, Except.bind] at htail
        cases htail

/-- Preprocessed-trailer structural invariants certified by `validateStarkSystemStructural`:
`preprocessedIndices.size = circuits.size`, each circuit has a preprocessed slot iff
`preprocessedHeight > 0`, `preprocessedCommit` is `none` iff zero circuits have a
preprocessed slot, and any present `preprocessedCommit` cap is nonempty. -/
theorem validateStarkSystemStructural_preprocessed_sound {sys : StarkSystem}
    (h : validateStarkSystemStructural sys = .ok ()) :
    sys.preprocessedIndices.size = sys.circuits.size ∧
      (∀ ci, ci < sys.circuits.size →
        (sys.preprocessedIndices.getD ci none).isSome =
          decide (0 < (sys.circuits.getD ci default).preprocessedHeight)) ∧
      (sys.preprocessedCommit.isNone =
        ((sys.preprocessedIndices.toList.filter Option.isSome).length == 0)) ∧
      (∀ cap, sys.preprocessedCommit = some cap → 0 < cap.size) := by
  unfold validateStarkSystemStructural at h
  have hcp : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hc : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hc
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
  simp only [hcp, ↓reduceIte] at h
  have hqp : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hq : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hq
    · simp only [hq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
  simp only [hqp, ↓reduceIte] at h
  obtain ⟨_, _, h1⟩ := except_bind_ok h
  have hvk : (sys.vkDigest == computeVkDigest sys.circuits) = true := by
    cases hv : (sys.vkDigest == computeVkDigest sys.circuits) with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h1
      cases h1
  simp only [hvk, ↓reduceIte] at h1
  exact checkPreprocessedTrailer_sound h1

/-! ## Regression Controls: Finding 16 (`wireQuotientFits`, `mainWidth > 0`, static `preprocessedHeight`) -/

section Finding16Controls

/-- Construct the Finding 16A adversarial circuit computing `1 - IsTransition^(p^3 - 1)` via
binary exponentiation (`p = Goldilocks.order`), whose `recomputeDegrees?` is `0` on every node
(`maxConstraintDegree = 1`, `quotientDegree = 1 ≤ 2^2`), yet fails `wireQuotientFits`. -/
private def finding16IsTransitionPowCircuit : SysCircuit := Id.run do
  let exp : Nat := Goldilocks.order ^ 3 - 1
  let mut nodes : Array GraphNode := #[.isTransition]
  let mut baseIdx : Nat := 0
  let mut accIdx : Option Nat := none
  let mut e := exp
  -- 192 bits suffice since `p^3 - 1 < (2^64)^3 = 2^192`.
  for _ in [0:192] do
    if e == 0 then break
    if e % 2 == 1 then
      match accIdx with
      | none => accIdx := some baseIdx
      | some a =>
        let idx := nodes.size
        nodes := nodes.push (.mul a baseIdx)
        accIdx := some idx
    e := e / 2
    if e > 0 then
      let idx := nodes.size
      nodes := nodes.push (.mul baseIdx baseIdx)
      baseIdx := idx
  let powIdx := accIdx.getD 0
  let oneIdx := nodes.size
  nodes := nodes.push (.const Goldilocks.one)
  let subIdx := nodes.size
  nodes := nodes.push (.sub oneIdx powIdx)
  return {
    mainWidth := 1
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes
    zeros := #[subIdx]
    lookups := #[]
  }

private def finding16MainWidthZeroCircuit : SysCircuit :=
  { mainWidth := 0
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes := #[]
    zeros := #[]
    lookups := #[] }

private def finding16PrepOverflowCircuit : SysCircuit :=
  { mainWidth := 1
    preprocessedWidth := 1
    preprocessedHeight := 2 ^ 31
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes := #[]
    zeros := #[]
    lookups := #[] }

-- Finding 16A: `1 - IsTransition^(p^3 - 1)` passes `recomputeDegrees?` & `respectsBlowupBudget`,
-- but is rejected by `wireQuotientFits` and `validateSysCircuit`.
#guard wireQuotientFits finding16IsTransitionPowCircuit == false
#guard (validateSysCircuit 2 finding16IsTransitionPowCircuit).isOk == false

-- Finding 16B: `mainWidth = 0` and static `Nat.log2 preprocessedHeight + logBlowup > 32` are rejected.
#guard (validateSysCircuit 2 finding16MainWidthZeroCircuit).isOk == false
#guard (validateSysCircuit 2 finding16PrepOverflowCircuit).isOk == false

end Finding16Controls

end Ix.Cert.MultiStark
