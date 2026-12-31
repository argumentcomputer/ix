module
public import Ix.Aiur.Parameters
public import Blake3.Pure
public import Ix.Cert.MultiStark.AdmissionSpec
public import Ix.Cert.V7.Params
public import Ix.Cert.V7.Transcript
public import Ix.Address.Pure

@[expose] public section

/-! # Pure-Lean, Zero-FFI Protocol `v6` Multi-STARK Verifying-Key Validator

100% pure-Lean, Mathlib-free, FFI-free, IxCC-compilable validator for raw Protocol `v6`
(`Fp^3`, `FriBatching::Tensor`, BLAKE3 `derive_key("multi-stark/v6/vk")`) verifying keys,
replacing the `rs_stark_key_validate_v6` Rust FFI shim (`crates/ffi/src/shrinker.rs:488`,
`crates/stark-key/src/lib.rs`, `crates/stark-key/src/security.rs`).

Enforces every structural and cryptographic invariant:
1. Strict global header (key layout version `7`: Protocol `v6` with the stage-1 pinning
   flag as an eighth parameter, `stark_key::KEY_LAYOUT_VERSION`; `extension_degree == 3`,
   `fri_batching == 1`) and exact EOF with zero trailing bytes.
2. Full Protocol `v6` 128-bit security floor (`Aiur.meetsSecurityFloor` matching
   `stark_key::security::check`: `cap_height = 0`, `log_final_poly_len = 0`,
   `max_log_arity = 1`, `1 ≤ log_blowup ≤ 4`, per-`log_blowup` query floor,
   PoW `≤ 32` bits, `≥ 220` conjectured bits, `≥ 80` provable UD bits,
   `≥ 128` finite-`m` Johnson bits).
3. Canonical Goldilocks constants (`ConstSmall` `≤ 0xFFFF`, `ConstBig` in
   `(0xFFFF, 2^64 - 2^32 + 1)`), preprocessed width/height consistency & power-of-two
   height, `1 ≤ lookup_group_size ≤ 8`, strict topological DAG order, `u32`-bounded
   per-node degree recomputation, column & public-input index bounds,
   `lookup_prefix_len` coverage & lookup-plain isolation, `Stage2` isolation from
   `zeros` constraint roots, exact re-derived combined `max_constraint_degree`, and
   PCS blowup degree budget (`quotientDegree ≤ 2 ^ logBlowup`).
4. Canonical `BLAKE3_derive_key("multi-stark/v6/vk")` `vk_digest` recomputation over
   the exact `multi_stark::system::compute_vk_digest::<Val, ExtVal3>` preimage.
5. Canonical preprocessed commitment power-of-two cap length and ranked circuit indices.
6. Returns the 32-byte raw BLAKE3 content digest (`hashBytes bytes`, matching
   Shape-17 `ext_vk_addr` / `blake3::hash(bytes)`).

`validateV6_sound` proves that every accepted byte array satisfies all structural,
cryptographic-floor, `vk_digest`, and content-digest invariants with zero `sorry`
and zero extra axioms. -/

namespace Ix.Cert.MultiStark.StarkKey

/-! ## 1. Pure `ByteArray`-Sliced BLAKE3 (Plain & `derive_key`) -/

/-- Goldilocks prime `p = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001`. -/
def GOLDILOCKS_P : UInt64 := 0xFFFFFFFF00000001

/-- Maximum lookup group size (`multi_stark::lookup::MAX_LOOKUP_GROUP`). -/
def MAX_LOOKUP_GROUP : Nat := 8

/-- Public-input width in base coordinates for `Fp^3` (`4 * 3`). -/
def LOOKUP_NUM_PUBLICS : Nat := 12

/-- Maximum per-node degree multiple (`u32::MAX`). -/
def MAX_NODE_DEGREE : Nat := 0xFFFFFFFF

/-- Maximum proof-of-work bits (`stark_key::security::MAX_PROOF_OF_WORK_BITS`). -/
def MAX_PROOF_OF_WORK_BITS : Nat := 32

/-- Sentinel for `None` in the preprocessed-index trailer (`u16::MAX`). -/
def NO_PREP_INDEX : Nat := 0xFFFF

/-- Two-adicity of the Goldilocks field (`2^32` divides `p - 1`). -/
def TWO_ADICITY : Nat := 32

/-- `⌊3 * p^3 / 2^130⌋` for Goldilocks `p`: a round of `x` points out of `p^3`
is within `(3/4) / 2^128` iff `x ≤ ROUND_BUDGET` (`PinnedVerifier.roundBudget`). -/
def ROUND_BUDGET : Nat := 13835058045618487300

/-- Pinned Johnson list size (`L = 5`) and pair count `C(5, 2) = 10` (inner binary preset). -/
def PINNED_LIST_SIZE : Nat := 5
def PINNED_PAIRS : Nat := 10

/-- Endpoint 1 `balanced` (`4, 8, 3, 58, 0, 28`) pinned Johnson list size (`L = 8`, `C(8,2) = 28`). -/
def EP1_BALANCED_LIST_SIZE : Nat := 8

/-- Endpoint 1 `compact`/`ultraZk` (`4, 8, 3, 55, 0, 30`) pinned Johnson list size (`L = 10`, `C(10,2) = 45`). -/
def EP1_ULTRA_ZK_LIST_SIZE : Nat := 10

/-- Pair count `C(L, 2) = L * (L - 1) / 2` for a pinned Johnson list size `L ≥ 2` (`0` if `L < 2`). -/
def listPairs (listSize : Nat) : Nat :=
  if listSize < 2 then 0 else listSize * (listSize - 1) / 2

/-- Row budget `⌊ROUND_BUDGET / C(L, 2)⌋` for a pinned Johnson list size `L ≥ 2` (`0` if `L < 2`). -/
def rowsBudgetFor (listSize : Nat) : Nat :=
  let pairs := listPairs listSize
  if pairs == 0 then 0 else ROUND_BUDGET / pairs

/-- Row budget of every binary (`log_blowup = 2`) pinned key: `⌊ROUND_BUDGET / C(5, 2)⌋`. -/
def ROWS_BUDGET : Nat := ROUND_BUDGET / PINNED_PAIRS

/-- Aiur batch size bounds matching `PinnedVerifier.aiurSizeBounds` and
`crates/stark-key/src/admission.rs`. -/
def MAX_BATCH_SHARDS : Nat := 2 ^ 16
def SHARD_CLAIMS : Nat := 1
def BATCH_MESSAGES : Nat := 2 * 2 ^ 16
def FIXED_ITEMS : Nat := MAX_BATCH_SHARDS * SHARD_CLAIMS + BATCH_MESSAGES
def MIN_MESSAGE_LEN : Nat := 3

/-- BLAKE3 domain flags (`BLAKE3` spec §2.1). -/
def flagChunkStart : UInt32 := 1
def flagChunkEnd : UInt32 := 2
def flagParent : UInt32 := 4
def flagRoot : UInt32 := 8
def flagDeriveKeyContext : UInt32 := 32
def flagDeriveKeyMaterial : UInt32 := 64

/-- Read 4 little-endian bytes from `bytes[start .. start + len)` at offset `off`,
zero-padding past `len`. -/
def readWordLE (bytes : ByteArray) (start len off : Nat) : UInt32 :=
  let getB (i : Nat) : Nat :=
    if off + i < len then
      match bytes[start + off + i]? with
      | some b => b.toNat
      | none => 0
    else 0
  UInt32.ofNat (getB 0 + (getB 1 <<< 8) + (getB 2 <<< 16) + (getB 3 <<< 24))

/-- Pack up to 64 bytes from `bytes[start .. start + len)` into a 16-word BLAKE3 block. -/
def blockWordsSlice (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Block :=
  Vector.ofFn fun w => readWordLE bytes start len (w.val * 4)

/-- Chunk compression loop over `bytes[start .. start + len)` under domain `flags`. -/
def chunkLoopSlice (flags : UInt32) (counter : UInt64) (cv : Blake3.Pure.CV)
    (isStart : Bool) (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  let startFlag := if isStart then flagChunkStart else 0
  if _h : len ≤ 64 then
    ⟨cv, blockWordsSlice bytes start len, len.toUInt32, counter, flags ||| startFlag ||| flagChunkEnd⟩
  else
    let next := Blake3.Pure.compress cv (blockWordsSlice bytes start 64) counter 64 (flags ||| startFlag)
    chunkLoopSlice flags counter next false bytes (start + 64) (len - 64)
termination_by len
decreasing_by omega

/-- Single-chunk output under initial `key` and domain `flags`. -/
def chunkOutputSlice (key : Blake3.Pure.CV) (flags : UInt32) (counter : UInt64)
    (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  chunkLoopSlice flags counter key true bytes start len

/-- Internal parent node combining two child chaining values under `(key, flags)`. -/
def parentOutputWith (key : Blake3.Pure.CV) (flags : UInt32)
    (left right : Blake3.Pure.CV) : Blake3.Pure.Output :=
  ⟨key, left ++ right, 64, 0, flags ||| flagParent⟩

/-- Canonical BLAKE3 Merkle-tree reduction over `bytes[start .. start + len)`. -/
def subtreeSlice (key : Blake3.Pure.CV) (flags : UInt32) (counter : Nat)
    (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  if _h : len ≤ 1024 then
    chunkOutputSlice key flags counter.toUInt64 bytes start len
  else
    let split := Blake3.Pure.leftLen len
    let left := subtreeSlice key flags counter bytes start split
    let right := subtreeSlice key flags (counter + split / 1024) bytes (start + split) (len - split)
    parentOutputWith key flags left.chainingValue right.chainingValue
termination_by len
decreasing_by
  · exact Blake3.Pure.leftLen_lt (by omega)
  · have := Blake3.Pure.leftLen_positive len; omega

/-- 8-word root chaining value under `(key, flags)`. -/
def digestCVSlice (key : Blake3.Pure.CV) (flags : UInt32) (bytes : ByteArray) : Blake3.Pure.CV :=
  let out := subtreeSlice key flags 0 bytes 0 bytes.size
  Blake3.Pure.compress out.cv out.block 0 out.blockLen (out.flags ||| flagRoot)

/-- Convert a 32-byte `Blake3.Pure.Digest` to a `ByteArray` of size 32. -/
def digestToByteArray (d : Blake3.Pure.Digest) : ByteArray :=
  ⟨d.toArray⟩

theorem digestToByteArray_size (d : Blake3.Pure.Digest) : (digestToByteArray d).size = 32 := by
  show d.toArray.size = 32
  exact d.size_toArray

/-- Standard unkeyed 32-byte pure-Lean BLAKE3 digest of `bytes` (`blake3::hash`). -/
def hashBytes (bytes : ByteArray) : ByteArray :=
  digestToByteArray (Blake3.Pure.cvBytes (digestCVSlice Blake3.Pure.iv 0 bytes))

theorem hashBytes_size (bytes : ByteArray) : (hashBytes bytes).size = 32 :=
  digestToByteArray_size _

/-- Two-pass pure-Lean BLAKE3 `derive_key(ctx, bytes)` (`blake3::derive_key`). -/
def deriveKeyBytes (ctx : String) (bytes : ByteArray) : ByteArray :=
  let ctxCv := digestCVSlice Blake3.Pure.iv flagDeriveKeyContext ctx.toUTF8
  digestToByteArray (Blake3.Pure.cvBytes (digestCVSlice ctxCv flagDeriveKeyMaterial bytes))

theorem deriveKeyBytes_size (ctx : String) (bytes : ByteArray) : (deriveKeyBytes ctx bytes).size = 32 :=
  digestToByteArray_size _

/-! ## 2. Self-Contained Protocol `v6` Verifying-Key AST -/

/-- Protocol parameters from the v6 / v7 verifying-key global header. -/
structure StarkParams where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  stage1Pinning : Nat := 1
  minLogDegree : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def StarkParams.toCommitment (p : StarkParams) : Aiur.CommitmentParameters :=
  ⟨p.logBlowup, p.capHeight⟩

def StarkParams.toFri (p : StarkParams) : Aiur.FriParameters :=
  ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩

inductive ColSource where
  | preprocessed
  | main
  | stage2
  deriving DecidableEq, Repr, Inhabited

inductive RowOffset where
  | current
  | next
  deriving DecidableEq, Repr, Inhabited

inductive GraphNode where
  | const (val : UInt64)
  | var (source : ColSource) (offset : RowOffset) (col : Nat)
  | publicInput (index : Nat)
  | isFirstRow
  | isLastRow
  | isTransition
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  deriving DecidableEq, Repr, Inhabited

structure CompiledLookup where
  multiplicity : Nat
  args : Array Nat
  deriving DecidableEq, Repr, Inhabited

structure SysCircuit where
  mainWidth : Nat
  preprocessedWidth : Nat
  preprocessedHeight : Nat
  maxConstraintDegree : Nat
  lookupGroupSize : Nat
  lookupPrefixLen : Nat
  nodes : Array GraphNode
  zeros : Array Nat
  lookups : Array CompiledLookup
  deriving DecidableEq, Repr, Inhabited

def SysCircuit.logupGroupCount (c : SysCircuit) : Nat :=
  let k := max 1 c.lookupGroupSize
  (c.lookups.size + k - 1) / k

def SysCircuit.stage2Width (c : SysCircuit) : Nat :=
  max c.logupGroupCount 1 * 3

def SysCircuit.constraintCount (c : SysCircuit) : Nat :=
  c.zeros.size + max c.logupGroupCount 1 * 3

/-- Next power of two `≥ max(maxConstraintDegree, 2) - 1`, matching `multi-stark/src/system.rs`. -/
def SysCircuit.quotientDegree (c : SysCircuit) : Nat :=
  let n := max c.maxConstraintDegree 2 - 1
  if n ≤ 1 then 1 else 1 <<< (Nat.log2 (n - 1) + 1)

structure StarkSystem where
  vkDigest : ByteArray
  params : StarkParams
  circuits : Array SysCircuit
  preprocessedCommit : Option (Array ByteArray)
  preprocessedIndices : Array (Option Nat)
  deriving Inhabited

/-! ## 3. Structural Predicates & Soundness Checks -/

/-- Whether a node is legal inside the lookup prefix (`Context::Lookup`). -/
def GraphNode.isLookupPlain : GraphNode → Bool
  | .const _ => true
  | .var .preprocessed _ _ => true
  | .var .main _ _ => true
  | .var .stage2 _ _ => false
  | .publicInput _ => false
  | .isFirstRow => false
  | .isLastRow => false
  | .isTransition => false
  | .add _ _ => true
  | .sub _ _ => true
  | .mul _ _ => true
  | .neg _ => true

/-- Whether every child reference of `node` is strictly less than `idx`. -/
def GraphNode.childrenLt (idx : Nat) : GraphNode → Bool
  | .add a b | .sub a b | .mul a b => decide (a < idx) && decide (b < idx)
  | .neg a => decide (a < idx)
  | _ => true

/-- Propositional topological DAG order for a circuit's node vector. -/
def SysCircuit.Topological (c : SysCircuit) : Prop :=
  ∀ i (hi : i < c.nodes.size), (c.nodes[i]'hi).childrenLt i = true

/-- Propositional lookup-prefix isolation (`Context::Lookup`):
`lookupPrefixLen ≤ nodes.size`, every node in `[0, lookupPrefixLen)` is lookup-plain,
and every lookup multiplicity and argument root lies strictly below `lookupPrefixLen`. -/
def SysCircuit.LookupsPlain (c : SysCircuit) : Prop :=
  c.lookupPrefixLen ≤ c.nodes.size ∧
  (∀ i (_hi : i < c.lookupPrefixLen) (hsz : i < c.nodes.size),
    (c.nodes[i]'hsz).isLookupPlain = true) ∧
  (∀ l ∈ c.lookups, l.multiplicity < c.lookupPrefixLen ∧ ∀ a ∈ l.args, a < c.lookupPrefixLen)

/-- Check `∀ i ∈ [start, stop), p i = true`. -/
def allRange (start stop : Nat) (p : Nat → Bool) : Bool :=
  if _ : start < stop then
    p start && allRange (start + 1) stop p
  else
    true
termination_by stop - start

theorem allRange_eq_true_iff (start stop : Nat) (p : Nat → Bool) :
    allRange start stop p = true ↔ ∀ i, start ≤ i → i < stop → p i = true := by
  unfold allRange
  split
  · next h =>
    have ih := allRange_eq_true_iff (start + 1) stop p
    constructor
    · intro hboth i hlo hhi
      simp only [Bool.and_eq_true] at hboth
      if heq : i = start then
        subst heq; exact hboth.1
      else
        exact ih.mp hboth.2 i (by omega) hhi
    · intro hall
      simp only [Bool.and_eq_true]
      exact ⟨hall start (Nat.le_refl _) h, ih.mpr fun i hlo hhi => hall i (by omega) hhi⟩
  · next h =>
    constructor
    · intro _ i hlo hhi; omega
    · intro _; rfl
termination_by stop - start

/-- Executable topological DAG check. -/
def checkTopological (nodes : Array GraphNode) : Bool :=
  allRange 0 nodes.size fun i =>
    match nodes[i]? with
    | some n => n.childrenLt i
    | none => false

theorem checkTopological_sound {c : SysCircuit} (h : checkTopological c.nodes = true) :
    c.Topological := by
  intro i hi
  have hall := (allRange_eq_true_iff 0 c.nodes.size _).mp h i (Nat.zero_le _) hi
  simp only [Array.getElem?_eq_getElem hi] at hall
  exact hall

/-- Executable lookup-prefix check matching `SysCircuit.LookupsPlain`. -/
def checkLookupsPlain (c : SysCircuit) : Bool :=
  decide (c.lookupPrefixLen ≤ c.nodes.size) &&
  allRange 0 c.lookupPrefixLen (fun i =>
    match c.nodes[i]? with
    | some n => n.isLookupPlain
    | none => false) &&
  c.lookups.all (fun l =>
    decide (l.multiplicity < c.lookupPrefixLen) &&
    l.args.all fun a => decide (a < c.lookupPrefixLen))

theorem checkLookupsPlain_sound {c : SysCircuit} (h : checkLookupsPlain c = true) :
    c.LookupsPlain := by
  unfold checkLookupsPlain at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hle, hnodes⟩, hlookups⟩ := h
  refine ⟨hle, fun i hi hsz => ?_, fun l hl => ?_⟩
  · have hni := (allRange_eq_true_iff 0 c.lookupPrefixLen _).mp hnodes i (Nat.zero_le _) hi
    simp only [Array.getElem?_eq_getElem hsz] at hni
    exact hni
  · have hli := Array.all_eq_true_iff_forall_mem.mp hlookups l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hli
    exact ⟨hli.1, fun a ha => decide_eq_true_eq.mp (Array.all_eq_true_iff_forall_mem.mp hli.2 a ha)⟩

/-- Check that no node reachable from `c.zeros` reads a `Stage2` column
(descending topological sweep matching `crates/stark-key/src/lib.rs:943-965`). -/
def checkZerosNoStage2 (c : SysCircuit) : Except String Unit := do
  let mut reached : Array Bool := Array.replicate c.nodes.size false
  for z in c.zeros do
    if z < reached.size then
      reached := reached.set! z true
    else
      throw s!"vk: zero node id {z} out of bounds ({c.nodes.size})"
  let n := c.nodes.size
  for k in [0:n] do
    let id := n - 1 - k
    if reached.getD id false then
      if let some node := c.nodes[id]? then
        match node with
        | .var .stage2 _ col =>
          throw s!"vk: constraint node {id} reads stage-2 column {col}, which an Aiur constraint may not read"
        | .add a b | .sub a b | .mul a b =>
          if a < reached.size then reached := reached.set! a true
          if b < reached.size then reached := reached.set! b true
        | .neg a =>
          if a < reached.size then reached := reached.set! a true
        | _ => pure ()

/-- Overflow-safe blowup budget check: `c.quotientDegree ≤ 2 ^ logBlowup`. -/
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

/-! ## 4. Degree Recomputation & Canonical `vk_digest` -/

/-- Recompute per-node degree multiples in topological order, rejecting out-of-order
children or `u32` degree overflow (`crates/stark-key/src/lib.rs:719-742`). -/
def recomputeDegrees? (nodes : Array GraphNode) : Except String (Array Nat) := do
  let mut degrees : Array Nat := Array.mkEmpty nodes.size
  for idx in [0:nodes.size] do
    let some node := nodes[idx]? | throw "vk: internal node index out of bounds"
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

/-- Total degree sweep used by `vkDigestPreimage` (agrees with `recomputeDegrees?`
on every topological, overflow-free circuit). -/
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

def userMaxDegreeFrom (degrees : Array Nat) (zeros : Array Nat) : Nat :=
  zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0

/-- Analytically derive maximum grouped LogUp constraint degree
(`crates/stark-key/src/lib.rs:852-874`). -/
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

def pushU32LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 8) &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 16) &&& 0xFF).toUInt8
  buf.push ((n >>> 24) &&& 0xFF).toUInt8

def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf n) (n >>> 32)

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
        buf := pushU64LE (buf.push 0) v.toNat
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
`BLAKE3_derive_key("multi-stark/v6/vk")`. -/
def computeVkDigest (circuits : Array SysCircuit) : ByteArray :=
  deriveKeyBytes "multi-stark/v6/vk" (vkDigestPreimage circuits)

/-! ## 5. Wire Decoder (Protocol `v6` Dense Format) -/

structure Cursor where
  bytes : ByteArray
  pos : Nat
  deriving Inhabited

abbrev DecodeM := StateT Cursor (Except String)

def readU8 : DecodeM UInt8 := do
  let c ← get
  if h : c.pos < c.bytes.size then
    set { c with pos := c.pos + 1 }
    pure c.bytes[c.pos]
  else
    throw s!"vk: eof: need 1 byte at offset {c.pos}"

def readU16LE : DecodeM Nat := do
  let b0 ← readU8
  let b1 ← readU8
  pure (b0.toNat + (b1.toNat <<< 8))

def readU32LE : DecodeM Nat := do
  let b0 ← readU8
  let b1 ← readU8
  let b2 ← readU8
  let b3 ← readU8
  pure (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))

def readU64LE : DecodeM UInt64 := do
  let lo ← readU32LE
  let hi ← readU32LE
  pure (UInt64.ofNat (lo + (hi <<< 32)))

def readBytes (n : Nat) : DecodeM ByteArray := do
  let c ← get
  if c.pos + n ≤ c.bytes.size then
    set { c with pos := c.pos + n }
    pure (c.bytes.extract c.pos (c.pos + n))
  else
    throw s!"vk: eof: need {n} bytes at offset {c.pos}"

def readArray (n : Nat) (f : DecodeM α) : DecodeM (Array α) := do
  let c ← get
  if n > c.bytes.size - c.pos then
    throw s!"vk: length {n} exceeds remaining {c.bytes.size - c.pos} bytes at offset {c.pos}"
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (← f)
  pure out

def ensureEOF : DecodeM Unit := do
  let c ← get
  unless c.pos == c.bytes.size do
    throw s!"vk: trailing bytes: {c.bytes.size - c.pos} unread at offset {c.pos}"

def readGraphNode (nodeIdx : Nat) : DecodeM GraphNode := do
  let tag ← readU8
  match tag.toNat with
  | 0 =>
    let v ← readU16LE
    pure (.const (UInt64.ofNat v))
  | 1 =>
    let raw ← readU64LE
    if raw.toNat ≤ 0xFFFF then
      throw s!"vk: non-canonical ConstBig encoding for {raw}"
    if raw ≥ GOLDILOCKS_P then
      throw s!"vk: non-canonical Goldilocks constant {raw}"
    pure (.const raw)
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
      throw s!"vk: bad node tag {t}"

def readSysCircuit : DecodeM SysCircuit := do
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

def readStarkSystemRaw : DecodeM StarkSystem := do
  let protoVer ← readU16LE
  unless protoVer == 7 do
    throw s!"vk: unsupported key layout version {protoVer}: layout 7 (Protocol v6, Fp^3, pinning flag) required"
  let extDeg ← readU16LE
  unless extDeg == 3 do
    throw s!"vk: unsupported extension_degree {extDeg}: Fp^3 required"
  let friBatching ← readU16LE
  unless friBatching == 1 do
    throw s!"vk: unsupported fri_batching {friBatching}: Tensor (1) required"
  let vkDigest ← readBytes 32
  let logBlowup ← readU16LE
  let capHeight ← readU16LE
  let logFinalPolyLen ← readU16LE
  let maxLogArity ← readU16LE
  let numQueries ← readU16LE
  let commitPowBits ← readU16LE
  let queryPowBits ← readU16LE
  let stage1Pinning ← readU16LE
  unless stage1Pinning == 0 || stage1Pinning == 1 do
    throw s!"vk: invalid stage_1_pinning flag {stage1Pinning}: expected 0 or 1"
  let params : StarkParams := {
    logBlowup, capHeight, logFinalPolyLen, maxLogArity,
    numQueries, commitPowBits, queryPowBits, stage1Pinning
  }
  let circuitCount ← readU16LE
  let circuits ← readArray circuitCount readSysCircuit
  let preprocessedCommit ← match ← readU8 with
    | 0 => pure none
    | 1 =>
      let capLen ← readU16LE
      let cap ← readArray capLen (readBytes 32)
      unless capLen > 0 && capLen &&& (capLen - 1) == 0 do
        throw s!"vk: preprocessed commitment has {capLen} roots, not a power of two"
      pure (some cap)
    | b => throw s!"vk: bad Option tag {b}"
  let preprocessedIndices ← readArray circuitCount do
    let idx ← readU16LE
    pure (if idx == NO_PREP_INDEX then none else some idx)
  ensureEOF
  pure { vkDigest, params, circuits, preprocessedCommit, preprocessedIndices }

/-- Raw wire decode of a Protocol `v6` verifying key (header tags, canonical constants,
topological nodes, trailer shape, exact EOF). -/
def decodeRaw (bytes : ByteArray) : Except String StarkSystem := do
  let (sys, _) ← readStarkSystemRaw.run { bytes, pos := 0 }
  pure sys

/-! ## 6. Full Structural + Security-Floor Validation -/

def checkCircuitMeta (c : SysCircuit) : Except String Unit := do
  if c.preprocessedHeight == 0 then
    unless c.preprocessedWidth == 0 do
      throw s!"vk: nonzero preprocessed_width {c.preprocessedWidth} with zero preprocessed_height"
  else
    unless c.preprocessedWidth > 0 do
      throw s!"vk: zero preprocessed_width with nonzero preprocessed_height {c.preprocessedHeight}"
    unless c.preprocessedHeight &&& (c.preprocessedHeight - 1) == 0 do
      throw s!"vk: preprocessed_height {c.preprocessedHeight} is not a power of two"
  unless 1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ MAX_LOOKUP_GROUP do
    throw s!"vk: bad lookup group size {c.lookupGroupSize} (expected 1..={MAX_LOOKUP_GROUP})"
  unless c.lookupPrefixLen ≤ c.nodes.size do
    throw s!"vk: lookup_prefix_len {c.lookupPrefixLen} exceeds node_count {c.nodes.size}"

def checkCircuitNodeBounds (c : SysCircuit) : Except String Unit := do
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

def checkCircuitZeroDegrees (c : SysCircuit) (degrees : Array Nat) : Except String Nat := do
  let mut userMaxDeg := 0
  for z in c.zeros do
    let some d := degrees[z]?
      | throw s!"vk: zero node id {z} out of bounds ({c.nodes.size})"
    userMaxDeg := max userMaxDeg d
  pure userMaxDeg

/-- Capped degree sweep matching `Cryptix.CertiFRI.Stark.Admissible.sweepDeg` /
`OuterCompiled.sweepDegCappedLoop` / `crates/stark-key/src/lib.rs::check_quotient_fits`,
with true `.isTransition` degree `1`. Capping at `cap` prevents `Nat` blowup on
adversarial DAGs while preserving exact `< cap` decisions. -/
def sweepDegCapped (cap dcol dsel : Nat) (nodes : Array GraphNode) : Array Nat := Id.run do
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

/-- Check `Graph.quotientFits` for an explicit quotient chunk count `qd` at trace height
`n = 2^k` (`k ∈ 0..=32`): every zero and every lookup group polynomial fits strictly below
`(qd + 1) * n`. -/
def quotientFitsAtWithQd (qd : Nat) (c : SysCircuit) (k : Nat) : Bool := Id.run do
  let n := 2 ^ k
  let cap := (qd + 1) * n
  let degs := sweepDegCapped cap (n - 1) (n - 1) c.nodes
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

/-- `Graph.quotientFits` for an explicit quotient chunk count `qd` over all Goldilocks trace
heights `2^k` (`k ∈ 0..=32`). -/
def quotientFitsWithQd (qd : Nat) (c : SysCircuit) : Bool :=
  allRange 0 (TWO_ADICITY + 1) (quotientFitsAtWithQd qd c)

/-- Check `Graph.quotientFits` at trace height `n = 2^k` (`k ∈ 0..=32`):
every zero and every lookup group polynomial fits strictly below `(quotientDegree + 1) * n`. -/
def quotientFitsAt (c : SysCircuit) (k : Nat) : Bool :=
  quotientFitsAtWithQd c.quotientDegree c k

/-- `Graph.quotientFits` over all Goldilocks trace heights `2^k` (`k ∈ 0..=32`), matching
`Cryptix.CertiFRI.P3/Wire.lean`, `OuterCompiled.quotientFitsLoop32`, and
`crates/stark-key/src/lib.rs::check_quotient_fits`. -/
def quotientFits (c : SysCircuit) : Bool :=
  quotientFitsWithQd c.quotientDegree c

/-- Whether a node is plain in the `Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain` sense
(reads neither a `Stage2` column nor a public input). -/
def GraphNode.isPlainAdmissible : GraphNode → Bool
  | .var .stage2 _ _ => false
  | .publicInput _ => false
  | _ => true

/-- Length of the longest plain prefix of `nodes` (`Admissible.plainPrefixLen`). -/
def plainPrefixLen (nodes : Array GraphNode) : Nat :=
  go 0
where
  go (i : Nat) : Nat :=
    if h : i < nodes.size then
      if nodes[i].isPlainAdmissible then go (i + 1) else i
    else
      nodes.size
  termination_by nodes.size - i

/-- `Admissible.fixedOk`: every circuit without a preprocessed index has `preprocessedWidth == 0`. -/
def admissibleFixedOk (sys : StarkSystem) : Bool :=
  allRange 0 sys.circuits.size fun ci =>
    (sys.preprocessedIndices.getD ci none).isSome ||
      (sys.circuits.getD ci default).preprocessedWidth == 0

/-- `Admissible.heightOk`: no preprocessed trace exceeds `2^(32 - log_blowup)`. -/
def admissibleHeightOk (sys : StarkSystem) : Bool :=
  let maxLogDeg := TWO_ADICITY - sys.params.logBlowup
  sys.circuits.all fun c => decide (Nat.log2 c.preprocessedHeight ≤ maxLogDeg)

/-- `Admissible.lookupsPlainOk`: every lookup multiplicity and argument lies in `plainPrefixLen`. -/
def admissibleLookupsPlainOk (sys : StarkSystem) : Bool :=
  sys.circuits.all fun c =>
    let k := plainPrefixLen c.nodes
    c.lookups.all fun l =>
      decide (l.multiplicity < k) && l.args.all fun a => decide (a < k)

/-- `Cryptix.CertiFRI.Stark.System.admissible`: `fixedOk && heightOk && lookupsPlainOk`. -/
def systemAdmissible (sys : StarkSystem) : Bool :=
  admissibleFixedOk sys && admissibleHeightOk sys && admissibleLookupsPlainOk sys

/-- `Cryptix.CertiFRI.Stark.Admissible.mainWidthOk`: every circuit has at least one main column. -/
def mainWidthOk (sys : StarkSystem) : Bool :=
  sys.circuits.all fun c => decide (0 < c.mainWidth)

/-- `Admissible.zetaDegree` with `sweepDegCapped` saturated at `ROUND_BUDGET + 1` (preserving
exactness of `5 * zetaBound + cosetBound ≤ ROUND_BUDGET` while staying O(|nodes|)). -/
def zetaDegree (c : SysCircuit) (n dcol : Nat) : Nat :=
  let factors := max c.lookupGroupSize 1 + 1
  let maxNode := (sweepDegCapped (ROUND_BUDGET + 1) dcol (n - 1) c.nodes).foldl max 0
  max (factors * max maxNode (max dcol (n - 1))) (n * c.quotientDegree + dcol)

/-- `Admissible.zetaBound`: maximum `zetaDegree` over circuits and `k ∈ 0..=(32 - log_blowup)`.
Since `zetaDegree c (2^k) (2^k)` is monotone non-decreasing in `k`, the maximum is attained at
`k = maxLogDeg`. -/
def zetaBound (sys : StarkSystem) : Nat := Id.run do
  let maxLogDeg := TWO_ADICITY - sys.params.logBlowup
  let n := 2 ^ maxLogDeg
  let mut best := 0
  for c in sys.circuits do
    best := max best (zetaDegree c n n)
  return best

/-- `Admissible.constraintsPlainOk`: every zero root of every circuit lies in `plainPrefixLen`
(reads neither a `Stage2` column nor a `publicInput`). -/
def constraintsPlainOk (sys : StarkSystem) : Bool :=
  sys.circuits.all fun c =>
    let k := plainPrefixLen c.nodes
    c.zeros.all fun z => decide (z < k)

/-- `Admissible.pinningOk` at `p = GOLDILOCKS_P`, `d = 3`, exact preset Johnson list size
`listSize ≥ 2` (`L ∈ {5, 8, 10}`), and key-derived row budgets (`rowsBudgetFor listSize`,
`lookupRowsBudget`), matching `crates/stark-key/src/admission.rs::pinning_ok`. -/
def pinningOkWithListSize (listSize : Nat) (sys : StarkSystem) : Bool :=
  let pairs := listPairs listSize
  if listSize < 2 || pairs == 0 then false
  else
    let maxLogDeg := TWO_ADICITY - sys.params.logBlowup
    let maxLookupLen := sys.circuits.foldl (fun acc c =>
      c.lookups.foldl (fun a l => max a l.args.size) acc) 0
    let lenBound := max MIN_MESSAGE_LEN maxLookupLen
    let rowsBudget := rowsBudgetFor listSize
    let lookupRowsBudget := (ROUND_BUDGET / (2 * lenBound)) - FIXED_ITEMS
    let rowItemBound := FIXED_ITEMS + lookupRowsBudget
    let constraintBound := sys.circuits.foldl (fun acc c =>
      max acc (c.zeros.size + max c.logupGroupCount 1 * 3)) 0
    let zb := zetaBound sys
    let cosetBound := 8 * sys.circuits.size * 2 ^ (maxLogDeg + sys.params.logBlowup)
    let boundsMax :=
      max (max (max sys.circuits.size maxLogDeg) (max MAX_BATCH_SHARDS SHARD_CLAIMS))
        (max BATCH_MESSAGES lenBound)
    decide (listSize * (constraintBound - 1) ≤ ROUND_BUDGET) &&
    decide (listSize * zb + cosetBound ≤ ROUND_BUDGET) &&
    decide (pairs * rowsBudget ≤ ROUND_BUDGET) &&
    decide (2 * rowItemBound ≤ ROUND_BUDGET) &&
    decide (2 * rowItemBound * lenBound ≤ ROUND_BUDGET) &&
    decide (boundsMax < GOLDILOCKS_P.toNat)

/-- `Admissible.pinningOk` at `p = GOLDILOCKS_P`, `d = 3`, `L = 5`, and `Pinned.aiurBoundsOf`,
matching `Ix.Cert.MultiStark.Pinned.keyAdmissionOk` and `crates/stark-key/src/admission.rs`. -/
def pinningOk (sys : StarkSystem) : Bool :=
  let maxLogDeg := TWO_ADICITY - sys.params.logBlowup
  let maxLookupLen := sys.circuits.foldl (fun acc c =>
    c.lookups.foldl (fun a l => max a l.args.size) acc) 0
  let lenBound := max MIN_MESSAGE_LEN maxLookupLen
  let lookupRowsBudget := (ROUND_BUDGET / (2 * lenBound)) - FIXED_ITEMS
  let rowItemBound := FIXED_ITEMS + lookupRowsBudget
  let constraintBound := sys.circuits.foldl (fun acc c =>
    max acc (c.zeros.size + max c.logupGroupCount 1 * 3)) 0
  let zb := zetaBound sys
  let cosetBound := 8 * sys.circuits.size * 2 ^ (maxLogDeg + sys.params.logBlowup)
  let boundsMax :=
    max (max (max sys.circuits.size maxLogDeg) (max MAX_BATCH_SHARDS SHARD_CLAIMS))
      (max BATCH_MESSAGES lenBound)
  decide (PINNED_LIST_SIZE * (constraintBound - 1) ≤ ROUND_BUDGET) &&
  decide (PINNED_LIST_SIZE * zb + cosetBound ≤ ROUND_BUDGET) &&
  decide (PINNED_PAIRS * ROWS_BUDGET ≤ ROUND_BUDGET) &&
  decide (2 * rowItemBound ≤ ROUND_BUDGET) &&
  decide (2 * rowItemBound * lenBound ≤ ROUND_BUDGET) &&
  decide (boundsMax < GOLDILOCKS_P.toNat)

/-- Full pinned key-admission predicate at an explicit Johnson list size `listSize ∈ {5, 8, 10}`. -/
def keyAdmissionOkWithListSize (listSize : Nat) (sys : StarkSystem) : Bool :=
  systemAdmissible sys && pinningOkWithListSize listSize sys && mainWidthOk sys

/-- Full pinned key-admission predicate matching `Ix.Cert.MultiStark.Pinned.keyAdmissionOk` and
`stark_key::admission::admitted_budget`: `System.admissible && Admissible.pinningOk && Admissible.mainWidthOk`. -/
def keyAdmissionOk (sys : StarkSystem) : Bool :=
  systemAdmissible sys && pinningOk sys && mainWidthOk sys

def checkKeyAdmissionWithListSize (listSize : Nat) (sys : StarkSystem) : Except String Unit := do
  unless mainWidthOk sys do
    throw "vk: key admission refused: circuit has main_width == 0 (violates Admissible.mainWidthOk)"
  unless admissibleHeightOk sys do
    throw s!"vk: key admission refused: preprocessed_height exceeds 2^{TWO_ADICITY - sys.params.logBlowup} (violates System.admissible heightOk)"
  unless systemAdmissible sys do
    throw "vk: key admission refused: system fails System.admissible (fixedOk / heightOk / lookupsPlainOk)"
  unless pinningOkWithListSize listSize sys do
    throw s!"vk: key admission refused: system fails Admissible.pinningOk at L={listSize} (exceeds Protocol v6 ROUND_BUDGET)"

def checkKeyAdmission (sys : StarkSystem) : Except String Unit := do
  unless mainWidthOk sys do
    throw "vk: key admission refused: circuit has main_width == 0 (violates Admissible.mainWidthOk)"
  unless admissibleHeightOk sys do
    throw s!"vk: key admission refused: preprocessed_height exceeds 2^{TWO_ADICITY - sys.params.logBlowup} (violates System.admissible heightOk)"
  unless systemAdmissible sys do
    throw "vk: key admission refused: system fails System.admissible (fixedOk / heightOk / lookupsPlainOk)"
  unless pinningOk sys do
    throw "vk: key admission refused: system fails Admissible.pinningOk (exceeds Protocol v6 ROUND_BUDGET)"

/-- Validate every per-circuit invariant enforced by `crates/stark-key/src/lib.rs`
(`decode_circuit`, `check_compiler_contexts`) and `multi-stark/src/system.rs`. -/
def validateCircuit (logBlowup : Nat) (c : SysCircuit) : Except String Unit := do
  checkCircuitMeta c
  unless checkTopological c.nodes do
    throw "vk: circuit graph is not in topological order"
  let degrees ← recomputeDegrees? c.nodes
  checkCircuitNodeBounds c
  let userMaxDeg ← checkCircuitZeroDegrees c degrees
  unless checkLookupsPlain c do
    throw "vk: lookup prefix violation (out-of-prefix lookup root or forbidden node in lookup prefix)"
  checkZerosNoStage2 c
  let lookupDeg := deriveLookupDegree degrees c.lookups c.lookupGroupSize
  let expectedMaxDeg := max userMaxDeg lookupDeg
  unless expectedMaxDeg == c.maxConstraintDegree do
    throw s!"vk: max_constraint_degree {c.maxConstraintDegree} does not match derived {expectedMaxDeg}"
  unless respectsBlowupBudget logBlowup c do
    throw s!"vk: max_constraint_degree {c.maxConstraintDegree} (quotient degree {c.quotientDegree}) exceeds blowup budget 2^{logBlowup}"
  unless quotientFits c do
    throw s!"vk: circuit constraints or lookups do not fit {c.quotientDegree} quotient chunks (quotientFits failed)"

def checkPreprocessedTrailer (sys : StarkSystem) : Except String Unit := do
  unless sys.preprocessedIndices.size == sys.circuits.size do
    throw s!"vk: preprocessed_indices length {sys.preprocessedIndices.size} != circuit count {sys.circuits.size}"
  let mut ranked := 0
  let mut maxPrepLog := 0
  for ci in [0:sys.circuits.size] do
    let some c := sys.circuits[ci]? | throw "vk: internal circuit index out of bounds"
    let some idxOpt := sys.preprocessedIndices[ci]?
      | throw "vk: internal preprocessed index out of bounds"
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

/-- Validate the Protocol `v6` security floor (`Aiur.meetsSecurityFloor` matching
`crates/stark-key/src/security.rs::check`). -/
def checkSecurityFloor (p : StarkParams) : Except String Unit := do
  unless Aiur.meetsSecurityFloor p.toCommitment p.toFri &&
      Aiur.meetsInnerProvedPreset p.toCommitment p.toFri do
    throw s!"vk: FRI/commitment parameters fail Protocol v6 security floor \
      (log_blowup={p.logBlowup}, cap_height={p.capHeight}, \
       log_final_poly_len={p.logFinalPolyLen}, max_log_arity={p.maxLogArity}, \
       num_queries={p.numQueries}, commit_pow={p.commitPowBits}, query_pow={p.queryPowBits})"

/-- Project a `StarkKey.SysCircuit` into the single-source `AdmissionSpec.CircuitView`. -/
def SysCircuit.toAdmissionView (c : SysCircuit) : AdmissionSpec.CircuitView where
  mainWidth := c.mainWidth
  preprocessedHeight := c.preprocessedHeight
  nodes := c.nodes.map fun n => match n with
    | .const v => .const v.toNat
    | .var src off col =>
      let sv : AdmissionSpec.ColSourceView := match src with
        | .preprocessed => .preprocessed
        | .main => .main
        | .stage2 => .stage2
      .var ⟨sv, off == .next, col⟩
    | .publicInput idx => .publicInput idx
    | .isFirstRow => .isFirstRow
    | .isLastRow => .isLastRow
    | .isTransition => .isTransition
    | .add a b => .add a b
    | .sub a b => .sub a b
    | .mul a b => .mul a b
    | .neg a => .neg a
  zeros := c.zeros
  lookups := c.lookups.map fun lk => ⟨lk.multiplicity, lk.args⟩

/-- Canonical segmented `<ROM:w>` width verifier (delegated directly to `AdmissionSpec`). -/
def circuitMemsegWidth? (c : SysCircuit) : Option Nat :=
  AdmissionSpec.circuitMemsegWidth? c.toAdmissionView

/-- True iff `c` is a non-canonical circuit emitting a forbidden `MEMSEG = 16` lookup (Beta-31 V1). -/
def circuitHasForbiddenMemseg (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasForbiddenMemseg c.toAdmissionView

/-- True iff any circuit in `sys` carries a forbidden non-canonical `MEMSEG = 16` lookup
(delegated directly to `AdmissionSpec.systemHasForbiddenMemseg`, closing F58 V1 & F59 V3b). -/
def systemHasForbiddenMemseg (sys : StarkSystem) : Bool :=
  AdmissionSpec.systemHasForbiddenMemseg (sys.circuits.map SysCircuit.toAdmissionView)

/-- Validate all structural and security-floor invariants of a decoded `StarkSystem`. -/
def validateSystem (sys : StarkSystem) : Except String Unit := do
  unless sys.params.stage1Pinning == 1 do
    throw s!"vk: unsupported stage_1_pinning {sys.params.stage1Pinning}: production Protocol v6 keys require stage_1_pinning=1"
  checkSecurityFloor sys.params
  unless sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: commit proof of work of {sys.params.commitPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  unless sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: query proof of work of {sys.params.queryPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  sys.circuits.toList.forM (validateCircuit sys.params.logBlowup)
  let computed := computeVkDigest sys.circuits
  unless sys.vkDigest == computed do
    throw "vk: vk_digest mismatch: serialized header digest does not match decoded circuits"
  checkPreprocessedTrailer sys
  unless constraintsPlainOk sys do
    throw "vk: constraint zeros fail Admissible.constraintsPlainOk (read stage-2 column or public input)"
  checkKeyAdmission sys
  if systemHasForbiddenMemseg sys then
    throw "vk: non-canonical circuit contains forbidden MEMSEG = 16 lookup"

/-- Validate the **pinned Endpoint 1** Protocol `v6` security floor and return its exact CertiFRI
Johnson list size `L ∈ {8, 10}` (`balanced` → `8`, `compact`/`ultraZk` → `10`). Explicitly rejects
pinned `ep1Fast` `(4, 8, 3, 62, 0, 24)` (`Cryptix.CertiFRI.Stark.Preset.pinned .fast = false`), matching
Rust `stark_key::security::check_with_shape_pinned`. -/
def checkEp1PinnedSecurityFloor (p : StarkParams) : Except String Nat := do
  unless Aiur.meetsEp1SecurityFloor p.toCommitment p.toFri &&
      Aiur.meetsEp1PinnedProvedPreset p.toCommitment p.toFri do
    throw s!"vk: FRI/commitment parameters fail pinned Endpoint 1 Protocol v6 preset \
      (log_blowup={p.logBlowup}, cap_height={p.capHeight}, \
       log_final_poly_len={p.logFinalPolyLen}, max_log_arity={p.maxLogArity}, \
       num_queries={p.numQueries}, commit_pow={p.commitPowBits}, query_pow={p.queryPowBits}; \
       only pinned balanced L=8 and compact/ultraZk L=10 are admitted, ep1Fast is unpinned-only)"
  match Aiur.pinnedListSize? p.toCommitment p.toFri with
  | some listSize => pure listSize
  | none =>
    throw "vk: pinned Endpoint 1 key has no admitted CertiFRI Johnson list size"

/-- Validate all structural, pinned-EP1 preset (`L ∈ {8, 10}`), `vk_digest`, trailer,
`constraintsPlainOk`, and `keyAdmissionOkWithListSize L` invariants of a decoded `StarkSystem`. -/
def validateSystemPinnedEp1 (sys : StarkSystem) : Except String Unit := do
  unless sys.params.stage1Pinning == 1 do
    throw s!"vk: unsupported stage_1_pinning={sys.params.stage1Pinning}: production Protocol v6 keys require stage_1_pinning=1"
  let listSize ← checkEp1PinnedSecurityFloor sys.params
  unless sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: commit proof of work of {sys.params.commitPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  unless sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: query proof of work of {sys.params.queryPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  sys.circuits.toList.forM (validateCircuit sys.params.logBlowup)
  let computed := computeVkDigest sys.circuits
  unless sys.vkDigest == computed do
    throw "vk: vk_digest mismatch: serialized header digest does not match decoded circuits"
  checkPreprocessedTrailer sys
  unless constraintsPlainOk sys do
    throw "vk: constraint zeros fail Admissible.constraintsPlainOk (read stage-2 column or public input)"
  checkKeyAdmissionWithListSize listSize sys
  if systemHasForbiddenMemseg sys then
    throw "vk: non-canonical circuit contains forbidden MEMSEG = 16 lookup"

/-- Pure-Lean, zero-FFI **pinned Endpoint 1** Protocol `v6` verifying-key validator returning the
decoded `StarkSystem` and its 32-byte raw BLAKE3 content digest (`hashBytes bytes`). Enforces
`stage_1_pinning = 1`, `Aiur.meetsEp1PinnedProvedPreset` (`balanced` `L=8` / `ultraZk` `L=10`,
rejecting pinned `ep1Fast`), `constraintsPlainOk`, and `keyAdmissionOkWithListSize L`. -/
def validateV6PinnedEp1WithSystem (bytes : ByteArray) : Except String (StarkSystem × ByteArray) := do
  let sys ← decodeRaw bytes
  validateSystemPinnedEp1 sys
  pure (sys, hashBytes bytes)

/-- Pure-Lean, zero-FFI **pinned Endpoint 1** Protocol `v6` verifying-key validator, returning
the 32-byte raw BLAKE3 content digest (`hashBytes bytes`). -/
def validateV6PinnedEp1 (bytes : ByteArray) : Except String ByteArray := do
  let (_, digest) ← validateV6PinnedEp1WithSystem bytes
  pure digest

/-- Pure-Lean, zero-FFI Protocol `v6` verifying-key validator returning the decoded
`StarkSystem` and its 32-byte raw BLAKE3 content digest (`hashBytes bytes`). -/
def validateV6WithSystem (bytes : ByteArray) : Except String (StarkSystem × ByteArray) := do
  let sys ← decodeRaw bytes
  validateSystem sys
  pure (sys, hashBytes bytes)

/-- Aiur LogUp `ROM` channel tag (`AdmissionSpec.ROM_CHANNEL`). -/
def ROM_CHANNEL : Nat := AdmissionSpec.ROM_CHANNEL

/-- Aiur LogUp `MEMSEG` channel tag (`AdmissionSpec.MEMSEG_CHANNEL`). -/
def MEMSEG_CHANNEL : Nat := AdmissionSpec.MEMSEG_CHANNEL

/-- True iff `c` has `preprocessedHeight > 0` and at least one lookup whose `args` transitively
reference a `Main` column (delegated directly to `AdmissionSpec`). -/
def circuitHasPrepMainArgLookup (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasPrepMainArgLookup c.toAdmissionView

/-- True iff `c` carries an unsegmented ROM / witness-valued preprocessed lookup (delegated
directly to `AdmissionSpec`, closing F31/F34/F40/`#437`). -/
def circuitHasUnsegmentedRomPull (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasUnsegmentedRomPull c.toAdmissionView

/-- True iff any circuit in `sys` is an unsegmented ROM / witness-valued fixed-address circuit
(delegated directly to `AdmissionSpec`). -/
def systemHasUnsegmentedRom (sys : StarkSystem) : Bool :=
  sys.circuits.any circuitHasUnsegmentedRomPull

/-- True iff `c` has an unsafe external `--dynamic-vk` weight shape (Finding 61 Vector 1,
delegated directly to `AdmissionSpec`). -/
def circuitHasDynamicVkUnsafeWeight (c : SysCircuit) : Bool :=
  AdmissionSpec.circuitHasDynamicVkUnsafeWeight c.toAdmissionView

/-- True iff any circuit in `sys` has an unsafe external `--dynamic-vk` weight shape
(Finding 61 Vector 1). -/
def systemHasDynamicVkUnsafeWeight (sys : StarkSystem) : Bool :=
  sys.circuits.any circuitHasDynamicVkUnsafeWeight

/-- Pure-Lean, zero-FFI Protocol `v6` verifying-key validator (exact drop-in replacement
for `rs_stark_key_validate_v6`), returning the 32-byte raw BLAKE3 content digest
(`hashBytes bytes`, matching Shape-17 `ext_vk_addr`). -/
def validateV6 (bytes : ByteArray) : Except String ByteArray := do
  let (_, digest) ← validateV6WithSystem bytes
  pure digest

/-- Pure-Lean, zero-FFI Protocol `v6` **Shape-17 external dynamic verifying-key** validator
(Finding 17A Vector 2 + Finding 61 Vector 1): enforces every `validateV6` invariant, rejects
any verifying key containing an unsegmented ROM or witness-valued fixed-address circuit
(`systemHasUnsegmentedRom sys = true`), and rejects any circuit with an unsafe external dynamic
VK weight shape (`systemHasDynamicVkUnsafeWeight sys = true`). -/
def validateExternalDynamicVkV6 (bytes : ByteArray) : Except String ByteArray :=
  match validateV6WithSystem bytes with
  | .error e => .error e
  | .ok (sys, digest) =>
    if systemHasUnsegmentedRom sys then
      .error "vk: external dynamic VK rejected: contains unsegmented ROM or witness-valued fixed-address circuit (unsafe for multi-shard Shape-17 aggr_dynamic_link)"
    else if systemHasDynamicVkUnsafeWeight sys then
      .error "vk: external dynamic VK rejected: contains unsafe CALL/ROM lookup weight shape (excess per-row send sum, non-canonical pull, or multi-lane preprocessed pull)"
    else
      .ok digest

/-! ## 7. Soundness Theorems (Zero `sorry`, Zero Extra Axioms) -/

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

private theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a; cases b
  exact congrArg ByteArray.mk (eq_of_beq h)

/-- Every circuit accepted by `validateCircuit` satisfies `Topological`, `LookupsPlain`,
the PCS blowup degree budget `quotientDegree ≤ 2 ^ logBlowup`, and `quotientFits`. -/
theorem validateCircuit_sound {logBlowup : Nat} {c : SysCircuit}
    (h : validateCircuit logBlowup c = .ok ()) :
    c.Topological ∧ c.LookupsPlain ∧ c.quotientDegree ≤ 2 ^ logBlowup ∧ quotientFits c = true := by
  unfold validateCircuit at h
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
  have hlp : checkLookupsPlain c = true := by
    cases hl : checkLookupsPlain c with
    | true => rfl
    | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h4
      cases h4
  simp only [hlp, ↓reduceIte] at h4
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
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
  simp only [hbb, ↓reduceIte] at h5
  have hqf : quotientFits c = true := by
    cases hq : quotientFits c with
    | true => rfl
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h5
      cases h5
  exact ⟨checkTopological_sound htopo, checkLookupsPlain_sound hlp,
    (respectsBlowupBudget_iff logBlowup c).mp hbb, hqf⟩

private theorem checkKeyAdmissionWithListSize_sound {listSize : Nat} {sys : StarkSystem}
    (h : checkKeyAdmissionWithListSize listSize sys = .ok ()) :
    keyAdmissionOkWithListSize listSize sys = true := by
  unfold checkKeyAdmissionWithListSize at h
  have hmw : mainWidthOk sys = true := by
    cases hm : mainWidthOk sys with
    | true => rfl
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hmw, ↓reduceIte] at h
  have hht : admissibleHeightOk sys = true := by
    cases hh : admissibleHeightOk sys with
    | true => rfl
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hht, ↓reduceIte] at h
  have hadm : systemAdmissible sys = true := by
    cases ha : systemAdmissible sys with
    | true => rfl
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hadm, ↓reduceIte] at h
  have hpin : pinningOkWithListSize listSize sys = true := by
    cases hp : pinningOkWithListSize listSize sys with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
      cases h
  simp [keyAdmissionOkWithListSize, hadm, hpin, hmw]

/-- Every `StarkSystem` accepted by `validateSystemPinnedEp1` has `stage1Pinning = 1`, meets the
pinned Endpoint 1 security floor and proved preset (`balanced` `L=8` or `ultraZk` `L=10`,
explicitly rejecting pinned `ep1Fast`), has a verified canonical `vk_digest`, satisfies
`constraintsPlainOk` and `keyAdmissionOkWithListSize listSize` at its exact preset `listSize`,
and every circuit in it satisfies `Topological`, `LookupsPlain`, `quotientDegree ≤ 2^logBlowup`,
and `quotientFits`. -/
theorem validateSystemPinnedEp1_sound {sys : StarkSystem}
    (h : validateSystemPinnedEp1 sys = .ok ()) :
    sys.params.stage1Pinning = 1 ∧
    Aiur.meetsEp1SecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
    Aiur.meetsEp1PinnedProvedPreset sys.params.toCommitment sys.params.toFri = true ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    constraintsPlainOk sys = true ∧
    (∃ listSize, Aiur.pinnedListSize? sys.params.toCommitment sys.params.toFri = some listSize ∧
      keyAdmissionOkWithListSize listSize sys = true) ∧
    ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧
      c.quotientDegree ≤ 2 ^ sys.params.logBlowup ∧ quotientFits c = true := by
  unfold validateSystemPinnedEp1 at h
  have hpin : (sys.params.stage1Pinning == 1) = true := by
    cases hp : (sys.params.stage1Pinning == 1) with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hpin, ↓reduceIte] at h
  obtain ⟨listSize, hfloor, h1⟩ := except_bind_ok h
  have hfl : Aiur.meetsEp1SecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
      Aiur.meetsEp1PinnedProvedPreset sys.params.toCommitment sys.params.toFri = true ∧
      Aiur.pinnedListSize? sys.params.toCommitment sys.params.toFri = some listSize := by
    unfold checkEp1PinnedSecurityFloor at hfloor
    cases hf : (Aiur.meetsEp1SecurityFloor sys.params.toCommitment sys.params.toFri &&
        Aiur.meetsEp1PinnedProvedPreset sys.params.toCommitment sys.params.toFri) with
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at hfloor
      cases hfloor
    | true =>
      simp only [hf, ↓reduceIte] at hfloor
      simp only [Bool.and_eq_true] at hf
      cases hl : Aiur.pinnedListSize? sys.params.toCommitment sys.params.toFri with
      | none =>
        simp only [hl, throw, throwThe, MonadExceptOf.throw] at hfloor
        cases hfloor
      | some l =>
        simp only [hl, pure, Except.pure, Except.ok.injEq] at hfloor
        subst hfloor
        exact ⟨hf.1, hf.2, rfl⟩
  have hcp : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hc : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hc
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hcp, ↓reduceIte] at h1
  have hqp : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hq : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hq
    · simp only [hq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hqp, ↓reduceIte] at h1
  obtain ⟨_, hcs, h2⟩ := except_bind_ok h1
  have hvk : (sys.vkDigest == computeVkDigest sys.circuits) = true := by
    cases hv : (sys.vkDigest == computeVkDigest sys.circuits) with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h2
      cases h2
  simp only [hvk, ↓reduceIte] at h2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  have hplain : constraintsPlainOk sys = true := by
    cases hpl : constraintsPlainOk sys with
    | true => rfl
    | false =>
      simp only [hpl, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h3
      cases h3
  simp only [hplain, ↓reduceIte] at h3
  obtain ⟨_, hka, _⟩ := except_bind_ok h3
  refine ⟨beq_iff_eq.mp hpin, hfl.1, hfl.2.1, byteArray_eq_of_beq hvk, hplain,
    ⟨listSize, hfl.2.2, checkKeyAdmissionWithListSize_sound hka⟩, fun c hc => ?_⟩
  have hmem : c ∈ sys.circuits.toList := Array.mem_toList_iff.mpr hc
  exact validateCircuit_sound (forM_except_ok_forall hcs c hmem)

/-- **End-to-end soundness of `StarkKey.validateV6PinnedEp1`.** -/
theorem validateV6PinnedEp1_sound {bytes digest : ByteArray}
    (h : validateV6PinnedEp1 bytes = .ok digest) :
    digest.size = 32 ∧
    digest = hashBytes bytes ∧
    ∃ sys, decodeRaw bytes = .ok sys ∧
      sys.params.stage1Pinning = 1 ∧
      Aiur.meetsEp1SecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
      Aiur.meetsEp1PinnedProvedPreset sys.params.toCommitment sys.params.toFri = true ∧
      sys.vkDigest = computeVkDigest sys.circuits ∧
      constraintsPlainOk sys = true ∧
      (∃ listSize, Aiur.pinnedListSize? sys.params.toCommitment sys.params.toFri = some listSize ∧
        keyAdmissionOkWithListSize listSize sys = true) ∧
      ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧
        c.quotientDegree ≤ 2 ^ sys.params.logBlowup ∧ quotientFits c = true := by
  unfold validateV6PinnedEp1 validateV6PinnedEp1WithSystem at h
  obtain ⟨⟨sys, d⟩, hsysd, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  obtain ⟨s, hdec, h1⟩ := except_bind_ok hsysd
  obtain ⟨_, hval, h2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hpin, hfl, hpre, hvk, hpl, hka, hcircs⟩ := validateSystemPinnedEp1_sound hval
  exact ⟨hashBytes_size bytes, rfl, s, hdec, hpin, hfl, hpre, hvk, hpl, hka, hcircs⟩

private theorem checkKeyAdmission_sound {sys : StarkSystem} (h : checkKeyAdmission sys = .ok ()) :
    keyAdmissionOk sys = true := by
  unfold checkKeyAdmission at h
  have hmw : mainWidthOk sys = true := by
    cases hm : mainWidthOk sys with
    | true => rfl
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hmw, ↓reduceIte] at h
  have hht : admissibleHeightOk sys = true := by
    cases hh : admissibleHeightOk sys with
    | true => rfl
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hht, ↓reduceIte] at h
  have hadm : systemAdmissible sys = true := by
    cases ha : systemAdmissible sys with
    | true => rfl
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hadm, ↓reduceIte] at h
  have hpin : pinningOk sys = true := by
    cases hp : pinningOk sys with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
      cases h
  simp [keyAdmissionOk, hadm, hpin, hmw]

/-- Every `StarkSystem` accepted by `validateSystem` meets the Protocol `v6` security floor,
has a verified canonical `vk_digest`, satisfies `keyAdmissionOk` (`System.admissible &&
Admissible.pinningOk && Admissible.mainWidthOk`), and every circuit in it satisfies `Topological`,
`LookupsPlain`, the PCS blowup degree budget, and `quotientFits`. -/
theorem validateSystem_sound {sys : StarkSystem} (h : validateSystem sys = .ok ()) :
    Aiur.meetsSecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    keyAdmissionOk sys = true ∧
    ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧
      c.quotientDegree ≤ 2 ^ sys.params.logBlowup ∧ quotientFits c = true := by
  unfold validateSystem at h
  have hpin : (sys.params.stage1Pinning == 1) = true := by
    cases hp : (sys.params.stage1Pinning == 1) with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hpin, ↓reduceIte] at h
  obtain ⟨_, hfloor, h1⟩ := except_bind_ok h
  have hfl : Aiur.meetsSecurityFloor sys.params.toCommitment sys.params.toFri = true := by
    unfold checkSecurityFloor at hfloor
    cases hf : Aiur.meetsSecurityFloor sys.params.toCommitment sys.params.toFri with
    | true => rfl
    | false =>
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw] at hfloor
      cases hfloor
  have hcp : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hc : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hc
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hcp, ↓reduceIte] at h1
  have hqp : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hq : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hq
    · simp only [hq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hqp, ↓reduceIte] at h1
  obtain ⟨_, hcs, h2⟩ := except_bind_ok h1
  have hvk : (sys.vkDigest == computeVkDigest sys.circuits) = true := by
    cases hv : (sys.vkDigest == computeVkDigest sys.circuits) with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h2
      cases h2
  simp only [hvk, ↓reduceIte] at h2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  have hplain : constraintsPlainOk sys = true := by
    cases hpl : constraintsPlainOk sys with
    | true => rfl
    | false =>
      simp only [hpl, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h3
      cases h3
  simp only [hplain, ↓reduceIte] at h3
  obtain ⟨_, hka, _⟩ := except_bind_ok h3
  refine ⟨hfl, byteArray_eq_of_beq hvk, checkKeyAdmission_sound hka, fun c hc => ?_⟩
  have hmem : c ∈ sys.circuits.toList := Array.mem_toList_iff.mpr hc
  exact validateCircuit_sound (forM_except_ok_forall hcs c hmem)

/-- Every `StarkSystem` accepted by `validateSystem` satisfies exact
`Admissible.constraintsPlainOk` (`∀ c ∈ sys.circuits, ∀ z ∈ c.zeros, z < plainPrefixLen c.nodes`). -/
theorem validateSystem_constraintsPlainOk {sys : StarkSystem} (h : validateSystem sys = .ok ()) :
    constraintsPlainOk sys = true := by
  unfold validateSystem at h
  have hpin : (sys.params.stage1Pinning == 1) = true := by
    cases hp : (sys.params.stage1Pinning == 1) with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hpin, ↓reduceIte] at h
  obtain ⟨_, _, h1⟩ := except_bind_ok h
  have hcp : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hc : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hc
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hcp, ↓reduceIte] at h1
  have hqp : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hq : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hq
    · simp only [hq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hqp, ↓reduceIte] at h1
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  have hvk : (sys.vkDigest == computeVkDigest sys.circuits) = true := by
    cases hv : (sys.vkDigest == computeVkDigest sys.circuits) with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h2
      cases h2
  simp only [hvk, ↓reduceIte] at h2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  cases hpl : constraintsPlainOk sys with
  | true => rfl
  | false =>
    simp only [hpl, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h3
    cases h3

/-- Every verifying key accepted by `validateV6` decodes to a `StarkSystem` satisfying exact
`Admissible.constraintsPlainOk`. -/
theorem validateV6_constraintsPlainOk {bytes digest : ByteArray} (h : validateV6 bytes = .ok digest) :
    ∃ sys, decodeRaw bytes = .ok sys ∧ constraintsPlainOk sys = true := by
  unfold validateV6 validateV6WithSystem at h
  obtain ⟨⟨sys, d⟩, hsysd, _⟩ := except_bind_ok h
  obtain ⟨s, hdec, h1⟩ := except_bind_ok hsysd
  obtain ⟨_, hval, _⟩ := except_bind_ok h1
  exact ⟨s, hdec, validateSystem_constraintsPlainOk hval⟩

/-- **End-to-end soundness of `StarkKey.validateV6`:**
whenever `validateV6 bytes = .ok digest`, `digest` is the exact 32-byte pure-Lean BLAKE3
digest of `bytes`, and `bytes` decodes cleanly to a Protocol `v6` `StarkSystem` satisfying
the 128-bit security floor, canonical `vk_digest`, `keyAdmissionOk`, topological DAG order,
lookup-prefix isolation, PCS blowup degree budget, and `quotientFits`. -/
theorem validateV6_sound {bytes digest : ByteArray} (h : validateV6 bytes = .ok digest) :
    digest.size = 32 ∧
    digest = hashBytes bytes ∧
    ∃ sys, decodeRaw bytes = .ok sys ∧
      Aiur.meetsSecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
      sys.vkDigest = computeVkDigest sys.circuits ∧
      keyAdmissionOk sys = true ∧
      ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧
        c.quotientDegree ≤ 2 ^ sys.params.logBlowup ∧ quotientFits c = true := by
  unfold validateV6 validateV6WithSystem at h
  obtain ⟨⟨sys, d⟩, hsysd, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  obtain ⟨s, hdec, h1⟩ := except_bind_ok hsysd
  obtain ⟨_, hval, h2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hfl, hvk, hka, hcircs⟩ := validateSystem_sound hval
  exact ⟨hashBytes_size bytes, rfl, s, hdec, hfl, hvk, hka, hcircs⟩

/-! ## 8. Kernel-Checked Negative Controls -/

theorem validateV6_rejects_empty : (validateV6 ByteArray.empty).isOk = false := by
  decide

theorem validateV6_rejects_v5_header :
    (validateV6 ⟨#[5, 0, 3, 0, 1, 0]⟩).isOk = false := by
  decide

theorem validateV6_rejects_layout6_header :
    (validateV6 ⟨#[6, 0, 3, 0, 1, 0]⟩).isOk = false := by
  decide

theorem validateV6_rejects_fp2_header :
    (validateV6 ⟨#[7, 0, 2, 0, 1, 0]⟩).isOk = false := by
  decide

theorem validateV6_rejects_horner_header :
    (validateV6 ⟨#[7, 0, 3, 0, 0, 0]⟩).isOk = false := by
  decide

/-! ## 9. Self-Contained Positive & Tamper Vector Suite -/

def pushU16LE (buf : ByteArray) (n : Nat) : ByteArray :=
  (buf.push (n &&& 0xFF).toUInt8).push ((n >>> 8) &&& 0xFF).toUInt8

/-- Serialize a single-circuit **Endpoint 1** (`lb=4, lfp=8, mla=3, cpow=0`) Protocol `v6`
verifying key with canonical `vk_digest` for unit & adversarial negative testing. -/
def encodeSingleCircuitV6Ep1Vk (c : SysCircuit) (numQueries queryPowBits : Nat)
    (stage1Pinning : Nat := 1) : ByteArray := Id.run do
  let vkDigest := computeVkDigest #[c]
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 7
  buf := pushU16LE buf 3
  buf := pushU16LE buf 1
  buf := buf ++ vkDigest
  buf := pushU16LE buf 4
  buf := pushU16LE buf 0
  buf := pushU16LE buf 8
  buf := pushU16LE buf 3
  buf := pushU16LE buf numQueries
  buf := pushU16LE buf 0
  buf := pushU16LE buf queryPowBits
  buf := pushU16LE buf stage1Pinning
  buf := pushU16LE buf 1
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
        buf := pushU64LE (buf.push 1) v.toNat
    | .publicInput idx =>
      buf := (buf.push 2).push idx.toUInt8
    | .isFirstRow => buf := buf.push 3
    | .isLastRow => buf := buf.push 4
    | .isTransition => buf := buf.push 5
    | .add a b => buf := pushU16LE (pushU16LE (buf.push 6) a) b
    | .sub a b => buf := pushU16LE (pushU16LE (buf.push 7) a) b
    | .mul a b => buf := pushU16LE (pushU16LE (buf.push 8) a) b
    | .neg a => buf := pushU16LE (buf.push 9) a
    | .var .preprocessed .current col => buf := pushU16LE (buf.push 10) col
    | .var .preprocessed .next col => buf := pushU16LE (buf.push 11) col
    | .var .main .current col => buf := pushU16LE (buf.push 12) col
    | .var .main .next col => buf := pushU16LE (buf.push 13) col
    | .var .stage2 .current col => buf := pushU16LE (buf.push 14) col
    | .var .stage2 .next col => buf := pushU16LE (buf.push 15) col
  buf := pushU16LE buf c.zeros.size
  for z in c.zeros do
    buf := pushU16LE buf z
  buf := pushU16LE buf c.lookups.size
  for l in c.lookups do
    buf := pushU16LE buf l.multiplicity
    buf := pushU16LE buf l.args.size
    for a in l.args do
      buf := pushU16LE buf a
  if c.preprocessedHeight > 0 then
    buf := buf.push 1
    buf := pushU16LE buf 1
    buf := buf ++ ⟨Array.replicate 32 0x11⟩
    buf := pushU16LE buf 0
  else
    buf := buf.push 0
    buf := pushU16LE buf NO_PREP_INDEX
  return buf

/-- Serialize a single-circuit Protocol `v6` verifying key with canonical `vk_digest`
and default 128-bit floor parameters (`log_blowup`, `cap_height = 0`, `num_queries = 128`,
`query_pow = 20`, `stage_1_pinning = 1`) for unit & adversarial negative testing. -/
def encodeSingleCircuitV6Vk (c : SysCircuit) (logBlowup : Nat := 2) (numQueries : Nat := 128) :
    ByteArray := Id.run do
  let vkDigest := computeVkDigest #[c]
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 7
  buf := pushU16LE buf 3
  buf := pushU16LE buf 1
  buf := buf ++ vkDigest
  buf := pushU16LE buf logBlowup
  buf := pushU16LE buf 0
  buf := pushU16LE buf 0
  buf := pushU16LE buf 1
  buf := pushU16LE buf numQueries
  buf := pushU16LE buf 0
  buf := pushU16LE buf 20
  buf := pushU16LE buf 1
  buf := pushU16LE buf 1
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
        buf := pushU64LE (buf.push 1) v.toNat
    | .publicInput idx =>
      buf := (buf.push 2).push idx.toUInt8
    | .isFirstRow => buf := buf.push 3
    | .isLastRow => buf := buf.push 4
    | .isTransition => buf := buf.push 5
    | .add a b => buf := pushU16LE (pushU16LE (buf.push 6) a) b
    | .sub a b => buf := pushU16LE (pushU16LE (buf.push 7) a) b
    | .mul a b => buf := pushU16LE (pushU16LE (buf.push 8) a) b
    | .neg a => buf := pushU16LE (buf.push 9) a
    | .var .preprocessed .current col => buf := pushU16LE (buf.push 10) col
    | .var .preprocessed .next col => buf := pushU16LE (buf.push 11) col
    | .var .main .current col => buf := pushU16LE (buf.push 12) col
    | .var .main .next col => buf := pushU16LE (buf.push 13) col
    | .var .stage2 .current col => buf := pushU16LE (buf.push 14) col
    | .var .stage2 .next col => buf := pushU16LE (buf.push 15) col
  buf := pushU16LE buf c.zeros.size
  for z in c.zeros do
    buf := pushU16LE buf z
  buf := pushU16LE buf c.lookups.size
  for l in c.lookups do
    buf := pushU16LE buf l.multiplicity
    buf := pushU16LE buf l.args.size
    for a in l.args do
      buf := pushU16LE buf a
  if c.preprocessedHeight > 0 then
    buf := buf.push 1
    buf := pushU16LE buf 1
    buf := buf ++ ⟨Array.replicate 32 0x11⟩
    buf := pushU16LE buf 0
  else
    buf := buf.push 0
    buf := pushU16LE buf NO_PREP_INDEX
  return buf

/-- Construct a valid minimal Protocol `v6` verifying key with one constrained circuit
(`main_width = 2`, `x * y - 1 = 0`, 1 lookup, `max_constraint_degree = 2`) and one
preprocessed table circuit (`preprocessed_width = 1`, `preprocessed_height = 4`, ranked 0). -/
def sampleValidV6Vk (numQueries : Nat := 128) (stage1Pinning : Nat := 1) : ByteArray := Id.run do
  let c0 : SysCircuit := {
    mainWidth := 2
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 3
    nodes := #[
      .var .main .current 0,     -- 0: deg 1
      .var .main .current 1,     -- 1: deg 1
      .const 1,                  -- 2: deg 0 (CALL_CHANNEL / multiplicity = 1)
      .mul 0 1,                  -- 3: deg 2
      .sub 3 2                   -- 4: deg 2
    ]
    zeros := #[4]
    lookups := #[{ multiplicity := 2, args := #[2, 1] }]
  }
  let c1 : SysCircuit := {
    mainWidth := 1
    preprocessedWidth := 1
    preprocessedHeight := 4
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 1
    nodes := #[.var .preprocessed .current 0]
    zeros := #[]
    lookups := #[]
  }
  let vkDigest := computeVkDigest #[c0, c1]
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 7          -- key layout version
  buf := pushU16LE buf 3          -- extension_degree
  buf := pushU16LE buf 1          -- fri_batching = Tensor
  buf := buf ++ vkDigest          -- 32-byte vk_digest
  buf := pushU16LE buf 2          -- log_blowup
  buf := pushU16LE buf 0          -- cap_height
  buf := pushU16LE buf 0          -- log_final_poly_len
  buf := pushU16LE buf 1          -- max_log_arity
  buf := pushU16LE buf numQueries -- num_queries
  buf := pushU16LE buf 0          -- commit_pow
  buf := pushU16LE buf 20         -- query_pow
  buf := pushU16LE buf stage1Pinning -- stage_1_pinning
  buf := pushU16LE buf 2          -- circuit_count
  -- circuit 0
  buf := pushU16LE buf 2          -- main_width
  buf := pushU16LE buf 0          -- prep_width
  buf := pushU32LE buf 0          -- prep_height
  buf := pushU16LE buf 2          -- max_constraint_degree
  buf := buf.push 1               -- lookup_group_size
  buf := pushU16LE buf 5          -- node_count
  buf := pushU16LE buf 3          -- lookup_prefix_len
  buf := pushU16LE (buf.push 12) 0  -- 0: Var(Main, Current, 0)
  buf := pushU16LE (buf.push 12) 1  -- 1: Var(Main, Current, 1)
  buf := pushU16LE (buf.push 0) 1   -- 2: ConstSmall(1)
  buf := pushU16LE (pushU16LE (buf.push 8) 0) 1  -- 3: Mul(0, 1)
  buf := pushU16LE (pushU16LE (buf.push 7) 3) 2  -- 4: Sub(3, 2)
  buf := pushU16LE buf 1          -- zero_count
  buf := pushU16LE buf 4          -- zero[0] = 4
  buf := pushU16LE buf 1          -- lookup_count
  buf := pushU16LE buf 2          -- mult = 2 (ConstSmall(1))
  buf := pushU16LE buf 2          -- arg_count = 2
  buf := pushU16LE buf 2          -- arg[0] = 2 (CALL_CHANNEL = 1)
  buf := pushU16LE buf 1          -- arg[1] = 1 (Var(Main, Current, 1))
  -- circuit 1
  buf := pushU16LE buf 1          -- main_width
  buf := pushU16LE buf 1          -- prep_width
  buf := pushU32LE buf 4          -- prep_height
  buf := pushU16LE buf 1          -- max_constraint_degree
  buf := buf.push 1               -- lookup_group_size
  buf := pushU16LE buf 1          -- node_count
  buf := pushU16LE buf 1          -- lookup_prefix_len
  buf := pushU16LE (buf.push 10) 0  -- Var(Preprocessed, Current, 0)
  buf := pushU16LE buf 0          -- zero_count
  buf := pushU16LE buf 0          -- lookup_count
  -- trailer: preprocessed commit Some([32B zero digest]), indices [0xFFFF, 0]
  buf := buf.push 1
  buf := pushU16LE buf 1
  buf := buf ++ ⟨Array.replicate 32 0x11⟩
  buf := pushU16LE buf NO_PREP_INDEX
  buf := pushU16LE buf 0
  return buf

/-- Pure-Lean self-test covering valid v6 VK acceptance, multi-chunk BLAKE3 parity against
`Blake3.Pure.hash` across chunk/block boundaries (`0, 63, 64, 65, 1024, 1025, 2048, 2500` B),
and tamper/downgrade/context-violation rejections. -/
def runSelfTests : Except String Unit := do
  -- 1. Multi-chunk BLAKE3 parity against Blake3.Pure.hash
  for n in [0, 63, 64, 65, 1024, 1025, 2048, 2500] do
    let bs : ByteArray := ⟨(List.range n).map (fun i => UInt8.ofNat ((i * 37 + 13) % 256)) |>.toArray⟩
    unless hashBytes bs == (Blake3.Pure.hash bs).val do
      throw s!"hashBytes diverged from Blake3.Pure.hash at length {n}"
  -- 2. Valid 2-circuit Protocol v6 VK (constrained + preprocessed)
  let good := sampleValidV6Vk 128
  let d ← validateV6 good
  unless d == hashBytes good && d.size == 32 do
    throw "sampleValidV6Vk digest mismatch"
  unless d == (Blake3.Pure.hash good).val do
    throw "hashBytes diverges from Blake3.Pure.hash"
  -- 3. Tampered vk_digest (byte 6) must fail
  let tamperedDigest := good.set! 6 (good.get! 6 ^^^ 0x01)
  if (validateV6 tamperedDigest).isOk then
    throw "accepted tampered vk_digest"
  -- 4. Below Protocol v6 floor (v5 default 100 queries) and unpinned (stage_1_pinning=0) must fail
  let belowFloor := sampleValidV6Vk 100
  if (validateV6 belowFloor).isOk then
    throw "accepted below-floor numQueries = 100"
  let unpinned := sampleValidV6Vk 128 0
  if (validateV6 unpinned).isOk then
    throw "accepted unpinned stage_1_pinning = 0"
  -- 5. Trailing byte & truncated byte must fail
  if (validateV6 (good.push 0)).isOk then
    throw "accepted trailing byte"
  if (validateV6 (good.extract 0 (good.size - 1))).isOk then
    throw "accepted truncated key"
  -- 6. Stage2 in lookup prefix & Stage2 reachable from zeros must fail
  let cBadPrefix : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .stage2 .current 0], zeros := #[], lookups := #[]
  }
  if (validateCircuit 2 cBadPrefix).isOk then
    throw "accepted Stage2 node inside lookup prefix"
  let cBadZeros : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0, .neg 0], zeros := #[1], lookups := #[]
  }
  if (validateCircuit 2 cBadZeros).isOk then
    throw "accepted Stage2 node reachable from zeros"
  -- 7. Blowup budget exceeded (degree 6 -> quotientDegree 8 > 2^2 = 4) must fail
  let cOverBlowup : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 6, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[
      .var .main .current 0,  -- 0: deg 1
      .mul 0 0,               -- 1: deg 2
      .mul 1 1,               -- 2: deg 4
      .mul 2 1                -- 3: deg 6
    ],
    zeros := #[3], lookups := #[]
  }
  if (validateCircuit 2 cOverBlowup).isOk then
    throw "accepted circuit exceeding PCS blowup budget 2^2"
  -- 8. Non-canonical ConstBig (<= 0xFFFF and >= GOLDILOCKS_P) must fail
  let smallBig : ByteArray := ⟨#[1, 0xFF, 0xFF, 0, 0, 0, 0, 0, 0]⟩
  if (readGraphNode 0 |>.run { bytes := smallBig, pos := 0 }).isOk then
    throw "accepted non-canonical ConstBig <= 0xFFFF"
  let gePBig : ByteArray := ⟨#[1, 1, 0, 0, 0, 0xFF, 0xFF, 0xFF, 0xFF]⟩
  if (readGraphNode 0 |>.run { bytes := gePBig, pos := 0 }).isOk then
    throw "accepted non-canonical Goldilocks constant >= p"
  -- 9. Wave 16 Finding 2: all 4 adversarial external-VK attacks must be rejected by validateV6
  -- (a) 65-node isTransition^(2^64) graph (zeros = #[64], maxConstraintDegree = 1)
  let mut transNodes : Array GraphNode := #[.isTransition]
  for i in [0:64] do
    transNodes := transNodes.push (.mul i i)
  let atkTrans := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := transNodes, zeros := #[64], lookups := #[]
  }
  if (validateV6 atkTrans).isOk then
    throw "accepted 65-node isTransition^(2^64) graph (quotientFits bypass)"
  -- (b) main_width == 0
  let atkMain0 := encodeSingleCircuitV6Vk {
    mainWidth := 0, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[], zeros := #[], lookups := #[]
  }
  if (validateV6 atkMain0).isOk then
    throw "accepted main_width == 0 VK (mainWidthOk bypass)"
  -- (c) preprocessed_height = 2^31 at log_blowup = 2 (exceeds 2^(32 - 2) = 2^30)
  let atkPrep31 := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 2 ^ 31,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[], zeros := #[], lookups := #[]
  } 2
  if (validateV6 atkPrep31).isOk then
    throw "accepted preprocessed_height = 2^31 at log_blowup = 2 (heightOk bypass)"
  -- (d) zetaBound > ROUND_BUDGET (32-node dead var^(2^31) chain, zeros = #[])
  let mut zetaNodes : Array GraphNode := #[.var .main .current 0]
  for i in [0:31] do
    zetaNodes := zetaNodes.push (.mul i i)
  let atkZeta := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := zetaNodes, zeros := #[], lookups := #[]
  }
  if (validateV6 atkZeta).isOk then
    throw "accepted zetaBound > ROUND_BUDGET VK (pinningOk bypass)"
  -- 10. Wave 16 Finding 17A Vector 2 & 17B: Shape-17 external dynamic VK admission rejects
  -- unsegmented ROM & Periodic.Compact-style keys while accepting read-only fixed tables
  let atkUnsegRom := encodeSingleCircuitV6Vk {
    mainWidth := 4, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 6,
    nodes := #[
      .const 2, .const 1, .var .main .current 0, .var .main .current 1,
      .var .main .current 2, .neg 4
    ],
    zeros := #[], lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }]
  }
  unless (validateV6 atkUnsegRom).isOk do
    throw "standalone validateV6 rejected valid single-shard unsegmented-ROM key"
  if (validateExternalDynamicVkV6 atkUnsegRom).isOk then
    throw "validateExternalDynamicVkV6 accepted unsegmented-ROM external VK"
  let atkPeriodicCompact := encodeSingleCircuitV6Vk {
    mainWidth := 2, preprocessedWidth := 4, preprocessedHeight := 16,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 8,
    nodes := #[
      .const 0, .var .preprocessed .current 0, .var .preprocessed .current 2,
      .var .preprocessed .current 3, .var .main .current 0, .var .main .current 1,
      .mul 1 4, .sub 0 6
    ],
    zeros := #[], lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }]
  }
  if (validateExternalDynamicVkV6 atkPeriodicCompact).isOk then
    throw "validateExternalDynamicVkV6 accepted Periodic.Compact-style external VK"
  let okFixedTable := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 2, preprocessedHeight := 16,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 5,
    nodes := #[
      .const 3, .var .preprocessed .current 0, .var .preprocessed .current 1,
      .var .main .current 0, .neg 3
    ],
    zeros := #[], lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }]
  }
  unless (validateExternalDynamicVkV6 okFixedTable).isOk do
    throw "validateExternalDynamicVkV6 rejected read-only fixed-table external VK"
  -- 11. Wave 17 Finding 20 / 18A: pinned EP1 validation (`balanced` L=8, `ultraZk` L=10,
  -- rejecting pinned `ep1Fast`, unpinned keys, `mainWidth=0`, `prepHeight=2^29`, `Stage2`-in-zeros,
  -- and exact L=5/L=8/L=10 `zetaBound` drift controls).
  let ep1Simple : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .main .current 0], zeros := #[], lookups := #[]
  }
  unless (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk ep1Simple 58 28 1)).isOk do
    throw "validateV6PinnedEp1 rejected valid pinned balanced (L=8) VK"
  unless (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk ep1Simple 55 30 1)).isOk do
    throw "validateV6PinnedEp1 rejected valid pinned compact/ultraZk (L=10) VK"
  if (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk ep1Simple 62 24 1)).isOk then
    throw "validateV6PinnedEp1 accepted pinned ep1Fast (Preset.pinned .fast = false)"
  if (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk ep1Simple 58 28 0)).isOk then
    throw "validateV6PinnedEp1 accepted unpinned balanced (stage_1_pinning = 0)"
  if (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk { ep1Simple with mainWidth := 0, nodes := #[], lookupPrefixLen := 0 } 58 28 1)).isOk then
    throw "validateV6PinnedEp1 accepted mainWidth = 0"
  if (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk { ep1Simple with preprocessedWidth := 1, preprocessedHeight := 2 ^ 29 } 58 28 1)).isOk then
    throw "validateV6PinnedEp1 accepted preprocessedHeight = 2^29 > 2^(32 - 4)"
  -- Exact L=8 vs L=10 `zetaBound` drift control: degree `11 * 2^28` passes L=8 (`balanced`),
  -- fails L=10 (`ultraZk`); degree `15 * 2^28` passes L=5 (wrongly) and fails L=8 (`balanced`).
  let mut driftNodes : Array GraphNode := #[.var .main .current 0]
  for i in [0:28] do
    driftNodes := driftNodes.push (.mul i i) -- node 28: deg 2^28
  driftNodes := driftNodes.push (.mul 28 28) -- node 29: 2 * 2^28
  driftNodes := driftNodes.push (.mul 29 29) -- node 30: 4 * 2^28
  driftNodes := driftNodes.push (.mul 30 30) -- node 31: 8 * 2^28
  driftNodes := driftNodes.push (.mul 31 29) -- node 32: 10 * 2^28
  let deg11Nodes := driftNodes.push (.mul 32 28) -- node 33: 11 * 2^28
  let cDeg11 : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := deg11Nodes, zeros := #[], lookups := #[]
  }
  unless (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk cDeg11 58 28 1)).isOk do
    throw "validateV6PinnedEp1 rejected degree 11*2^28 key valid at L=8 (balanced)"
  if (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk cDeg11 55 30 1)).isOk then
    throw "validateV6PinnedEp1 accepted degree 11*2^28 key exceeding L=10 (ultraZk) budget"
  let deg15Nodes := driftNodes.push (.mul 31 30) |>.push (.mul 33 29) |>.push (.mul 34 28) -- 15 * 2^28
  let cDeg15 : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := deg15Nodes, zeros := #[], lookups := #[]
  }
  if (validateV6PinnedEp1 (encodeSingleCircuitV6Ep1Vk cDeg15 58 28 1)).isOk then
    throw "validateV6PinnedEp1 accepted degree 15*2^28 key exceeding L=8 (balanced) budget"
  -- 12. Wave 17 Finding 30: exact `Admissible.constraintsPlainOk` on `validateV6` and
  -- `validateExternalDynamicVkV6` (rejecting BOTH `Public(_)` in `zeros` AND unused
  -- `Public`/`Stage2` nodes placed before a plain zero root).
  let f30PublicInZerosVk := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .main .current 0, .publicInput 6, .sub 0 1],
    zeros := #[2], lookups := #[]
  }
  if (validateV6 f30PublicInZerosVk).isOk then
    throw "validateV6 accepted Public(6) in zeros (Finding 30 regression)"
  if (validateExternalDynamicVkV6 f30PublicInZerosVk).isOk then
    throw "validateExternalDynamicVkV6 accepted Public(6) in zeros (Finding 30 regression)"
  let f30UnusedPublicBeforeZeroVk := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.publicInput 0, .var .main .current 0],
    zeros := #[1], lookups := #[]
  }
  if (validateV6 f30UnusedPublicBeforeZeroVk).isOk then
    throw "validateV6 accepted unused Public(0) before plain zero root (Finding 30 regression)"
  if (validateExternalDynamicVkV6 f30UnusedPublicBeforeZeroVk).isOk then
    throw "validateExternalDynamicVkV6 accepted unused Public(0) before plain zero root (Finding 30 regression)"
  let f30UnusedStage2BeforeZeroVk := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0, .var .main .current 0],
    zeros := #[1], lookups := #[]
  }
  if (validateV6 f30UnusedStage2BeforeZeroVk).isOk then
    throw "validateV6 accepted unused Stage2(0) before plain zero root (Finding 30 regression)"
  if (validateExternalDynamicVkV6 f30UnusedStage2BeforeZeroVk).isOk then
    throw "validateExternalDynamicVkV6 accepted unused Stage2(0) before plain zero root (Finding 30 regression)"
  let f30PlainZeroTrailingPublicVk := encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .main .current 0, .publicInput 0],
    zeros := #[0], lookups := #[]
  }
  unless (validateV6 f30PlainZeroTrailingPublicVk).isOk do
    throw "validateV6 rejected valid plain zero root followed by trailing unused Public(0)"
  unless (validateExternalDynamicVkV6 f30PlainZeroTrailingPublicVk).isOk do
    throw "validateExternalDynamicVkV6 rejected valid plain zero root followed by trailing unused Public(0)"
  pure ()

/-- Soundness of `validateExternalDynamicVkV6`: any accepted external dynamic VK passes
`validateV6` and satisfies `systemHasUnsegmentedRom sys = false` and
`systemHasDynamicVkUnsafeWeight sys = false`. -/
theorem validateExternalDynamicVkV6_sound {bytes digest : ByteArray}
    (h : validateExternalDynamicVkV6 bytes = .ok digest) :
    validateV6 bytes = .ok digest ∧
      ∃ sys, validateV6WithSystem bytes = .ok (sys, digest) ∧
        systemHasUnsegmentedRom sys = false ∧
        systemHasDynamicVkUnsafeWeight sys = false := by
  unfold validateExternalDynamicVkV6 at h
  cases hv : validateV6WithSystem bytes with
  | error e => simp [hv] at h
  | ok sd =>
    rcases sd with ⟨sys, d⟩
    simp only [hv] at h
    by_cases hu : systemHasUnsegmentedRom sys = true
    · simp [hu] at h
    · have huf : systemHasUnsegmentedRom sys = false := Bool.eq_false_iff.mpr hu
      by_cases hw : systemHasDynamicVkUnsafeWeight sys = true
      · simp [huf, hw] at h
      · have hwf : systemHasDynamicVkUnsafeWeight sys = false := Bool.eq_false_iff.mpr hw
        simp only [huf, hwf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h
        refine ⟨?_, sys, rfl, huf, hwf⟩
        unfold validateV6
        change (Except.bind (validateV6WithSystem bytes) fun x => pure x.2) = .ok d
        rw [hv]
        rfl

/-! ## 8. Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512`, Layout 8 & Layout 9) Full Key Decoder & Validator -/

/-- Public-input width in base coordinates for Protocol `v7` `Fp^5` (`4 * 5`). -/
def LOOKUP_NUM_PUBLICS_V7 : Nat := 20

/-- `⌊3 * p^5 / (4 * 2^261)⌋` for Goldilocks `p`: a round of `x` points out of `p^5` stays
within the Protocol `v7` / `v7-zk` 128-bit QROM-Q1 RBR budget `(3/4) / 2^261` iff
`x ≤ V7_ROUND_BUDGET` (`crates/aiur/src/trace/stark/v7.rs::V7_ROUND_BUDGET`). -/
def V7_ROUND_BUDGET : Nat := 432345563724251136

/-- Conservative Protocol `v7` / `v7-zk` Johnson list size (`L = 14`, `C(14, 2) = 91`),
matching `crates/aiur/src/trace/stark/v7.rs`, `MultiStark/FixedIxvmKey.lean`, and
`MultiStark/Modules/V7/{SystemDeserializeV7,BatchVerifierV7}.lean` 1:1. -/
def V7_MAX_LIST_SIZE : Nat := 14
def V7_MAX_PINNED_PAIRS : Nat := 91

/-- Maximum per-circuit lookup count (`2^24`). -/
def MAX_CIRCUIT_LOOKUPS_V7 : Nat := 1 <<< 24

/-- Sharp QROM-Q1 `max_log_degree` cap for Protocol `v7` / `v7-zk`, matching
`stark_key::security::v7_max_log_degree`:
- `logBlowup = 3`: `25` transparent, `24` ZK;
- `logBlowup = 4`: `23` transparent, `22` ZK;
- any other `logBlowup`: `0` (unsupported). -/
def v7MaxLogDegree (logBlowup : Nat) (isZk : Bool) : Nat :=
  match logBlowup with
  | 3 => if isZk then 24 else 25
  | 4 => if isZk then 22 else 23
  | _ => 0

/-- Protocol `v7` / `v7-zk` Johnson list size `L` (`14` for admitted `logBlowup ∈ {3, 4}`,
`0` otherwise), matching Rust `V7_MAX_LIST_SIZE`. -/
def v7ListSize (logBlowup : Nat) : Nat :=
  if logBlowup == 3 || logBlowup == 4 then V7_MAX_LIST_SIZE else 0

/-- Protocol `v7` / `v7-zk` pinned Johnson pair count `C(L, 2)` (`91` for admitted
`logBlowup ∈ {3, 4}`, `0` otherwise), matching Rust `V7_MAX_PINNED_PAIRS`. -/
def v7Pairs (logBlowup : Nat) : Nat :=
  if logBlowup == 3 || logBlowup == 4 then V7_MAX_PINNED_PAIRS else 0

/-- Next power of two `≥ max(maxConstraintDegree, 1)`, matching `Circuit::quotient_degree_for(true)`. -/
def SysCircuit.zkQuotientDegree (c : SysCircuit) : Nat :=
  let n := max c.maxConstraintDegree 1
  if n ≤ 1 then 1 else 1 <<< (Nat.log2 (n - 1) + 1)

/-- Stage-2 lookup trace width in base coordinates for Protocol `v7` `Fp^5`. -/
def SysCircuit.stage2WidthV7 (c : SysCircuit) : Nat :=
  max c.logupGroupCount 1 * 5

/-- Total folded constraint count for Protocol `v7` `Fp^5`. -/
def SysCircuit.constraintCountV7 (c : SysCircuit) : Nat :=
  c.zeros.size + max c.logupGroupCount 1 * 5

/-- Out-of-domain polynomial degree bound at `ζ` for Protocol `v7` (`isZk = false`) or
`v7-zk` (`isZk = true`), matching `Admissible.zetaDegree` / `AdmissibleZk.zetaDegreeMasked`
and Rust `crates/aiur/src/trace/stark/v7.rs::v7_zeta_degree`. -/
def zetaDegreeV7 (isZk : Bool) (c : SysCircuit) (n : Nat) : Nat :=
  let dcol := if isZk then 2 * n else n
  let dmask := if isZk then 2 * n else 0
  let dsel := n - 1
  let factors := max c.lookupGroupSize 1 + 1
  let maxNode := (sweepDegCapped (V7_ROUND_BUDGET + 1) dcol dsel c.nodes).foldl max 0
  let boundary := max dcol (dsel + dmask)
  let folded := factors * max maxNode boundary
  let qdEff := if isZk then 2 * c.zkQuotientDegree else c.quotientDegree
  max folded (n * qdEff + dcol)

/-- Protocol `v7` / `v7-zk` `zetaBound` at `maxLogDeg = v7MaxLogDegree logBlowup isZk`. -/
def zetaBoundV7 (isZk : Bool) (sys : StarkSystem) : Nat := Id.run do
  let maxLogDeg := v7MaxLogDegree sys.params.logBlowup isZk
  let n := 2 ^ maxLogDeg
  let mut best := 0
  for c in sys.circuits do
    best := max best (zetaDegreeV7 isZk c n)
  return best

/-- Protocol `v7` / `v7-zk` excluded coset point bound, matching `Admissible.cosetBound`
(`isZk = false`), `AdmissibleZk.cosetBoundZk` (`isZk = true`), and Rust `v7_coset_bound`. -/
def cosetBoundV7 (isZk : Bool) (sys : StarkSystem) : Nat :=
  let maxLogDeg := v7MaxLogDegree sys.params.logBlowup isZk
  if isZk then
    8 * (sys.circuits.size + 1) * 2 ^ (maxLogDeg + 1 + sys.params.logBlowup)
  else
    8 * sys.circuits.size * 2 ^ (maxLogDeg + sys.params.logBlowup)

/-- Minimum admissible trace log-height blinding lower bound for Protocol `v7-zk` (`extDegree = 5`),
matching `Cryptix.CertiFRI.Stark.minZkLogDegree numQueries 5 maxLogArity` and Rust
`multi_stark::p3_adapter::zk::min_zk_log_degree(numQueries, 5, maxLogArity)`:
enforces `minLogDegree ≤ 31` and `numQueries * 2 ^ max maxLogArity 1 + 2 * 5 ≤ 2 ^ minLogDegree`
(giving floor `12` at `q = 187, mla = 4`, rejecting `0..11` fail-closed). -/
def v7ZkMinLogDegreeOk (numQueries maxLogArity minLogDegree : Nat) : Bool :=
  let effLogArity := max maxLogArity 1
  let reqRows := numQueries * (1 <<< effLogArity) + 2 * 5
  decide (minLogDegree ≤ 31) && decide (reqRows ≤ (1 <<< minLogDegree))

/-- Protocol `v7` / `v7-zk` height admissibility: `v7MaxLogDegree > 0`, every circuit has
`Nat.log2 preprocessedHeight ≤ v7MaxLogDegree`, and when `isZk = true`,
`minLogDegree ≤ v7MaxLogDegree`, `v7ZkMinLogDegreeOk numQueries maxLogArity minLogDegree`,
and every nonzero `preprocessedHeight ≥ 2 ^ minLogDegree`. -/
def admissibleHeightOkV7 (isZk : Bool) (sys : StarkSystem) : Bool :=
  let maxLogDeg := v7MaxLogDegree sys.params.logBlowup isZk
  decide (0 < maxLogDeg) &&
    (!isZk || decide (sys.params.minLogDegree ≤ maxLogDeg)) &&
    (!isZk || (decide (sys.params.maxLogArity ≤ 31) &&
      v7ZkMinLogDegreeOk sys.params.numQueries sys.params.maxLogArity sys.params.minLogDegree)) &&
    sys.circuits.all fun c =>
      decide (Nat.log2 c.preprocessedHeight ≤ maxLogDeg) &&
      (!isZk || c.preprocessedHeight == 0 ||
        decide (2 ^ sys.params.minLogDegree ≤ c.preprocessedHeight))

/-- Protocol `v7` / `v7-zk` `System.admissible`: `fixedOk && heightOkV7 && lookupsPlainOk`. -/
def systemAdmissibleV7 (isZk : Bool) (sys : StarkSystem) : Bool :=
  admissibleFixedOk sys && admissibleHeightOkV7 isZk sys && admissibleLookupsPlainOk sys

/-- Protocol `v7` / `v7-zk` QROM-Q1 `Admissible.pinningOk` over `Goldilocks^5` (`d = 5`),
using `V7_ROUND_BUDGET`, `v7ListSize`/`v7Pairs`, `constraintCountV7` (`* 5`), and ZK
`zetaBoundV7`/`cosetBoundV7` (matching `crates/aiur/src/trace/stark/v7.rs::check_v7_admission` 1:1). -/
def pinningOkV7 (isZk : Bool) (sys : StarkSystem) : Bool :=
  let listSize := v7ListSize sys.params.logBlowup
  let pairs := v7Pairs sys.params.logBlowup
  let maxLogDeg := v7MaxLogDegree sys.params.logBlowup isZk
  if listSize < 2 || pairs == 0 || maxLogDeg == 0 then false
  else
    let maxLookupLen := sys.circuits.foldl (fun acc c =>
      c.lookups.foldl (fun a l => max a l.args.size) acc) 0
    let lenBound := max MIN_MESSAGE_LEN maxLookupLen
    let rowsBudget := min (V7_ROUND_BUDGET / pairs) AdmissionSpec.MAX_BATCH_ROWS
    let maxItems := min (V7_ROUND_BUDGET / (2 * lenBound)) (GOLDILOCKS_P.toNat - 1)
    let lookupRowsBudget := maxItems - FIXED_ITEMS
    let rowItemBound := FIXED_ITEMS + lookupRowsBudget
    let constraintBound := sys.circuits.foldl (fun acc c => max acc c.constraintCountV7) 0
    let zb := zetaBoundV7 isZk sys
    let cb := cosetBoundV7 isZk sys
    let boundsMax :=
      max (max (max sys.circuits.size maxLogDeg) (max MAX_BATCH_SHARDS SHARD_CLAIMS))
        (max BATCH_MESSAGES lenBound)
    decide (0 < lookupRowsBudget) &&
    decide (listSize * (constraintBound - 1) ≤ V7_ROUND_BUDGET) &&
    decide (listSize * zb + cb ≤ V7_ROUND_BUDGET) &&
    decide (pairs * rowsBudget ≤ V7_ROUND_BUDGET) &&
    decide (2 * rowItemBound ≤ V7_ROUND_BUDGET) &&
    decide (2 * rowItemBound * lenBound ≤ V7_ROUND_BUDGET) &&
    decide (rowItemBound < GOLDILOCKS_P.toNat) &&
    decide (boundsMax < GOLDILOCKS_P.toNat)

/-- Full Protocol `v7` / `v7-zk` pinned key-admission predicate:
`systemAdmissibleV7 && pinningOkV7 && mainWidthOk`. -/
def keyAdmissionOkV7 (isZk : Bool) (sys : StarkSystem) : Bool :=
  systemAdmissibleV7 isZk sys && pinningOkV7 isZk sys && mainWidthOk sys

/-- Enforce Protocol `v7` / `v7-zk` key admission (`mainWidthOk`, `admissibleHeightOkV7`,
`systemAdmissibleV7`, and `pinningOkV7` against `V7_ROUND_BUDGET`). -/
def checkKeyAdmissionV7 (isZk : Bool) (sys : StarkSystem) : Except String Unit := do
  unless mainWidthOk sys do
    throw "vk: key admission refused: circuit has main_width == 0 (violates Admissible.mainWidthOk)"
  unless admissibleHeightOkV7 isZk sys do
    throw s!"vk: key admission refused: preprocessed_height exceeds 2^{v7MaxLogDegree sys.params.logBlowup isZk} (violates System.admissible heightOk)"
  unless systemAdmissibleV7 isZk sys do
    throw "vk: key admission refused: system fails System.admissible (fixedOk / heightOk / lookupsPlainOk)"
  unless pinningOkV7 isZk sys do
    throw s!"vk: key admission refused: system fails Admissible.pinningOk at L={v7ListSize sys.params.logBlowup} (exceeds Protocol v7 V7_ROUND_BUDGET)"

/-- Canonical byte preimage hashed by Protocol `v7` / `v7-zk` (`Fp^5`, binomial `w = 3`)
matching `Ix.Cert.MultiStark.V7PureVerifier.v7VkDigestPreimage` and Rust `multi-stark`. -/
def vkDigestPreimageV7 (circuits : Array SysCircuit) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  -- EF::D = 5 (u64 LE), EF::MODULUS = Binomial(3) (tag = 1 u8, w = 3 u64 LE)
  buf := pushU64LE buf 5
  buf := buf.push 1
  buf := pushU64LE buf 3
  buf := pushU64LE buf circuits.size
  for c in circuits do
    let degrees := sweepDegreesTotal c.nodes
    let userMaxDeg := userMaxDegreeFrom degrees c.zeros
    buf := pushU64LE buf c.mainWidth
    buf := pushU64LE buf c.preprocessedWidth
    buf := pushU64LE buf c.preprocessedHeight
    buf := pushU64LE buf c.lookups.size
    buf := pushU64LE buf c.stage2WidthV7
    buf := pushU64LE buf LOOKUP_NUM_PUBLICS_V7
    buf := pushU64LE buf c.lookupGroupSize
    buf := pushU64LE buf c.constraintCountV7
    buf := pushU64LE buf c.maxConstraintDegree
    buf := pushU64LE buf c.lookupPrefixLen
    buf := pushU32LE buf userMaxDeg
    buf := pushU64LE buf c.nodes.size
    for node in c.nodes do
      match node with
      | .const v =>
        buf := pushU64LE (buf.push 0) v.toNat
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

/-- Canonical 64-byte `BLAKE2b-512` `vkDigest64` for Protocol `v7` (`isZk = false`) or
`v7-zk` (`isZk = true`). -/
def computeVkDigestV7 (isZk : Bool) (circuits : Array SysCircuit) : ByteArray :=
  let dom : Ix.Cert.V7.V7Domain := if isZk then .v7ZkVerifyingKey else .v7VerifyingKey
  (dom.hashBytes (vkDigestPreimageV7 circuits)).toBytes

/-- Wire decoder for dense Pure Protocol `v7` (layout `8`) and optional `v7-zk` (layout `9`)
verifying keys. Explicitly rejects retired Protocol `v6` (layout `6`/`7`, `extDeg = 3`) and
enforces exact EOF with zero trailing bytes. Returns `(isZk, StarkSystem)`. -/
def readStarkSystemRawV7 (allowZk : Bool := false) : DecodeM (Bool × StarkSystem) := do
  let protoVer ← readU16LE
  let extDeg ← readU16LE
  let friBatching ← readU16LE
  if protoVer == 6 || protoVer == 7 || extDeg == 3 then
    throw s!"vk: Protocol v6 (Fp^3 BLAKE3, layout {protoVer}, extDegree={extDeg}) was retired in Ix 0.6.0; Pure Protocol v7 requires layout 8 (Fp^5)"
  let isZk ← match protoVer with
    | 8 => pure false
    | 9 =>
      if allowZk then pure true
      else throw "vk: expected transparent Protocol v7 verifying key (layout 8), got v7-zk (layout 9)"
    | v => throw s!"vk: unsupported key layout version {v} (expected 8 for Pure Protocol v7)"
  unless extDeg == 5 do
    throw s!"vk: unsupported extension_degree {extDeg}: Protocol v7 requires Fp^5 (5)"
  unless friBatching == 1 do
    throw s!"vk: unsupported fri_batching {friBatching}: Tensor (1) required"
  let vkDigest ← readBytes 64
  let logBlowup ← readU16LE
  let capHeight ← readU16LE
  let logFinalPolyLen ← readU16LE
  let maxLogArity ← readU16LE
  let numQueries ← readU16LE
  let commitPowBits ← readU16LE
  let queryPowBits ← readU16LE
  let stage1Pinning ← readU16LE
  unless stage1Pinning == 1 do
    throw s!"vk: Protocol v7 requires stage_1_pinning=1, got {stage1Pinning}"
  let minLogDegree ←
    if isZk then
      let fixedOuterShape ← readU16LE
      let randomizerWidth ← readU16LE
      let mld ← readU16LE
      unless fixedOuterShape == 1 do
        throw s!"vk: Protocol v7-zk requires fixed_outer_shape=1, got {fixedOuterShape}"
      unless randomizerWidth ≥ 8 do
        throw s!"vk: Protocol v7-zk requires randomizer_width>=8, got {randomizerWidth}"
      let maxV7LogDeg := v7MaxLogDegree logBlowup true
      unless maxV7LogDeg > 0 && mld ≤ maxV7LogDeg do
        throw s!"vk: Protocol v7-zk minLogDegree {mld} out of range for logBlowup {logBlowup} (max {maxV7LogDeg})"
      unless maxLogArity ≤ 31 && v7ZkMinLogDegreeOk numQueries maxLogArity mld do
        throw s!"vk: Protocol v7-zk minLogDegree {mld} below blinding lower bound for numQueries={numQueries}, maxLogArity={maxLogArity}"
      pure mld
    else
      pure 0
  let params : StarkParams := {
    logBlowup, capHeight, logFinalPolyLen, maxLogArity,
    numQueries, commitPowBits, queryPowBits, stage1Pinning, minLogDegree
  }
  let circuitCount ← readU16LE
  unless circuitCount > 0 do
    throw "vk: Protocol v7 verifying key contains 0 circuits"
  let circuits ← readArray circuitCount readSysCircuit
  let preprocessedCommit ← match ← readU8 with
    | 0 => pure none
    | 1 =>
      let capLen ← readU16LE
      unless capLen == 1 do
        throw s!"vk: Protocol v7 preprocessed commitment requires cap_len=1, got {capLen}"
      let cap ← readArray capLen (readBytes 64)
      pure (some cap)
    | b => throw s!"vk: bad Option tag {b}"
  let preprocessedIndices ← readArray circuitCount do
    let idx ← readU16LE
    pure (if idx == NO_PREP_INDEX then none else some idx)
  ensureEOF
  pure (isZk, { vkDigest, params, circuits, preprocessedCommit, preprocessedIndices })

/-- Raw wire decode of a Pure Protocol `v7` (`layout 8`, or `layout 9` when `allowZk = true`)
verifying key (rejecting retired `v6` layout `6`/`7` fail-closed). -/
def decodeRawV7 (bytes : ByteArray) (allowZk : Bool := false) : Except String StarkSystem := do
  let ((_, sys), _) ← (readStarkSystemRawV7 allowZk).run { bytes, pos := 0 }
  pure sys

def checkCircuitNodeBoundsV7 (c : SysCircuit) : Except String Unit := do
  let s2Width := c.stage2WidthV7
  for node in c.nodes do
    match node with
    | .publicInput idx =>
      unless idx < LOOKUP_NUM_PUBLICS_V7 do
        throw s!"vk: public index {idx} out of bounds ({LOOKUP_NUM_PUBLICS_V7})"
    | .var src _ col =>
      let width := match src with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2Width
      unless col < width do
        throw s!"vk: {repr src} column index {col} out of bounds ({width})"
    | _ => pure ()

/-- Validate a single Protocol `v7` / `v7-zk` (`Fp^5`) circuit's structural, DAG,
lookup-prefix, `Stage2`-isolation, degree, blowup, and `quotientFitsWithQd` invariants. -/
def validateCircuitV7 (logBlowup : Nat) (isZk : Bool) (c : SysCircuit) : Except String Unit := do
  checkCircuitMeta c
  unless c.lookups.size < MAX_CIRCUIT_LOOKUPS_V7 do
    throw s!"vk: circuit lookup count {c.lookups.size} exceeds {MAX_CIRCUIT_LOOKUPS_V7}"
  unless checkTopological c.nodes do
    throw "vk: circuit graph is not in topological order"
  let degrees ← recomputeDegrees? c.nodes
  checkCircuitNodeBoundsV7 c
  let userMaxDeg ← checkCircuitZeroDegrees c degrees
  unless checkLookupsPlain c do
    throw "vk: lookup prefix violation (out-of-prefix lookup root or forbidden node in lookup prefix)"
  checkZerosNoStage2 c
  let lookupDeg := deriveLookupDegree degrees c.lookups c.lookupGroupSize
  let expectedMaxDeg := max userMaxDeg lookupDeg
  unless expectedMaxDeg == c.maxConstraintDegree do
    throw s!"vk: max_constraint_degree {c.maxConstraintDegree} does not match derived {expectedMaxDeg}"
  let qd := if isZk then c.zkQuotientDegree else c.quotientDegree
  unless qd ≤ 2 ^ logBlowup do
    throw s!"vk: max_constraint_degree {c.maxConstraintDegree} (quotient degree {qd}) exceeds blowup budget 2^{logBlowup}"
  unless quotientFitsWithQd qd c do
    throw s!"vk: circuit constraints or lookups do not fit {qd} quotient chunks (quotientFits failed)"

/-- Canonical `Ix.Cert.V7.V7Params` projection of a `StarkParams`. -/
def StarkParams.toV7Params (p : StarkParams) : Ix.Cert.V7.V7Params where
  logBlowup := p.logBlowup
  numQueries := p.numQueries
  commitPowBits := p.commitPowBits
  queryPowBits := p.queryPowBits
  maxLogArity := p.maxLogArity
  logFinalPolyLen := p.logFinalPolyLen
  capHeight := p.capHeight

/-- Validate strict contractive `CDHZ25` 128-bit PQ floor on Protocol `v7` parameters. -/
def checkSecurityFloorV7 (p : StarkParams) : Except String Unit := do
  if p.maxLogArity == 1 then
    throw "vk: legacy non-contractive binary folding (mla=1) was retired in Ix 0.6.0; Pure Protocol v7 requires mla=4, lfp=8 (or mla=3, lfp=8)"
  unless Ix.Cert.V7.meetsCdhz25Floor p.toV7Params do
    throw s!"vk: FRI parameters fail Protocol v7 CDHZ25 128-bit PQ floor \
      (log_blowup={p.logBlowup}, cap_height={p.capHeight}, \
       log_final_poly_len={p.logFinalPolyLen}, max_log_arity={p.maxLogArity}, \
       num_queries={p.numQueries}, commit_pow={p.commitPowBits}, query_pow={p.queryPowBits})"

/-- Validate all structural, `CDHZ25` floor, `vkDigest64`, preprocessed trailer,
`constraintsPlainOk`, `keyAdmissionOkV7`, and forbidden-`MEMSEG` invariants of a decoded
Pure Protocol `v7` / `v7-zk` `StarkSystem`. -/
def validateSystemV7 (isZk : Bool) (sys : StarkSystem) : Except String Unit := do
  unless sys.params.stage1Pinning == 1 do
    throw s!"vk: Protocol v7 requires stage_1_pinning=1, got {sys.params.stage1Pinning}"
  checkSecurityFloorV7 sys.params
  unless sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: commit proof of work of {sys.params.commitPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  unless sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS do
    throw s!"vk: query proof of work of {sys.params.queryPowBits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
  sys.circuits.toList.forM (validateCircuitV7 sys.params.logBlowup isZk)
  let computed := computeVkDigestV7 isZk sys.circuits
  unless sys.vkDigest == computed do
    throw "vk: v7 vk_digest_64 mismatch: serialized header digest does not match decoded circuits"
  checkPreprocessedTrailer sys
  unless constraintsPlainOk sys do
    throw "vk: constraint zeros fail Admissible.constraintsPlainOk (read stage-2 column or public input)"
  checkKeyAdmissionV7 isZk sys
  if systemHasForbiddenMemseg sys then
    throw "vk: non-canonical circuit contains forbidden MEMSEG = 16 lookup"

/-- Pure-Lean, zero-FFI Protocol `v7` (`layout 8`, or `layout 9` when `allowZk = true`)
verifying-key validator returning `(StarkSystem, b2m16Digest64)`. -/
def validateV7WithSystem (bytes : ByteArray) (allowZk : Bool := false) :
    Except String (StarkSystem × ByteArray) := do
  let ((isZk, sys), _) ← (readStarkSystemRawV7 allowZk).run { bytes, pos := 0 }
  validateSystemV7 isZk sys
  pure (sys, (Address.b2m16Pure bytes).hash)

/-- Pure-Lean, zero-FFI Protocol `v7` verifying-key validator returning the 64-byte `B2M16`
content digest `(Address.b2m16Pure bytes).hash`. -/
def validateV7 (bytes : ByteArray) (allowZk : Bool := false) : Except String ByteArray := do
  let (_, digest) ← validateV7WithSystem bytes allowZk
  pure digest

/-- Pure-Lean, zero-FFI Protocol `v7` external dynamic verifying-key validator (replacing
retired `validateExternalDynamicVkV6`): enforces full `validateV7WithSystem` (layout 8, `Fp^5`,
`CDHZ25` floor, `vkDigest64`, `quotientFits`, `Admissible.pinningOk`, `!systemHasForbiddenMemseg`),
rejects unsegmented ROM / witness-valued fixed-address keys (`!systemHasUnsegmentedRom`), and
rejects unsafe CALL/ROM lookup weight shapes (`!systemHasDynamicVkUnsafeWeight`), returning the
64-byte `B2M16` content digest. -/
def validateExternalDynamicVkV7 (bytes : ByteArray) : Except String ByteArray :=
  match validateV7WithSystem bytes false with
  | .error e => .error e
  | .ok (sys, digest) =>
    if systemHasUnsegmentedRom sys then
      .error "vk: external dynamic VK rejected: contains unsegmented ROM or witness-valued fixed-address circuit (unsafe for multi-shard aggr_dynamic_link)"
    else if systemHasDynamicVkUnsafeWeight sys then
      .error "vk: external dynamic VK rejected: contains unsafe CALL/ROM lookup weight shape (excess per-row send sum, non-canonical pull, or multi-lane preprocessed pull)"
    else
      .ok digest

/-- Encode a single-circuit dense Protocol `v7` (`layout 8`, `Fp^5`, `BLAKE2b-512`) verifying
key with valid `vkDigest64` and `CDHZ25` contractive default parameters (`lb=3, mla=4, lfp=8,
q=187, qpow=28, pinning=1`) for pure-Lean unit tests and adversarial controls. -/
def encodeSingleCircuitV7Vk (c : SysCircuit)
    (logBlowup : Nat := 3) (numQueries : Nat := 187)
    (maxLogArity : Nat := 4) (logFinalPolyLen : Nat := 8)
    (queryPowBits : Nat := 28) (stage1Pinning : Nat := 1) : ByteArray := Id.run do
  let vkDigest64 := computeVkDigestV7 false #[c]
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 8              -- layout 8 (Pure Protocol v7)
  buf := pushU16LE buf 5              -- extension_degree = 5 (Fp^5)
  buf := pushU16LE buf 1              -- fri_batching = Tensor
  buf := buf ++ vkDigest64            -- 64-byte BLAKE2b-512 vk_digest_64
  buf := pushU16LE buf logBlowup
  buf := pushU16LE buf 0              -- cap_height = 0
  buf := pushU16LE buf logFinalPolyLen
  buf := pushU16LE buf maxLogArity
  buf := pushU16LE buf numQueries
  buf := pushU16LE buf 0              -- commit_pow = 0
  buf := pushU16LE buf queryPowBits
  buf := pushU16LE buf stage1Pinning
  buf := pushU16LE buf 1              -- circuit_count = 1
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
        buf := pushU64LE (buf.push 1) v.toNat
    | .publicInput idx =>
      buf := (buf.push 2).push idx.toUInt8
    | .isFirstRow => buf := buf.push 3
    | .isLastRow => buf := buf.push 4
    | .isTransition => buf := buf.push 5
    | .add a b => buf := pushU16LE (pushU16LE (buf.push 6) a) b
    | .sub a b => buf := pushU16LE (pushU16LE (buf.push 7) a) b
    | .mul a b => buf := pushU16LE (pushU16LE (buf.push 8) a) b
    | .neg a => buf := pushU16LE (buf.push 9) a
    | .var .preprocessed .current col => buf := pushU16LE (buf.push 10) col
    | .var .preprocessed .next col => buf := pushU16LE (buf.push 11) col
    | .var .main .current col => buf := pushU16LE (buf.push 12) col
    | .var .main .next col => buf := pushU16LE (buf.push 13) col
    | .var .stage2 .current col => buf := pushU16LE (buf.push 14) col
    | .var .stage2 .next col => buf := pushU16LE (buf.push 15) col
  buf := pushU16LE buf c.zeros.size
  for z in c.zeros do
    buf := pushU16LE buf z
  buf := pushU16LE buf c.lookups.size
  for l in c.lookups do
    buf := pushU16LE buf l.multiplicity
    buf := pushU16LE buf l.args.size
    for a in l.args do
      buf := pushU16LE buf a
  if c.preprocessedHeight > 0 then
    buf := buf.push 1
    buf := pushU16LE buf 1
    buf := buf ++ ⟨Array.replicate 64 0x11⟩
    buf := pushU16LE buf 0
  else
    buf := buf.push 0
    buf := pushU16LE buf NO_PREP_INDEX
  return buf

/-- Valid minimal 2-circuit Pure Protocol `v7` (`layout 8`, `Fp^5`, `lb=3, mla=4, lfp=8,
q=187, qpow=28`) verifying key for unit tests. -/
def sampleValidV7FullVk (numQueries : Nat := 187) (stage1Pinning : Nat := 1) : ByteArray := Id.run do
  let c0 : SysCircuit := {
    mainWidth := 2, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 3,
    nodes := #[.var .main .current 0, .var .main .current 1, .const 1, .mul 0 1, .sub 3 2],
    zeros := #[4], lookups := #[{ multiplicity := 2, args := #[2, 1] }]
  }
  let c1 : SysCircuit := {
    mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 4,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .preprocessed .current 0], zeros := #[], lookups := #[]
  }
  let vkDigest64 := computeVkDigestV7 false #[c0, c1]
  let mut buf := ByteArray.empty
  buf := pushU16LE buf 8
  buf := pushU16LE buf 5
  buf := pushU16LE buf 1
  buf := buf ++ vkDigest64
  buf := pushU16LE buf 3
  buf := pushU16LE buf 0
  buf := pushU16LE buf 8
  buf := pushU16LE buf 4
  buf := pushU16LE buf numQueries
  buf := pushU16LE buf 0
  buf := pushU16LE buf 28
  buf := pushU16LE buf stage1Pinning
  buf := pushU16LE buf 2
  -- circuit 0
  buf := pushU16LE buf 2; buf := pushU16LE buf 0; buf := pushU32LE buf 0
  buf := pushU16LE buf 2; buf := buf.push 1; buf := pushU16LE buf 5; buf := pushU16LE buf 3
  buf := pushU16LE (buf.push 12) 0
  buf := pushU16LE (buf.push 12) 1
  buf := pushU16LE (buf.push 0) 1
  buf := pushU16LE (pushU16LE (buf.push 8) 0) 1
  buf := pushU16LE (pushU16LE (buf.push 7) 3) 2
  buf := pushU16LE buf 1; buf := pushU16LE buf 4
  buf := pushU16LE buf 1; buf := pushU16LE buf 2; buf := pushU16LE buf 2
  buf := pushU16LE buf 2; buf := pushU16LE buf 1
  -- circuit 1
  buf := pushU16LE buf 1; buf := pushU16LE buf 1; buf := pushU32LE buf 4
  buf := pushU16LE buf 1; buf := buf.push 1; buf := pushU16LE buf 1; buf := pushU16LE buf 1
  buf := pushU16LE (buf.push 10) 0
  buf := pushU16LE buf 0; buf := pushU16LE buf 0
  -- trailer: 64-byte root, indices [NO_PREP_INDEX, 0]
  buf := buf.push 1; buf := pushU16LE buf 1
  buf := buf ++ ⟨Array.replicate 64 0x11⟩
  buf := pushU16LE buf NO_PREP_INDEX; buf := pushU16LE buf 0
  return buf

private theorem checkCircuitMeta_preprocessedWidth_pos {c : SysCircuit}
    (h : checkCircuitMeta c = .ok ()) :
    c.preprocessedHeight > 0 → c.preprocessedWidth > 0 := by
  intro hpos
  unfold checkCircuitMeta at h
  have hne : (c.preprocessedHeight == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hw : c.preprocessedWidth > 0
  · exact hw
  · simp only [hw, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h

private theorem checkKeyAdmissionV7_sound {isZk : Bool} {sys : StarkSystem}
    (h : checkKeyAdmissionV7 isZk sys = .ok ()) :
    keyAdmissionOkV7 isZk sys = true := by
  unfold checkKeyAdmissionV7 at h
  have hmw : mainWidthOk sys = true := by
    cases hm : mainWidthOk sys with
    | true => rfl
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hmw, ↓reduceIte] at h
  have hht : admissibleHeightOkV7 isZk sys = true := by
    cases hh : admissibleHeightOkV7 isZk sys with
    | true => rfl
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hht, ↓reduceIte] at h
  have hadm : systemAdmissibleV7 isZk sys = true := by
    cases ha : systemAdmissibleV7 isZk sys with
    | true => rfl
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hadm, ↓reduceIte] at h
  have hpin : pinningOkV7 isZk sys = true := by
    cases hp : pinningOkV7 isZk sys with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
      cases h
  simp [keyAdmissionOkV7, hadm, hpin, hmw]

/-- Every circuit accepted by `validateCircuitV7` satisfies `Topological`, `LookupsPlain`,
`preprocessedHeight > 0 → preprocessedWidth > 0`, lookup count `< 2^24`, the PCS blowup degree
budget `qd ≤ 2 ^ logBlowup`, and `quotientFitsWithQd qd c = true` for `qd = if isZk then
c.zkQuotientDegree else c.quotientDegree`. -/
theorem validateCircuitV7_sound {logBlowup : Nat} {isZk : Bool} {c : SysCircuit}
    (h : validateCircuitV7 logBlowup isZk c = .ok ()) :
    c.Topological ∧ c.LookupsPlain ∧
    (c.preprocessedHeight > 0 → c.preprocessedWidth > 0) ∧
    c.lookups.size < MAX_CIRCUIT_LOOKUPS_V7 ∧
    (if isZk then c.zkQuotientDegree else c.quotientDegree) ≤ 2 ^ logBlowup ∧
    quotientFitsWithQd (if isZk then c.zkQuotientDegree else c.quotientDegree) c = true := by
  unfold validateCircuitV7 at h
  obtain ⟨_, hmeta, h0⟩ := except_bind_ok h
  have hlk : c.lookups.size < MAX_CIRCUIT_LOOKUPS_V7 := by
    by_cases hl : c.lookups.size < MAX_CIRCUIT_LOOKUPS_V7
    · exact hl
    · simp only [hl, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h0
      cases h0
  simp only [hlk, ↓reduceIte] at h0
  have htopo : checkTopological c.nodes = true := by
    cases ht : checkTopological c.nodes with
    | true => rfl
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h0
      cases h0
  simp only [htopo, ↓reduceIte] at h0
  obtain ⟨degs, _, h2⟩ := except_bind_ok h0
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨umd, _, h4⟩ := except_bind_ok h3
  have hlp : checkLookupsPlain c = true := by
    cases hl : checkLookupsPlain c with
    | true => rfl
    | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h4
      cases h4
  simp only [hlp, ↓reduceIte] at h4
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  have hdegEq : (max umd (deriveLookupDegree degs c.lookups c.lookupGroupSize) == c.maxConstraintDegree) = true := by
    cases hd : (max umd (deriveLookupDegree degs c.lookups c.lookupGroupSize) == c.maxConstraintDegree) with
    | true => rfl
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h5
      cases h5
  simp only [hdegEq, ↓reduceIte] at h5
  have hbb : (if isZk then c.zkQuotientDegree else c.quotientDegree) ≤ 2 ^ logBlowup := by
    by_cases hb : (if isZk then c.zkQuotientDegree else c.quotientDegree) ≤ 2 ^ logBlowup
    · exact hb
    · simp only [hb, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h5
      cases h5
  simp only [hbb, ↓reduceIte] at h5
  have hqf : quotientFitsWithQd (if isZk then c.zkQuotientDegree else c.quotientDegree) c = true := by
    cases hq : quotientFitsWithQd (if isZk then c.zkQuotientDegree else c.quotientDegree) c with
    | true => rfl
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h5
      cases h5
  exact ⟨checkTopological_sound htopo, checkLookupsPlain_sound hlp,
    checkCircuitMeta_preprocessedWidth_pos hmeta, hlk, hbb, hqf⟩

/-- Every `StarkSystem` accepted by `validateSystemV7` has `stage1Pinning = 1`, clears the
contractive `CDHZ25` 128-bit PQ floor (`Ix.Cert.V7.meetsCdhz25Floor`), matches its canonical
64-byte `BLAKE2b-512` `vkDigest64`, satisfies `constraintsPlainOk`, `keyAdmissionOkV7` (under
`V7_ROUND_BUDGET`), has no forbidden `MEMSEG = 16` lookup, and every circuit satisfies
`validateCircuitV7_sound`. -/
theorem validateSystemV7_sound {isZk : Bool} {sys : StarkSystem}
    (h : validateSystemV7 isZk sys = .ok ()) :
    sys.params.stage1Pinning = 1 ∧
    Ix.Cert.V7.meetsCdhz25Floor sys.params.toV7Params = true ∧
    sys.vkDigest = computeVkDigestV7 isZk sys.circuits ∧
    constraintsPlainOk sys = true ∧
    keyAdmissionOkV7 isZk sys = true ∧
    systemHasForbiddenMemseg sys = false ∧
    ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧
      (c.preprocessedHeight > 0 → c.preprocessedWidth > 0) ∧
      c.lookups.size < MAX_CIRCUIT_LOOKUPS_V7 ∧
      (if isZk then c.zkQuotientDegree else c.quotientDegree) ≤ 2 ^ sys.params.logBlowup ∧
      quotientFitsWithQd (if isZk then c.zkQuotientDegree else c.quotientDegree) c = true := by
  unfold validateSystemV7 at h
  have hpin : (sys.params.stage1Pinning == 1) = true := by
    cases hp : (sys.params.stage1Pinning == 1) with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h
      cases h
  simp only [hpin, ↓reduceIte] at h
  obtain ⟨_, hfloor, h1⟩ := except_bind_ok h
  have hfl : Ix.Cert.V7.meetsCdhz25Floor sys.params.toV7Params = true := by
    unfold checkSecurityFloorV7 at hfloor
    cases hmla : (sys.params.maxLogArity == 1) with
    | true =>
      simp only [hmla, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfloor
      cases hfloor
    | false =>
      simp only [hmla, Bool.false_eq_true, ↓reduceIte] at hfloor
      cases hf : Ix.Cert.V7.meetsCdhz25Floor sys.params.toV7Params with
      | true => rfl
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hfloor
        cases hfloor
  have hcp : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hc : sys.params.commitPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hc
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hcp, ↓reduceIte] at h1
  have hqp : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS := by
    by_cases hq : sys.params.queryPowBits ≤ MAX_PROOF_OF_WORK_BITS
    · exact hq
    · simp only [hq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
      cases h1
  simp only [hqp, ↓reduceIte] at h1
  obtain ⟨_, hcs, h2⟩ := except_bind_ok h1
  have hvk : (sys.vkDigest == computeVkDigestV7 isZk sys.circuits) = true := by
    cases hv : (sys.vkDigest == computeVkDigestV7 isZk sys.circuits) with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h2
      cases h2
  simp only [hvk, ↓reduceIte] at h2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  have hplain : constraintsPlainOk sys = true := by
    cases hpl : constraintsPlainOk sys with
    | true => rfl
    | false =>
      simp only [hpl, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at h3
      cases h3
  simp only [hplain, ↓reduceIte] at h3
  obtain ⟨_, hka, h4⟩ := except_bind_ok h3
  have hnomem : systemHasForbiddenMemseg sys = false := by
    cases hm : systemHasForbiddenMemseg sys with
    | false => rfl
    | true =>
      simp only [hm, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h4
      cases h4
  refine ⟨beq_iff_eq.mp hpin, hfl, byteArray_eq_of_beq hvk, hplain,
    checkKeyAdmissionV7_sound hka, hnomem, fun c hc => ?_⟩
  have hmem : c ∈ sys.circuits.toList := Array.mem_toList_iff.mpr hc
  exact validateCircuitV7_sound (forM_except_ok_forall hcs c hmem)

/-- **End-to-end soundness of `StarkKey.validateV7`:**
whenever `validateV7 bytes allowZk = .ok digest`, `digest` is the exact 64-byte pure-Lean
`B2M16` content digest of `bytes`, and `bytes` decodes cleanly to a Pure Protocol `v7` / `v7-zk`
`StarkSystem` satisfying `stage1Pinning = 1`, the contractive `CDHZ25` 128-bit PQ floor,
canonical 64-byte `vkDigest64`, `constraintsPlainOk`, `keyAdmissionOkV7` (under
`V7_ROUND_BUDGET`), no forbidden `MEMSEG = 16` lookup, and every circuit's topological,
lookup-plain, preprocessed-width, lookup-count, blowup-budget, and `quotientFitsWithQd`
invariants. -/
theorem validateV7_sound {bytes digest : ByteArray} {allowZk : Bool}
    (h : validateV7 bytes allowZk = .ok digest) :
    digest.size = 64 ∧
    digest = (Address.b2m16Pure bytes).hash ∧
    ∃ isZk sys rest, (readStarkSystemRawV7 allowZk).run { bytes, pos := 0 } = .ok ((isZk, sys), rest) ∧
      sys.params.stage1Pinning = 1 ∧
      Ix.Cert.V7.meetsCdhz25Floor sys.params.toV7Params = true ∧
      sys.vkDigest = computeVkDigestV7 isZk sys.circuits ∧
      constraintsPlainOk sys = true ∧
      keyAdmissionOkV7 isZk sys = true ∧
      systemHasForbiddenMemseg sys = false ∧
      ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧
        (c.preprocessedHeight > 0 → c.preprocessedWidth > 0) ∧
        c.lookups.size < MAX_CIRCUIT_LOOKUPS_V7 ∧
        (if isZk then c.zkQuotientDegree else c.quotientDegree) ≤ 2 ^ sys.params.logBlowup ∧
        quotientFitsWithQd (if isZk then c.zkQuotientDegree else c.quotientDegree) c = true := by
  unfold validateV7 validateV7WithSystem at h
  obtain ⟨⟨sys, d⟩, hsysd, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  obtain ⟨⟨⟨isZk, s⟩, rest⟩, hdec, h1⟩ := except_bind_ok hsysd
  obtain ⟨_, hval, h2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hpin, hfl, hvk, hpl, hka, hnomem, hcircs⟩ := validateSystemV7_sound hval
  exact ⟨Address.b2m16Pure_size bytes, rfl, isZk, s, rest, hdec, hpin, hfl, hvk, hpl, hka,
    hnomem, hcircs⟩

/-- Soundness of `validateExternalDynamicVkV7`: any accepted external dynamic `v7` VK passes
`validateV7` and satisfies `systemHasUnsegmentedRom sys = false` and
`systemHasDynamicVkUnsafeWeight sys = false`. -/
theorem validateExternalDynamicVkV7_sound {bytes digest : ByteArray}
    (h : validateExternalDynamicVkV7 bytes = .ok digest) :
    validateV7 bytes false = .ok digest ∧
      ∃ sys, validateV7WithSystem bytes false = .ok (sys, digest) ∧
        systemHasUnsegmentedRom sys = false ∧
        systemHasDynamicVkUnsafeWeight sys = false := by
  unfold validateExternalDynamicVkV7 at h
  cases hv : validateV7WithSystem bytes false with
  | error e => simp [hv] at h
  | ok sd =>
    rcases sd with ⟨sys, d⟩
    simp only [hv] at h
    by_cases hu : systemHasUnsegmentedRom sys = true
    · simp [hu] at h
    · have huf : systemHasUnsegmentedRom sys = false := Bool.eq_false_iff.mpr hu
      by_cases hw : systemHasDynamicVkUnsafeWeight sys = true
      · simp [huf, hw] at h
      · have hwf : systemHasDynamicVkUnsafeWeight sys = false := Bool.eq_false_iff.mpr hw
        simp only [huf, hwf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h
        refine ⟨?_, sys, rfl, huf, hwf⟩
        unfold validateV7
        change (Except.bind (validateV7WithSystem bytes false) fun x => pure x.2) = .ok d
        rw [hv]
        rfl

end Ix.Cert.MultiStark.StarkKey

end
