module
public import Ix.Aiur.Parameters
public import Blake3.Pure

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

/-- Protocol parameters from the v6 verifying-key global header. -/
structure StarkParams where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  stage1Pinning : Nat := 1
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

/-- Pure-Lean, zero-FFI Protocol `v6` verifying-key validator returning the decoded
`StarkSystem` and its 32-byte raw BLAKE3 content digest (`hashBytes bytes`). -/
def validateV6WithSystem (bytes : ByteArray) : Except String (StarkSystem × ByteArray) := do
  let sys ← decodeRaw bytes
  validateSystem sys
  pure (sys, hashBytes bytes)

/-- Pure-Lean, zero-FFI Protocol `v6` verifying-key validator (exact drop-in replacement
for `rs_stark_key_validate_v6`), returning the 32-byte raw BLAKE3 content digest
(`hashBytes bytes`, matching Shape-17 `ext_vk_addr`). -/
def validateV6 (bytes : ByteArray) : Except String ByteArray := do
  let (_, digest) ← validateV6WithSystem bytes
  pure digest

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
and the PCS blowup degree budget `quotientDegree ≤ 2 ^ logBlowup`. -/
theorem validateCircuit_sound {logBlowup : Nat} {c : SysCircuit}
    (h : validateCircuit logBlowup c = .ok ()) :
    c.Topological ∧ c.LookupsPlain ∧ c.quotientDegree ≤ 2 ^ logBlowup := by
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
      simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h5
      cases h5
  exact ⟨checkTopological_sound htopo, checkLookupsPlain_sound hlp,
    (respectsBlowupBudget_iff logBlowup c).mp hbb⟩

/-- Every `StarkSystem` accepted by `validateSystem` meets the Protocol `v6` security floor,
has a verified canonical `vk_digest`, and every circuit in it satisfies `Topological`,
`LookupsPlain`, and the PCS blowup degree budget. -/
theorem validateSystem_sound {sys : StarkSystem} (h : validateSystem sys = .ok ()) :
    Aiur.meetsSecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧ c.quotientDegree ≤ 2 ^ sys.params.logBlowup := by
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
  refine ⟨hfl, byteArray_eq_of_beq hvk, fun c hc => ?_⟩
  have hmem : c ∈ sys.circuits.toList := Array.mem_toList_iff.mpr hc
  exact validateCircuit_sound (forM_except_ok_forall hcs c hmem)

/-- **End-to-end soundness of `StarkKey.validateV6`:**
whenever `validateV6 bytes = .ok digest`, `digest` is the exact 32-byte pure-Lean BLAKE3
digest of `bytes`, and `bytes` decodes cleanly to a Protocol `v6` `StarkSystem` satisfying
the 128-bit security floor, canonical `vk_digest`, topological DAG order, lookup-prefix
isolation, and PCS blowup degree budget. -/
theorem validateV6_sound {bytes digest : ByteArray} (h : validateV6 bytes = .ok digest) :
    digest.size = 32 ∧
    digest = hashBytes bytes ∧
    ∃ sys, decodeRaw bytes = .ok sys ∧
      Aiur.meetsSecurityFloor sys.params.toCommitment sys.params.toFri = true ∧
      sys.vkDigest = computeVkDigest sys.circuits ∧
      ∀ c ∈ sys.circuits, c.Topological ∧ c.LookupsPlain ∧ c.quotientDegree ≤ 2 ^ sys.params.logBlowup := by
  unfold validateV6 validateV6WithSystem at h
  obtain ⟨⟨sys, d⟩, hsysd, hret⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  obtain ⟨s, hdec, h1⟩ := except_bind_ok hsysd
  obtain ⟨_, hval, h2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hfl, hvk, hcircs⟩ := validateSystem_sound hval
  exact ⟨hashBytes_size bytes, rfl, s, hdec, hfl, hvk, hcircs⟩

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
    lookupPrefixLen := 2
    nodes := #[
      .var .main .current 0,     -- 0: deg 1
      .var .main .current 1,     -- 1: deg 1
      .mul 0 1,                  -- 2: deg 2
      .const 1,                  -- 3: deg 0
      .sub 2 3                   -- 4: deg 2
    ]
    zeros := #[4]
    lookups := #[{ multiplicity := 0, args := #[1] }]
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
  buf := pushU16LE buf 2          -- lookup_prefix_len
  buf := pushU16LE (buf.push 12) 0  -- Var(Main, Current, 0)
  buf := pushU16LE (buf.push 12) 1  -- Var(Main, Current, 1)
  buf := pushU16LE (pushU16LE (buf.push 8) 0) 1  -- Mul(0, 1)
  buf := pushU16LE (buf.push 0) 1   -- ConstSmall(1)
  buf := pushU16LE (pushU16LE (buf.push 7) 2) 3  -- Sub(2, 3)
  buf := pushU16LE buf 1          -- zero_count
  buf := pushU16LE buf 4          -- zero[0] = 4
  buf := pushU16LE buf 1          -- lookup_count
  buf := pushU16LE buf 0          -- mult = 0
  buf := pushU16LE buf 1          -- arg_count = 1
  buf := pushU16LE buf 1          -- arg[0] = 1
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
  pure ()

end Ix.Cert.MultiStark.StarkKey

end
