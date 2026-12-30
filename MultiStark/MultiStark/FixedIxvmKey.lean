import MultiStark.Program
import MultiStark.Package
import MultiStark.FunctionGroups
import MultiStark.Modules.FixedIxvmKey
import MultiStark.Modules.V7.FixedIxvmKeyV7
import MultiStark.Modules.V7.AggregateV7Package
import Aiur.Artifact
import Aiur.Trace.Export
import Blake3.Pure
import Cryptix.B2M16
import Cryptix.CertiFRI.P3.V7Transcript

/-! # Export-Time Fixed `IxVM` Verifying-Key Table Builder (`MultiStark.FixedIxvmKey`)

Specializes `MultiStark.aggregateSource` for one concrete Protocol `v6` `IxVM` verifying key
(`kind = 0`) by compiling the `IxVM` constraint graphs, zero roots, lookup tables, circuit
metadata, transcript seed/shape limbs, and optional preprocessed commitment root into
`FixedIxvmKey`'s immutable tables while preserving:

- The exact `allowed_digest` ABI (asserting `ixvm_vk_digest == DIGEST_0..7` in-circuit),
- Generic `SystemDeserialize` / `StarkVerifier` verification for `kind = 1` (recursive
  `ix_aggr` children) and Shape 17 (`aggr_dynamic_link`), and
- `MultiStark.aggregateSource`, `MultiStark.aggregateProgram`, and `MultiStark.recursionSource`
  unchanged.

Every parser and flat-table builder here is total and proof-friendly so `Ix.Cert.Aggr.FixedIxvmKey`
proves exact equivalence against `Ix.Cert.MultiStark.StarkSystem.fromBytes` and lifts AST pins
universally over all valid verifying keys under standard axioms only. -/

namespace MultiStark.FixedIxvmKey

open Aiur

/-- One decoded constraint-graph node (`SystemDeserialize::SysNode`). -/
inductive SysNodeData where
  | const (val : Nat)
  | var (src off col : Nat)
  | publicInput (idx : Nat)
  | isFirstRow
  | isLastRow
  | isTransition
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One decoded lookup (`SystemDeserialize::SysLookup`). -/
structure SysLookupData where
  multiplicity : Nat
  args : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- One decoded circuit (`SystemDeserialize::SysCircuit`). -/
structure SysCircuitData where
  mainWidth : Nat
  preprocessedWidth : Nat
  preprocessedHeight : Nat
  maxConstraintDegree : Nat
  lookupGroupSize : Nat
  lookupPrefixLen : Nat
  nodes : Array SysNodeData
  zeros : Array Nat
  lookups : Array SysLookupData
  deriving DecidableEq, Repr, Inhabited

/-- Number of grouped LogUp accumulator columns: `⌈lookups.size / max 1 lookupGroupSize⌉`. -/
def SysCircuitData.logupGroupCount (c : SysCircuitData) : Nat :=
  let k := max 1 c.lookupGroupSize
  (c.lookups.size + k - 1) / k

/-- Flattened stage-2 base-column width: `max 1 logupGroupCount * 3`. -/
def SysCircuitData.stage2Width (c : SysCircuitData) : Nat :=
  max c.logupGroupCount 1 * 3

/-- Total constraint count folded by `α`: `zeros.size + stage2Width`. -/
def SysCircuitData.constraintCount (c : SysCircuitData) : Nat :=
  c.zeros.size + c.stage2Width

/-- Decoded global Protocol `v6` parameters (`SystemDeserialize::SysParams`). -/
structure SysParamsData where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Complete decoded Protocol `v6` Multi-STARK verifying key matching
`SystemDeserialize::read_system`. -/
structure ParsedIxvmKey where
  vkDigestBytes : ByteArray
  params : SysParamsData
  circuits : Array SysCircuitData
  preprocessedCommit : Option ByteArray
  preprocessedIndices : Array (Option Nat)
  deriving DecidableEq, Inhabited

/-! ## 1. Total Protocol `v6` Binary Decoder (`parseIxvmKey`) -/

def readU8 (bytes : ByteArray) (pos : Nat) : Except String (UInt8 × Nat) :=
  if h : pos < bytes.size then
    .ok (bytes[pos], pos + 1)
  else
    .error s!"fixed ixvm vk: unexpected EOF reading u8 at offset {pos}"

def readU16LE (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (b0, p1) ← readU8 bytes pos
  let (b1, p2) ← readU8 bytes p1
  pure (b0.toNat + 256 * b1.toNat, p2)

def readU32LE (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (lo, p1) ← readU16LE bytes pos
  let (hi, p2) ← readU16LE bytes p1
  pure (lo + 65536 * hi, p2)

def readU64LE (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let (lo, p1) ← readU32LE bytes pos
  let (hi, p2) ← readU32LE bytes p1
  pure (lo + 4294967296 * hi, p2)

def readBytesExact (bytes : ByteArray) (pos n : Nat) : Except String (ByteArray × Nat) :=
  if pos + n ≤ bytes.size then
    .ok (bytes.extract pos (pos + n), pos + n)
  else
    .error s!"fixed ixvm vk: unexpected EOF reading {n} bytes at offset {pos}"

def readNodesGo (bytes : ByteArray) (pos nodeIdx : Nat) :
    Nat → Array SysNodeData → Except String (Array SysNodeData × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (tagB, p1) ← readU8 bytes pos
    let (nd, p2) ← match tagB.toNat with
      | 0 => do
        let (c, p2) ← readU16LE bytes p1
        pure (.const c, p2)
      | 1 => do
        let (c, p2) ← readU64LE bytes p1
        if 65536 ≤ c && c < MultiStark.modulus then
          pure (.const c, p2)
        else
          .error s!"fixed ixvm vk: non-canonical Goldilocks ConstBig {c} at node {nodeIdx}"
      | 2 => do
        let (idxB, p2) ← readU8 bytes p1
        if idxB.toNat < 12 then
          pure (.publicInput idxB.toNat, p2)
        else
          .error s!"fixed ixvm vk: public input index {idxB.toNat} out of bounds at node {nodeIdx}" 
      | 3 => pure (.isFirstRow, p1)
      | 4 => pure (.isLastRow, p1)
      | 5 => pure (.isTransition, p1)
      | 6 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then
          pure (.add a b, p3)
        else
          .error s!"fixed ixvm vk: add child ({a}, {b}) out of topological order at node {nodeIdx}"
      | 7 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then
          pure (.sub a b, p3)
        else
          .error s!"fixed ixvm vk: sub child ({a}, {b}) out of topological order at node {nodeIdx}"
      | 8 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then
          pure (.mul a b, p3)
        else
          .error s!"fixed ixvm vk: mul child ({a}, {b}) out of topological order at node {nodeIdx}"
      | 9 => do
        let (a, p2) ← readU16LE bytes p1
        if a < nodeIdx then
          pure (.neg a, p2)
        else
          .error s!"fixed ixvm vk: neg child {a} out of topological order at node {nodeIdx}"
      | 10 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 0 0 idx, p2)
      | 11 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 0 1 idx, p2)
      | 12 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 1 0 idx, p2)
      | 13 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 1 1 idx, p2)
      | 14 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 2 0 idx, p2)
      | 15 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 2 1 idx, p2)
      | t => .error s!"fixed ixvm vk: unknown SysNode tag {t} at node {nodeIdx}"
    readNodesGo bytes p2 (nodeIdx + 1) rem (acc.push nd)

def readU16sGo (bytes : ByteArray) (pos : Nat) :
    Nat → Array Nat → Except String (Array Nat × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (v, p1) ← readU16LE bytes pos
    readU16sGo bytes p1 rem (acc.push v)

def readLookupsGo (bytes : ByteArray) (pos : Nat) :
    Nat → Array SysLookupData → Except String (Array SysLookupData × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (mid, p1) ← readU16LE bytes pos
    let (ac, p2) ← readU16LE bytes p1
    let (args, p3) ← readU16sGo bytes p2 ac (Array.mkEmpty ac)
    readLookupsGo bytes p3 rem (acc.push { multiplicity := mid, args })

def quotientDegreeOf (md : Nat) : Nat :=
  if md ≤ 2 then 1
  else if md == 3 then 2
  else if md ≤ 5 then 4
  else if md ≤ 9 then 8
  else if md ≤ 17 then 16
  else 32

def validateCircuitData (c : SysCircuitData) : Except String Unit := do
  unless c.mainWidth > 0 do
    .error "fixed ixvm vk: main_width must be positive"
  let ncount := c.nodes.size
  for i in [:c.lookupPrefixLen] do
    match c.nodes[i]? with
    | some (.var src _ _) =>
      if src == 2 then .error "fixed ixvm vk: stage-2 column in lookup prefix"
    | some (.publicInput _) => .error "fixed ixvm vk: public input in lookup prefix"
    | some .isFirstRow | some .isLastRow | some .isTransition =>
      .error "fixed ixvm vk: row selector in lookup prefix"
    | _ => pure ()
  for lk in c.lookups do
    unless lk.multiplicity < c.lookupPrefixLen do
      .error "fixed ixvm vk: lookup multiplicity outside lookup prefix"
    for a in lk.args do
      unless a < c.lookupPrefixLen do
        .error "fixed ixvm vk: lookup arg outside lookup prefix"
  let qd := quotientDegreeOf c.maxConstraintDegree
  let cap := qd + 1
  unless c.maxConstraintDegree ≤ cap do
    .error "fixed ixvm vk: max_constraint_degree exceeds quotient capacity"
  let s2w := c.stage2Width
  let mut degs : Array Nat := Array.mkEmpty ncount
  let mut tdegs : Array Nat := Array.mkEmpty ncount
  for nd in c.nodes do
    match nd with
    | .var src _ col =>
      if src == 0 then
        unless col < c.preprocessedWidth do
          .error "fixed ixvm vk: preprocessed column index out of bounds"
      else if src == 1 then
        unless col < c.mainWidth do
          .error "fixed ixvm vk: main column index out of bounds"
      else if src == 2 then
        unless col < s2w do
          .error "fixed ixvm vk: stage-2 column index out of bounds"
    | .publicInput idx =>
      unless idx < 12 do
        .error "fixed ixvm vk: public input index out of bounds"
    | _ => pure ()
    let d ← match nd with
      | .const _ | .publicInput _ | .isTransition => pure 0
      | .var _ _ _ | .isFirstRow | .isLastRow => pure 1
      | .add a b | .sub a b => pure (max (degs.getD a 0) (degs.getD b 0))
      | .mul a b =>
        let s := degs.getD a 0 + degs.getD b 0
        if s ≥ 4294967296 then .error "fixed ixvm vk: node degree overflow"
        else pure s
      | .neg a => pure (degs.getD a 0)
    let td ← match nd with
      | .isTransition => pure 1
      | .add a b | .sub a b => pure (max (tdegs.getD a 0) (tdegs.getD b 0))
      | .mul a b =>
        let s := tdegs.getD a 0 + tdegs.getD b 0
        if s ≥ 4294967296 then .error "fixed ixvm vk: node transition degree overflow"
        else pure s
      | .neg a => pure (tdegs.getD a 0)
      | _ => pure 0
    degs := degs.push d
    tdegs := tdegs.push td
  let mut plainLen := 0
  for nd in c.nodes do
    match nd with
    | .var 2 _ _ | .publicInput _ => break
    | _ => plainLen := plainLen + 1
  let mut userMd := 0
  for z in c.zeros do
    unless z < plainLen do
      .error "fixed ixvm vk: zero constraint outside plain prefix (reads stage-2 or public)"
    unless tdegs.getD z 0 < cap do
      .error "fixed ixvm vk: zero constraint exceeds quotient degree"
    userMd := max userMd (degs.getD z 0)
  let k := max 1 c.lookupGroupSize
  let numGroups := (c.lookups.size + k - 1) / k
  let mut lkpMd := 1
  for g in [:numGroups] do
    let start := g * k
    let stop := min (start + k) c.lookups.size
    let mut mDegs : Array Nat := Array.mkEmpty (stop - start)
    let mut sum := 0
    for j in [start:stop] do
      if let some lk := c.lookups[j]? then
        let mdL := lk.args.foldl (fun acc a => max acc (degs.getD a 0)) 0
        sum := sum + mdL
        if sum ≥ 4294967296 then
          .error "fixed ixvm vk: lookup group degree overflow"
        mDegs := mDegs.push mdL
    if sum + 1 ≥ 4294967296 then
      .error "fixed ixvm vk: lookup group product degree overflow"
    lkpMd := max lkpMd (sum + 1)
    for off in [:(stop - start)] do
      if let some lk := c.lookups[start + off]? then
        let mdL := mDegs.getD off 0
        let term := degs.getD lk.multiplicity 0 + (sum - mdL)
        if term ≥ 4294967296 then
          .error "fixed ixvm vk: lookup multiplicity degree overflow"
        lkpMd := max lkpMd term
  let expectedMd := max userMd lkpMd
  unless c.maxConstraintDegree == expectedMd do
    .error s!"fixed ixvm vk: max_constraint_degree {c.maxConstraintDegree} does not match derived {expectedMd}"
  pure ()

def circuitHasMemseg (c : SysCircuitData) : Bool :=
  c.lookups.any fun lk =>
    lk.args.size == 3 &&
    match lk.args[0]?, lk.args[1]? with
    | some a0, some a1 =>
      match c.nodes[a0]?, c.nodes[a1]? with
      | some (SysNodeData.const 16), some (SysNodeData.const _) => true
      | _, _ => false
    | _, _ => false

def circuitHasUnsegmentedRom (c : SysCircuitData) : Bool :=
  if circuitHasMemseg c then false
  else
    let hasRomPull := c.lookups.any fun lk =>
      let isNeg := match c.nodes[lk.multiplicity]? with
        | some (SysNodeData.neg _) => true
        | some (SysNodeData.sub z _) =>
          match c.nodes[z]? with
          | some (SysNodeData.const 0) => true
          | _ => false
        | _ => false
      isNeg && lk.args.size ≥ 3 &&
        match lk.args[0]?, lk.args[1]? with
        | some a0, some a1 =>
          match c.nodes[a0]?, c.nodes[a1]? with
          | some (SysNodeData.const 2), some (SysNodeData.const w) => w + 3 == lk.args.size
          | _, _ => false
        | _, _ => false
    if hasRomPull then true
    else if c.preprocessedHeight == 0 || c.lookups.isEmpty then false
    else Id.run do
      let mut refsMain : Array Bool := Array.mkEmpty c.nodes.size
      for nd in c.nodes do
        let r := match nd with
          | .var src _ _ => src == 1
          | .add a b | .sub a b | .mul a b => refsMain.getD a false || refsMain.getD b false
          | .neg a => refsMain.getD a false
          | _ => false
        refsMain := refsMain.push r
      return c.lookups.any fun lk => lk.args.any fun a => refsMain.getD a false

def readCircuit (bytes : ByteArray) (pos : Nat) : Except String (SysCircuitData × Nat) := do
  let (mw, p1) ← readU16LE bytes pos
  let (pw, p2) ← readU16LE bytes p1
  let (ph, p3) ← readU32LE bytes p2
  unless (pw == 0) == (ph == 0) do
    .error s!"fixed ixvm vk: preprocessed_width {pw} == 0 must match preprocessed_height {ph} == 0"
  unless ph == 0 || (ph &&& (ph - 1)) == 0 do
    .error s!"fixed ixvm vk: preprocessed_height {ph} must be zero or a power of two"
  let (md, p4) ← readU16LE bytes p3
  let (kB, p5) ← readU8 bytes p4
  let k := kB.toNat
  unless 1 ≤ k && k ≤ 8 do
    .error s!"fixed ixvm vk: lookup_group_size {k} must be in 1..8"
  let (ncount, p6) ← readU16LE bytes p5
  let (lplen, p7) ← readU16LE bytes p6
  unless lplen ≤ ncount do
    .error s!"fixed ixvm vk: lookup_prefix_len {lplen} exceeds node_count {ncount}"
  let (nodes, p8) ← readNodesGo bytes p7 0 ncount (Array.mkEmpty ncount)
  let (zcount, p9) ← readU16LE bytes p8
  let (zeros, p10) ← readU16sGo bytes p9 zcount (Array.mkEmpty zcount)
  let (lcount, p11) ← readU16LE bytes p10
  let (lookups, p12) ← readLookupsGo bytes p11 lcount (Array.mkEmpty lcount)
  let circ : SysCircuitData := {
    mainWidth := mw
    preprocessedWidth := pw
    preprocessedHeight := ph
    maxConstraintDegree := md
    lookupGroupSize := k
    lookupPrefixLen := lplen
    nodes
    zeros
    lookups
  }
  validateCircuitData circ
  pure (circ, p12)

def readCircuitsGo (bytes : ByteArray) (pos : Nat) :
    Nat → Array SysCircuitData → Except String (Array SysCircuitData × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (c, p1) ← readCircuit bytes pos
    readCircuitsGo bytes p1 rem (acc.push c)

def readOptCommit (bytes : ByteArray) (pos : Nat) : Except String (Option ByteArray × Nat) := do
  let (tagB, p1) ← readU8 bytes pos
  match tagB.toNat with
  | 0 => pure (none, p1)
  | 1 => do
    let (n, p2) ← readU16LE bytes p1
    unless n == 1 do
      .error s!"fixed ixvm vk: expected single-root preprocessed cap, got {n}"
    let (capBytes, p3) ← readBytesExact bytes p2 32
    pure (some capBytes, p3)
  | t => .error s!"fixed ixvm vk: invalid opt_commit tag {t}"

def readOptIndicesGo (bytes : ByteArray) (pos cnt : Nat) (hasCommit : Bool) :
    Nat → Array (Option Nat) → Except String (Array (Option Nat) × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (v, p1) ← readU16LE bytes pos
    if v == 65535 then
      readOptIndicesGo bytes p1 cnt hasCommit rem (acc.push none)
    else do
      unless hasCommit do
        .error "fixed ixvm vk: preprocessed index requires preprocessed commit"
      unless v == cnt do
        .error s!"fixed ixvm vk: preprocessed index {v} does not match rank {cnt}"
      readOptIndicesGo bytes p1 (cnt + 1) hasCommit rem (acc.push (some v))

private def flagChunkStart : UInt32 := 1
private def flagChunkEnd : UInt32 := 2
private def flagParent : UInt32 := 4
private def flagRoot : UInt32 := 8
private def flagDeriveKeyContext : UInt32 := 32
private def flagDeriveKeyMaterial : UInt32 := 64

private def readWordLE (bytes : ByteArray) (start len off : Nat) : UInt32 :=
  let getB (i : Nat) : Nat :=
    if off + i < len then
      match bytes[start + off + i]? with
      | some b => b.toNat
      | none => 0
    else 0
  UInt32.ofNat (getB 0 + (getB 1 <<< 8) + (getB 2 <<< 16) + (getB 3 <<< 24))

private def blockWordsSlice (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Block :=
  Vector.ofFn fun w => readWordLE bytes start len (w.val * 4)

private def chunkLoopSlice (flags : UInt32) (counter : UInt64) (cv : Blake3.Pure.CV)
    (isStart : Bool) (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  let startFlag := if isStart then flagChunkStart else 0
  if _h : len ≤ 64 then
    ⟨cv, blockWordsSlice bytes start len, len.toUInt32, counter, flags ||| startFlag ||| flagChunkEnd⟩
  else
    let next := Blake3.Pure.compress cv (blockWordsSlice bytes start 64) counter 64 (flags ||| startFlag)
    chunkLoopSlice flags counter next false bytes (start + 64) (len - 64)
termination_by len
decreasing_by omega

private def subtreeSlice (key : Blake3.Pure.CV) (flags : UInt32) (counter : Nat)
    (bytes : ByteArray) (start len : Nat) : Blake3.Pure.Output :=
  if _h : len ≤ 1024 then
    chunkLoopSlice flags counter.toUInt64 key true bytes start len
  else
    let split := Blake3.Pure.leftLen len
    let left := subtreeSlice key flags counter bytes start split
    let right := subtreeSlice key flags (counter + split / 1024) bytes (start + split) (len - split)
    ⟨key, left.chainingValue ++ right.chainingValue, 64, 0, flags ||| flagParent⟩
termination_by len
decreasing_by
  · exact Blake3.Pure.leftLen_lt (by omega)
  · have := Blake3.Pure.leftLen_positive len; omega

private def digestCVSlice (key : Blake3.Pure.CV) (flags : UInt32) (bytes : ByteArray) : Blake3.Pure.CV :=
  let out := subtreeSlice key flags 0 bytes 0 bytes.size
  Blake3.Pure.compress out.cv out.block 0 out.blockLen (out.flags ||| flagRoot)

private def deriveKeyBytes (ctx : String) (bytes : ByteArray) : ByteArray :=
  let ctxCv := digestCVSlice Blake3.Pure.iv flagDeriveKeyContext ctx.toUTF8
  ⟨(Blake3.Pure.cvBytes (digestCVSlice ctxCv flagDeriveKeyMaterial bytes)).toArray⟩

private def pushU32LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 8) &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 16) &&& 0xFF).toUInt8
  buf.push ((n >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf n) (n >>> 32)

/-- Canonical Protocol `v6` (`Fp^3`) verifying-key digest under
`BLAKE3_derive_key("multi-stark/v6/vk")`, matching `VkDigest::assert_digest` and `StarkKey.computeVkDigest`. -/
def computeVkDigest (circuits : Array SysCircuitData) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  buf := pushU64LE buf 3
  buf := buf.push 2
  buf := pushU64LE buf circuits.size
  for c in circuits do
    let mut degrees : Array Nat := Array.mkEmpty c.nodes.size
    for nd in c.nodes do
      let d := match nd with
        | .const _ | .publicInput _ | .isTransition => 0
        | .var _ _ _ | .isFirstRow | .isLastRow => 1
        | .add a b | .sub a b => max (degrees.getD a 0) (degrees.getD b 0)
        | .mul a b => min (degrees.getD a 0 + degrees.getD b 0) 4294967296
        | .neg a => degrees.getD a 0
      degrees := degrees.push d
    let userMaxDeg := c.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
    buf := pushU64LE buf c.mainWidth
    buf := pushU64LE buf c.preprocessedWidth
    buf := pushU64LE buf c.preprocessedHeight
    buf := pushU64LE buf c.lookups.size
    buf := pushU64LE buf c.stage2Width
    buf := pushU64LE buf 12
    buf := pushU64LE buf c.lookupGroupSize
    buf := pushU64LE buf c.constraintCount
    buf := pushU64LE buf c.maxConstraintDegree
    buf := pushU64LE buf c.lookupPrefixLen
    buf := pushU32LE buf userMaxDeg
    buf := pushU64LE buf c.nodes.size
    for nd in c.nodes do
      match nd with
      | .const v => buf := pushU64LE (buf.push 0) v
      | .var src off col =>
        buf := pushU32LE (((buf.push 1).push src.toUInt8).push off.toUInt8) col
      | .publicInput idx => buf := pushU32LE (buf.push 2) idx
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
  return deriveKeyBytes "multi-stark/v6/vk" buf

def checkTrailerRanked (circuits : Array SysCircuitData)
    (indices : Array (Option Nat)) (hasCommit : Bool) : Except String Unit := do
  unless indices.size == circuits.size do
    .error "fixed ixvm vk: preprocessed index count mismatch"
  let mut ranked := 0
  for i in [:circuits.size] do
    let ph := match circuits[i]? with | some c => c.preprocessedHeight | none => 0
    match indices[i]? with
    | some none =>
      unless ph == 0 do
        .error "fixed ixvm vk: a circuit with a fixed trace has no preprocessed index"
    | some (some _) =>
      unless ph != 0 do
        .error "fixed ixvm vk: a preprocessed index on a circuit without a fixed trace"
      ranked := ranked + 1
    | none => .error "fixed ixvm vk: missing preprocessed index"
  if hasCommit && ranked == 0 then
    .error "fixed ixvm vk: preprocessed commitment present with no preprocessed circuits"
  pure ()

/-- Parse a Protocol `v6` Multi-STARK verifying key matching `SystemDeserialize::read_system`
and requiring exact EOF. -/
def parseIxvmKey (bytes : ByteArray) : Except String ParsedIxvmKey := do
  let (protoVer, p1) ← readU16LE bytes 0
  unless protoVer == 7 do
    .error s!"fixed ixvm vk: only key layout 7 (Protocol v6 with the pinning flag) is accepted, got {protoVer}"
  let (extDeg, p2) ← readU16LE bytes p1
  unless extDeg == 3 do
    .error s!"fixed ixvm vk: only Fp^3 cubic extension (degree 3) is accepted, got {extDeg}"
  let (friBatching, p3) ← readU16LE bytes p2
  unless friBatching == 1 do
    .error s!"fixed ixvm vk: only FriBatching::Tensor (tag 1) is accepted, got {friBatching}"
  let (vkDigestBytes, p4) ← readBytesExact bytes p3 32
  let (p0, q1) ← readU16LE bytes p4
  let (pp1, q2) ← readU16LE bytes q1
  let (pp2, q3) ← readU16LE bytes q2
  let (pp3, q4) ← readU16LE bytes q3
  let (pp4, q5) ← readU16LE bytes q4
  let (pp5, q6) ← readU16LE bytes q5
  let (pp6, q7) ← readU16LE bytes q6
  let (pp7, q7b) ← readU16LE bytes q7
  unless pp7 == 1 do
    .error s!"fixed ixvm vk: stage-1 pinning is required, got {pp7}"
  unless 1 ≤ p0 && p0 ≤ 4 do
    .error s!"fixed ixvm vk: log_blowup {p0} must be in 1..4"
  let (n, q8) ← readU16LE bytes q7b
  let (circuits, q9) ← readCircuitsGo bytes q8 n (Array.mkEmpty n)
  let maxQd := 2 ^ p0
  let maxH := 2 ^ (32 - p0)
  let roundBudget : Nat := 13835058045618487300
  let mut maxZb : Nat := 0
  let mut maxCb : Nat := 0
  let mut maxLen : Nat := 3
  for c in circuits do
    unless c.preprocessedHeight ≤ maxH do
      .error s!"fixed ixvm vk: preprocessed_height {c.preprocessedHeight} exceeds 2^{32 - p0}"
    unless quotientDegreeOf c.maxConstraintDegree ≤ maxQd do
      .error s!"fixed ixvm vk: circuit quotient_degree {quotientDegreeOf c.maxConstraintDegree} exceeds 2^{p0}"
    let mut degs : Array Nat := Array.mkEmpty c.nodes.size
    let mut tdegs : Array Nat := Array.mkEmpty c.nodes.size
    let mut maxD : Nat := 0
    let mut maxT : Nat := 0
    for nd in c.nodes do
      let d := match nd with
        | .const _ | .publicInput _ | .isTransition => 0
        | .var _ _ _ | .isFirstRow | .isLastRow => 1
        | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
        | .mul a b => degs.getD a 0 + degs.getD b 0
        | .neg a => degs.getD a 0
      let td := match nd with
        | .isTransition => 1
        | .add a b | .sub a b => max (tdegs.getD a 0) (tdegs.getD b 0)
        | .mul a b => tdegs.getD a 0 + tdegs.getD b 0
        | .neg a => tdegs.getD a 0
        | _ => 0
      degs := degs.push d
      tdegs := tdegs.push td
      maxD := max maxD d
      maxT := max maxT td
    let nodeUb := maxD * maxH + maxT * (maxH - 1)
    let baseUb := max nodeUb maxH
    let zdeg := max ((c.lookupGroupSize + 1) * baseUb) (maxH * (quotientDegreeOf c.maxConstraintDegree + 1))
    maxZb := max maxZb zdeg
    maxCb := max maxCb c.constraintCount
    for lk in c.lookups do
      maxLen := max maxLen lk.args.size
  let cosetBound := 34359738368 * circuits.size
  unless 5 * (maxCb - 1) ≤ roundBudget && 5 * maxZb + cosetBound ≤ roundBudget &&
      393216 * maxLen ≤ roundBudget do
    .error "fixed ixvm vk: system exceeds Protocol v6 pinning ROUND_BUDGET"
  unless vkDigestBytes == computeVkDigest circuits do
    .error "fixed ixvm vk: canonical circuit digest mismatch"
  let (preprocessedCommit, q10) ← readOptCommit bytes q9
  let (preprocessedIndices, q11) ← readOptIndicesGo bytes q10 0 preprocessedCommit.isSome n
    (Array.mkEmpty n)
  checkTrailerRanked circuits preprocessedIndices preprocessedCommit.isSome
  unless q11 == bytes.size do
    .error s!"fixed ixvm vk: trailing bytes ({bytes.size - q11} unread)"
  pure {
    vkDigestBytes
    params := {
      logBlowup := p0
      capHeight := pp1
      logFinalPolyLen := pp2
      maxLogArity := pp3
      numQueries := pp4
      commitPowBits := pp5
      queryPowBits := pp6
    }
    circuits
    preprocessedCommit
    preprocessedIndices
  }

/-! ## 2. Flat Table Layout & Export-Time Builder (`FlatIxvmTables`, `withIxvmKeyFromDigest`) -/

/-- Exact table offsets recorded for one circuit in `FlatIxvmTables`. -/
structure CircuitSpan where
  nodeBase : Nat
  zeroBase : Nat
  lookupBase : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One row of `FixedIxvmKey::lookup_values`: `[multiplicity, arg_base, arg_count]`. -/
structure LookupSpan where
  multiplicity : Nat
  argBase : Nat
  argCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure flattened table data populated into `FixedIxvmKey`. -/
structure FlatIxvmTables where
  digestWords : Array Nat
  params : SysParamsData
  nodes : Array SysNodeData
  ids : Array Nat
  lookups : Array LookupSpan
  circuits : Array (Array Nat)
  circuitSpans : Array CircuitSpan
  tlimbs : Array (Array Nat)
  prepCap : Array (Array Nat)
  hasCommit : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Eight little-endian bytes of `n` (`Goldilocks::gl_to_bytes` / `read_vk_u*_limb`). -/
def u64Bytes (n : Nat) : Array Nat :=
  #[ n % 256
   , (n / 256) % 256
   , (n / 65536) % 256
   , (n / 16777216) % 256
   , (n / 4294967296) % 256
   , (n / 1099511627776) % 256
   , (n / 281474976710656) % 256
   , (n / 72057594037927936) % 256 ]

/-- Split a 32-byte digest into four 8-byte little-endian limbs (`read_vk_digest`). -/
def digest32Limbs (d : ByteArray) : Array (Array Nat) :=
  let byteAt (k : Nat) : Nat := (d.data.getD k 0).toNat
  #[ #[byteAt 0, byteAt 1, byteAt 2, byteAt 3, byteAt 4, byteAt 5, byteAt 6, byteAt 7]
   , #[byteAt 8, byteAt 9, byteAt 10, byteAt 11, byteAt 12, byteAt 13, byteAt 14, byteAt 15]
   , #[byteAt 16, byteAt 17, byteAt 18, byteAt 19, byteAt 20, byteAt 21, byteAt 22, byteAt 23]
   , #[byteAt 24, byteAt 25, byteAt 26, byteAt 27, byteAt 28, byteAt 29, byteAt 30, byteAt 31] ]

/-- Sixteen little-endian `u32` words of a 64-byte `B2M16` digest (`FixedIxvmKey::assert_vk_digest`). -/
def digestWords (d : ByteArray) : Array Nat :=
  let byteAt (k : Nat) : Nat := (d.data.getD k 0).toNat
  let wordAt (i : Nat) : Nat :=
    byteAt (4 * i) + 256 * byteAt (4 * i + 1) +
      65536 * byteAt (4 * i + 2) + 16777216 * byteAt (4 * i + 3)
  #[wordAt 0, wordAt 1, wordAt 2, wordAt 3, wordAt 4, wordAt 5, wordAt 6, wordAt 7,
    wordAt 8, wordAt 9, wordAt 10, wordAt 11, wordAt 12, wordAt 13, wordAt 14, wordAt 15]

/-- The 7 transcript shape limbs of one circuit, in exact `SystemDeserialize::read_sys_circuit` order:
`[constraintCount, maxConstraintDegree, preprocessedHeight, preprocessedWidth, mainWidth, stage2Width, lookupGroupSize]`. -/
def circuitShapeLimbs (c : SysCircuitData) : List (Array Nat) :=
  [ u64Bytes c.constraintCount
  , u64Bytes c.maxConstraintDegree
  , u64Bytes c.preprocessedHeight
  , u64Bytes c.preprocessedWidth
  , u64Bytes c.mainWidth
  , u64Bytes c.stage2Width
  , u64Bytes c.lookupGroupSize ]

/-- Full transcript seed + shape u64 limbs (`19 + 7 * pk.circuits.size` rows, layout 7 with
`stage_1_pinning = 1`), matching `SystemDeserialize::read_system`'s `Lists::concat(seed_head, shape_body)`. -/
def buildTlimbs (pk : ParsedIxvmKey) : Array (Array Nat) :=
  let seedHead : List (Array Nat) :=
    [ u64Bytes 3, u64Bytes 2, u64Bytes 0, u64Bytes 1
    , u64Bytes pk.params.logBlowup
    , u64Bytes pk.params.capHeight
    , u64Bytes pk.params.logFinalPolyLen
    , u64Bytes pk.params.maxLogArity
    , u64Bytes pk.params.numQueries
    , u64Bytes pk.params.commitPowBits
    , u64Bytes pk.params.queryPowBits
    , u64Bytes 1 ]
  let shapeHead : List (Array Nat) :=
    [ u64Bytes 3, u64Bytes 2 ] ++
      (digest32Limbs pk.vkDigestBytes).toList ++
      [ u64Bytes pk.circuits.size ]
  let shapeCircuits : List (Array Nat) :=
    pk.circuits.toList.flatMap circuitShapeLimbs
  (seedHead ++ shapeHead ++ shapeCircuits).toArray

/-- Append a circuit's lookups into `(ids, lkRows)`. -/
def addLookups (lookups : List SysLookupData)
    (ids : Array Nat) (lkRows : Array LookupSpan) :
    Array Nat × Array LookupSpan :=
  match lookups with
  | [] => (ids, lkRows)
  | lk :: rest =>
    let argBase := ids.size
    let ids' := ids ++ lk.args
    let lkRows' := lkRows.push ⟨lk.multiplicity, argBase, lk.args.size⟩
    addLookups rest ids' lkRows'

/-- Pair circuits with their optional preprocessed indices in circuit order. -/
def zipCircuitsWithPrep (circuits : List SysCircuitData) (prep : List (Option Nat)) :
    List (SysCircuitData × Option Nat) :=
  match circuits, prep with
  | [], _ => []
  | c :: cs, [] => (c, none) :: zipCircuitsWithPrep cs []
  | c :: cs, p :: ps => (c, p) :: zipCircuitsWithPrep cs ps

/-- Append all circuits' nodes, zeros, lookups, metadata rows, and spans. -/
def addCircuits (items : List (SysCircuitData × Option Nat))
    (nodes : Array SysNodeData) (ids : Array Nat)
    (lkRows : Array LookupSpan) (circRows : Array (Array Nat))
    (spans : Array CircuitSpan) :
    Array SysNodeData × Array Nat × Array LookupSpan × Array (Array Nat) × Array CircuitSpan :=
  match items with
  | [] => (nodes, ids, lkRows, circRows, spans)
  | (c, prepOpt) :: rest =>
    let nodeBase := nodes.size
    let nodes' := nodes ++ c.nodes
    let zeroBase := ids.size
    let ids1 := ids ++ c.zeros
    let lkBase := lkRows.size
    let (ids2, lkRows') := addLookups c.lookups.toList ids1 lkRows
    let prepPlus1 := match prepOpt with | none => 0 | some v => v + 1
    let cRow : Array Nat :=
      #[ nodeBase, c.nodes.size, zeroBase, c.zeros.size,
         c.maxConstraintDegree, lkBase, c.lookups.size,
         c.lookupGroupSize, c.mainWidth, c.preprocessedWidth,
         c.preprocessedHeight, c.stage2Width, prepPlus1 ]
    let circRows' := circRows.push cRow
    let spans' := spans.push ⟨nodeBase, zeroBase, lkBase⟩
    addCircuits rest nodes' ids2 lkRows' circRows' spans'

/-- Build the flattened table representation of a parsed Protocol `v6` verifying key and its
32-byte BLAKE3 digest. -/
def FlatIxvmTables.ofParsed (pk : ParsedIxvmKey) (digestBytes : ByteArray) : FlatIxvmTables :=
  let items := zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList
  let (nodes, ids, lookups, circuits, circuitSpans) := addCircuits items #[] #[] #[] #[] #[]
  let (prepCap, hasCommit) := match pk.preprocessedCommit with
    | none => (#[], 0)
    | some cap => (digest32Limbs cap, 1)
  {
    digestWords := MultiStark.FixedIxvmKey.digestWords digestBytes
    params := pk.params
    nodes
    ids
    lookups
    circuits
    circuitSpans
    tlimbs := buildTlimbs pk
    prepCap
    hasCommit
  }

/-! ## 3. Module Composition & AST Patching -/

/-- Replace matching functions (and append any new helpers) inside module `modName` of `base`,
leaving every other module untouched. -/
def overrideModuleFns (modName : String) (overrides : List (Generic.Function Nat))
    (base : Modules.Program Nat) : Modules.Program Nat :=
  { base with
    modules := base.modules.map fun m =>
      if m.name == modName then
        { m with body := match m.body with
          | .definitions d =>
            let replaced := d.program.functions.map fun f =>
              match overrides.find? (·.name == f.name) with
              | some f' => f'
              | none => f
            let extras := overrides.filter fun f' =>
              !(d.program.functions.any (·.name == f'.name))
            .definitions { d with program := { d.program with
              functions := replaced ++ extras } }
          | body => body }
      else m }

/-- The fixed-`IxVM`-VK aggregator template (before table population): `MultiStark.aggregateSource`
with `Aggregation`'s `kind = 0` entry points spliced to `FixedIxvmKey` and `Source.fixedIxvmKey`
appended. -/
def aggregateSourceFixedTemplate : Modules.Program Nat :=
  let overrides := match Source.aggregationFixedOverrides.findModule? "Aggregation" with
    | some m => match m.body with
      | .definitions d => d.program.functions
      | .alias _ => []
    | none => []
  (overrideModuleFns "Aggregation" overrides MultiStark.aggregateSource).append
    Source.fixedIxvmKey

-- Elaboration-time type checks of the template and node-constructor table.
#aiur_check MultiStark.libraries.append (MultiStark.recursionSource.append Source.sysNodeTemplates)
#aiur_check MultiStark.aggregateLibraries.append aggregateSourceFixedTemplate

/-- Instantiate one `SystemDeserialize::SysNode` constructor expression from the elaborated
`Source.sysNodeTemplates` array. -/
def instantiateSysNode (templates : Array (Generic.Expr Nat)) (nd : SysNodeData) :
    Except String (Generic.Expr Nat) :=
  let mk (tag : Nat) (vals : List Nat) : Except String (Generic.Expr Nat) :=
    match templates[tag]? with
    | some (.construct name types ctor args) =>
      if args.length == vals.length then
        .ok (.construct name types ctor (vals.map Generic.Expr.literal))
      else
        .error s!"fixed ixvm vk: node template arity mismatch for tag {tag}"
    | _ => .error s!"fixed ixvm vk: missing node template for tag {tag}"
  match nd with
  | .const v => mk 0 [v]
  | .var s o col => mk 1 [s, o, col]
  | .publicInput i => mk 2 [i]
  | .isFirstRow => mk 3 []
  | .isLastRow => mk 4 []
  | .isTransition => mk 5 []
  | .add a b => mk 6 [a, b]
  | .sub a b => mk 7 [a, b]
  | .mul a b => mk 8 [a, b]
  | .neg a => mk 9 [a]

/-- Replace ONLY module `FixedIxvmKey`'s `tables` and `consts` inside `prog`, leaving every
function body in every module untouched. -/
def patchFixedIxvmModule (tables : List (Generic.Table Nat)) (consts : List (String × Nat))
    (prog : Modules.Program Nat) : Modules.Program Nat :=
  { prog with
    modules := prog.modules.map fun m =>
      if m.name == "FixedIxvmKey" then
        { m with body := match m.body with
          | .definitions d => .definitions { d with program := { d.program with
              tables := d.program.tables.map fun t =>
                match tables.find? (·.name == t.name) with
                | some t' => { t with rows := t'.rows }
                | none => t
              consts := d.program.consts.map fun c =>
                match consts.find? (·.1 == c.name) with
                | some (_, v) => ⟨c.name, .literal v⟩
                | none => c } }
          | body => body }
      else m }

/-- Populate `FixedIxvmKey`'s constants and tables inside `aggregateSourceFixedTemplate` from a
Protocol `v6` `IxVM` verifying key and its 64-byte `B2M16` digest. -/
def aggregateSourceWithIxvmKeyFromDigest (vkBytes digestBytes : ByteArray) :
    Except String (Modules.Program Nat) := do
  unless digestBytes.size == 64 do
    .error s!"fixed ixvm vk: expected 64-byte B2M16 digest, got {digestBytes.size}"
  let pk ← parseIxvmKey vkBytes
  let tbl := FlatIxvmTables.ofParsed pk digestBytes
  unless tbl.nodes.size < 4294967296 && tbl.ids.size < 4294967296 &&
      tbl.lookups.size < 4294967296 do
    .error "fixed ixvm vk: table row count exceeds 2^32"
  let templates ← match Source.sysNodeTemplates.modules.findSome? fun m => match m.body with
      | .definitions d => d.program.tables.find? (·.name == "node_templates")
      | _ => none with
    | some t => .ok t.rows.toArray
    | none => .error "fixed ixvm vk: missing sysNodeTemplates"
  let nodeRows ← tbl.nodes.toList.mapM (instantiateSysNode templates)
  let lit (n : Nat) : Generic.Expr Nat := .literal n
  let idxRows (count : Nat) : List (Generic.Expr Nat) :=
    (List.range count).map fun i => .tuple [lit i]
  let arrRow (vals : Array Nat) : Generic.Expr Nat := .array (vals.toList.map lit)
  let idRows := tbl.ids.toList.map lit
  let lkRows := tbl.lookups.toList.map fun lk =>
    .array [lit lk.multiplicity, lit lk.argBase, lit lk.argCount]
  let circRows := tbl.circuits.toList.map arrRow
  let tlimbRows := tbl.tlimbs.toList.map arrRow
  let prepCapRows := tbl.prepCap.toList.map arrRow
  let tables : List (Generic.Table Nat) := [
    ⟨"node_inputs", .tuple [.field], idxRows tbl.nodes.size⟩,
    ⟨"node_values", .named "SystemDeserialize::SysNode" [], nodeRows⟩,
    ⟨"id_inputs", .tuple [.field], idxRows tbl.ids.size⟩,
    ⟨"id_values", .field, idRows⟩,
    ⟨"lookup_inputs", .tuple [.field], idxRows tbl.lookups.size⟩,
    ⟨"lookup_values", .array .field 3, lkRows⟩,
    ⟨"circuit_inputs", .tuple [.field], idxRows tbl.circuits.size⟩,
    ⟨"circuit_values", .array .field 13, circRows⟩,
    ⟨"tlimb_inputs", .tuple [.field], idxRows tbl.tlimbs.size⟩,
    ⟨"tlimb_values", .array .field 8, tlimbRows⟩,
    ⟨"prep_cap_inputs", .tuple [.field], idxRows tbl.prepCap.size⟩,
    ⟨"prep_cap_values", .array .field 8, prepCapRows⟩]
  let d := tbl.digestWords
  let consts : List (String × Nat) := [
    ("DIGEST_0", d.getD 0 0), ("DIGEST_1", d.getD 1 0),
    ("DIGEST_2", d.getD 2 0), ("DIGEST_3", d.getD 3 0),
    ("DIGEST_4", d.getD 4 0), ("DIGEST_5", d.getD 5 0),
    ("DIGEST_6", d.getD 6 0), ("DIGEST_7", d.getD 7 0),
    ("DIGEST_8", d.getD 8 0), ("DIGEST_9", d.getD 9 0),
    ("DIGEST_10", d.getD 10 0), ("DIGEST_11", d.getD 11 0),
    ("DIGEST_12", d.getD 12 0), ("DIGEST_13", d.getD 13 0),
    ("DIGEST_14", d.getD 14 0), ("DIGEST_15", d.getD 15 0),
    ("PARAMS_0", tbl.params.logBlowup),
    ("PARAMS_1", tbl.params.capHeight),
    ("PARAMS_2", tbl.params.logFinalPolyLen),
    ("PARAMS_3", tbl.params.maxLogArity),
    ("PARAMS_4", tbl.params.numQueries),
    ("PARAMS_5", tbl.params.commitPowBits),
    ("PARAMS_6", tbl.params.queryPowBits),
    ("CIRCUITS", tbl.circuits.size),
    ("TLIMBS", tbl.tlimbs.size),
    ("HAS_COMMIT", tbl.hasCommit),
    ("HAS_UNSEG_ROM", if pk.circuits.any circuitHasUnsegmentedRom then 1 else 0),
    ("MSG_LEN", pk.circuits.foldl (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3)]
  pure (patchFixedIxvmModule tables consts aggregateSourceFixedTemplate)

/-- Pure-Lean variant computing the 64-byte `B2M16` digest via `Cryptix.B2M16.root` (for formal proofs). -/
def aggregateSourceWithIxvmKeyPure (vkBytes : ByteArray) : Except String (Modules.Program Nat) :=
  aggregateSourceWithIxvmKeyFromDigest vkBytes (Cryptix.B2M16.root vkBytes).toBytes

/-- Export-time variant computing the 64-byte `B2M16` digest via `Cryptix.B2M16.root`. -/
def aggregateSourceWithIxvmKey (vkBytes : ByteArray) : Except String (Modules.Program Nat) :=
  aggregateSourceWithIxvmKeyFromDigest vkBytes (Cryptix.B2M16.root vkBytes).toBytes

/-- Goldilocks-instantiated aggregator program specialized to `(vkBytes, digestBytes)`. -/
def aggregateProgramWithIxvmKeyFromDigest (vkBytes digestBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.withAggregateLibraries (← aggregateSourceWithIxvmKeyFromDigest vkBytes digestBytes))

/-- Pure-Lean Goldilocks aggregator program specialized to `vkBytes`. -/
def aggregateProgramWithIxvmKeyPure (vkBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.withAggregateLibraries (← aggregateSourceWithIxvmKeyPure vkBytes))

/-- Export-time Goldilocks aggregator program specialized to `vkBytes`. -/
def aggregateProgramWithIxvmKey (vkBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.withAggregateLibraries (← aggregateSourceWithIxvmKey vkBytes))

/-- Source identity of the fixed-`IxVM`-VK aggregator template (computed at compile time). -/
def fixedTemplateDigest : String :=
  aiur_eval% MultiStark.hexDigest (reprStr (MultiStark.withAggregateLibraries aggregateSourceFixedTemplate))

/-- Lowercase hex BLAKE3 digest of raw bytes. -/
private def bytesHexDigest (bytes : ByteArray) : String :=
  String.join ((Blake3.Pure.hash bytes).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits))

/-- Identity digest of a fixed-`IxVM`-VK aggregator program (`BLAKE3` binding the template
identity and the raw `IxVM` verifying-key bytes, validating `parseIxvmKey` first). -/
def aggregateDigestWithIxvmKey (vkBytes : ByteArray) : Except String String := do
  let _ ← parseIxvmKey vkBytes
  pure (MultiStark.hexDigest (fixedTemplateDigest ++ ":" ++ bytesHexDigest vkBytes))

/-! ## 4. Function Groups & Export Package Compilation -/

/-- Function groups extending `MultiStark.functionGroups` with compact, hot/cold-separated
circuits for `FixedIxvmKey::*` (keeping `eval_at_fixed` narrow and unbloated). -/
def fixedIxvmFunctionGroups : List (String × List String) :=
  MultiStark.functionGroups ++ [
    ("fixed_ixvm_eval", [
      "FixedIxvmKey::eval_at_fixed",
      "FixedIxvmKey::fold_roots_fixed"]),
    ("fixed_ixvm_logup", [
      "FixedIxvmKey::logup_fingerprint_fixed",
      "FixedIxvmKey::logup_steps_fold_fixed",
      "FixedIxvmKey::ood_loop_fixed"]),
    ("fixed_ixvm_meta", [
      "FixedIxvmKey::fixed_tlimbs",
      "FixedIxvmKey::node_const_opt_fixed",
      "FixedIxvmKey::lookup_memseg_width_fixed",
      "FixedIxvmKey::circuit_memseg_width_fixed",
      "FixedIxvmKey::node_is_main_cur_fixed",
      "FixedIxvmKey::node_is_neg_main_cur_fixed",
      "FixedIxvmKey::lookup_is_call_pull_fixed",
      "FixedIxvmKey::circuit_call_pulls_fixed",
      "FixedIxvmKey::lookup_rom_pull_width_fixed",
      "FixedIxvmKey::circuit_unseg_rom_width_rest_fixed",
      "FixedIxvmKey::circuit_unseg_rom_width_fixed",
      "FixedIxvmKey::select_active_fixed"]),
    ("fixed_ixvm_ctrl", [
      "FixedIxvmKey::circuit_row_weights_fixed",
      "FixedIxvmKey::assert_circuits_qd_ok_fixed",
      "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed",
      "FixedIxvmKey::system_rom_widths_fixed",
      "FixedIxvmKey::lookups_ok_fixed",
      "FixedIxvmKey::assert_batch_bounds_fixed",
      "FixedIxvmKey::shard_budget_rows_fixed",
      "FixedIxvmKey::batch_budget_rows_fixed",
      "FixedIxvmKey::assert_row_budget_fixed",
      "FixedIxvmKey::assert_closure_widths_ok_fixed",
      "FixedIxvmKey::split_shard_pins_fixed",
      "FixedIxvmKey::assert_shard_pins_shape_fixed",
      "FixedIxvmKey::assert_batch_pins_shape_fixed",
      "FixedIxvmKey::batch_challenges_fixed",
      "FixedIxvmKey::verify_shard_fixed",
      "FixedIxvmKey::verify_shards_fixed",
      "FixedIxvmKey::verify_batch_fixed",
      "Aggregation::aggr_verify_child_fixed",
      "Aggregation::aggr_verify_range_fixed"])
  ]

/-- Flattened stage-2 base-column width for Protocol `v7` (`Fp^5`): `max 1 logupGroupCount * 5`. -/
def SysCircuitData.stage2WidthV7 (c : SysCircuitData) : Nat :=
  max c.logupGroupCount 1 * 5

/-- Total constraint count folded by `α` for Protocol `v7`: `zeros.size + stage2WidthV7`. -/
def SysCircuitData.constraintCountV7 (c : SysCircuitData) : Nat :=
  c.zeros.size + c.stage2WidthV7

/-- Compile the fixed-`IxVM`-VK aggregator package (`Aiur.Artifact.package`) for `vkBytes`. -/
def compileAggregateWithIxvmKeyPackage (vkBytes : ByteArray)
    (groups : List (String × List String) := fixedIxvmFunctionGroups)
    (trace : Bool := true) : IO ByteArray := do
  let program ← IO.ofExcept (aggregateProgramWithIxvmKey vkBytes)
  let prepared ← IO.ofExcept (Modules.prepareWithKey ZMod.val program [MultiStark.aggregateEntry])
  let specialized ← IO.ofExcept
    (Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
  let inlined ← IO.ofExcept
    (Inlining.prepareChecked specialized.program specialized.valid.1
      specialized.inlineNames prepared.entries)
  let exported ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallelFromInlined MultiStark.modulus ZMod.val
        inlined.program inlined.valid.1 prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported MultiStark.modulus ZMod.val circuits)

/-! ## 5. Protocol `v7` (`Fp^5` + `BLAKE2b-512`) Fixed `IxVM` Verifying-Key Builder -/

def readNodesGoV7 (bytes : ByteArray) (pos nodeIdx : Nat) :
    Nat → Array SysNodeData → Except String (Array SysNodeData × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (tagB, p1) ← readU8 bytes pos
    let (nd, p2) ← match tagB.toNat with
      | 0 => do
        let (c, p2) ← readU16LE bytes p1
        pure (.const c, p2)
      | 1 => do
        let (c, p2) ← readU64LE bytes p1
        if 65536 ≤ c && c < MultiStark.modulus then
          pure (.const c, p2)
        else
          .error s!"fixed ixvm vk v7: non-canonical Goldilocks ConstBig {c} at node {nodeIdx}"
      | 2 => do
        let (idxB, p2) ← readU8 bytes p1
        if idxB.toNat < 20 then
          pure (.publicInput idxB.toNat, p2)
        else
          .error s!"fixed ixvm vk v7: public input index {idxB.toNat} out of bounds at node {nodeIdx}"
      | 3 => pure (.isFirstRow, p1)
      | 4 => pure (.isLastRow, p1)
      | 5 => pure (.isTransition, p1)
      | 6 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then pure (.add a b, p3)
        else .error s!"fixed ixvm vk v7: add child ({a}, {b}) out of topological order at node {nodeIdx}"
      | 7 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then pure (.sub a b, p3)
        else .error s!"fixed ixvm vk v7: sub child ({a}, {b}) out of topological order at node {nodeIdx}"
      | 8 => do
        let (a, p2) ← readU16LE bytes p1
        let (b, p3) ← readU16LE bytes p2
        if a < nodeIdx && b < nodeIdx then pure (.mul a b, p3)
        else .error s!"fixed ixvm vk v7: mul child ({a}, {b}) out of topological order at node {nodeIdx}"
      | 9 => do
        let (a, p2) ← readU16LE bytes p1
        if a < nodeIdx then pure (.neg a, p2)
        else .error s!"fixed ixvm vk v7: neg child {a} out of topological order at node {nodeIdx}"
      | 10 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 0 0 idx, p2)
      | 11 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 0 1 idx, p2)
      | 12 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 1 0 idx, p2)
      | 13 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 1 1 idx, p2)
      | 14 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 2 0 idx, p2)
      | 15 => do let (idx, p2) ← readU16LE bytes p1; pure (.var 2 1 idx, p2)
      | t => .error s!"fixed ixvm vk v7: unknown SysNodeV7 tag {t} at node {nodeIdx}"
    readNodesGoV7 bytes p2 (nodeIdx + 1) rem (acc.push nd)

def validateCircuitDataV7 (c : SysCircuitData) : Except String Unit := do
  unless c.mainWidth > 0 do
    .error "fixed ixvm vk v7: main_width must be positive"
  let ncount := c.nodes.size
  for i in [:c.lookupPrefixLen] do
    match c.nodes[i]? with
    | some (.var src _ _) =>
      if src == 2 then .error "fixed ixvm vk v7: stage-2 column in lookup prefix"
    | some (.publicInput _) => .error "fixed ixvm vk v7: public input in lookup prefix"
    | some .isFirstRow | some .isLastRow | some .isTransition =>
      .error "fixed ixvm vk v7: row selector in lookup prefix"
    | _ => pure ()
  for lk in c.lookups do
    unless lk.multiplicity < c.lookupPrefixLen do
      .error "fixed ixvm vk v7: lookup multiplicity outside lookup prefix"
    for a in lk.args do
      unless a < c.lookupPrefixLen do
        .error "fixed ixvm vk v7: lookup arg outside lookup prefix"
  let qd := quotientDegreeOf c.maxConstraintDegree
  let cap := qd + 1
  unless c.maxConstraintDegree ≤ cap do
    .error "fixed ixvm vk v7: max_constraint_degree exceeds quotient capacity"
  let s2w := c.stage2WidthV7
  let mut degs : Array Nat := Array.mkEmpty ncount
  let mut tdegs : Array Nat := Array.mkEmpty ncount
  for nd in c.nodes do
    match nd with
    | .var src _ col =>
      if src == 0 then
        unless col < c.preprocessedWidth do
          .error "fixed ixvm vk v7: preprocessed column index out of bounds"
      else if src == 1 then
        unless col < c.mainWidth do
          .error "fixed ixvm vk v7: main column index out of bounds"
      else if src == 2 then
        unless col < s2w do
          .error "fixed ixvm vk v7: stage-2 column index out of bounds"
    | .publicInput idx =>
      unless idx < 20 do
        .error "fixed ixvm vk v7: public input index out of bounds"
    | _ => pure ()
    let d ← match nd with
      | .const _ | .publicInput _ | .isTransition => pure 0
      | .var _ _ _ | .isFirstRow | .isLastRow => pure 1
      | .add a b | .sub a b => pure (max (degs.getD a 0) (degs.getD b 0))
      | .mul a b =>
        let s := degs.getD a 0 + degs.getD b 0
        if s ≥ 4294967296 then .error "fixed ixvm vk v7: node degree overflow"
        else pure s
      | .neg a => pure (degs.getD a 0)
    let td ← match nd with
      | .isTransition => pure 1
      | .add a b | .sub a b => pure (max (tdegs.getD a 0) (tdegs.getD b 0))
      | .mul a b =>
        let s := tdegs.getD a 0 + tdegs.getD b 0
        if s ≥ 4294967296 then .error "fixed ixvm vk v7: node transition degree overflow"
        else pure s
      | .neg a => pure (tdegs.getD a 0)
      | _ => pure 0
    degs := degs.push d
    tdegs := tdegs.push td
  let mut plainLen := 0
  for nd in c.nodes do
    match nd with
    | .var 2 _ _ | .publicInput _ => break
    | _ => plainLen := plainLen + 1
  let mut userMd := 0
  for z in c.zeros do
    unless z < plainLen do
      .error "fixed ixvm vk v7: zero constraint outside plain prefix (reads stage-2 or public)"
    unless tdegs.getD z 0 < cap do
      .error "fixed ixvm vk v7: zero constraint exceeds quotient degree"
    userMd := max userMd (degs.getD z 0)
  let k := max 1 c.lookupGroupSize
  let numGroups := (c.lookups.size + k - 1) / k
  let mut lkpMd := 1
  for g in [:numGroups] do
    let start := g * k
    let stop := min (start + k) c.lookups.size
    let mut mDegs : Array Nat := Array.mkEmpty (stop - start)
    let mut sum := 0
    for j in [start:stop] do
      if let some lk := c.lookups[j]? then
        let mdL := lk.args.foldl (fun acc a => max acc (degs.getD a 0)) 0
        sum := sum + mdL
        if sum ≥ 4294967296 then
          .error "fixed ixvm vk v7: lookup group degree overflow"
        mDegs := mDegs.push mdL
    if sum + 1 ≥ 4294967296 then
      .error "fixed ixvm vk v7: lookup group product degree overflow"
    lkpMd := max lkpMd (sum + 1)
    for off in [:(stop - start)] do
      if let some lk := c.lookups[start + off]? then
        let mdL := mDegs.getD off 0
        let term := degs.getD lk.multiplicity 0 + (sum - mdL)
        if term ≥ 4294967296 then
          .error "fixed ixvm vk v7: lookup multiplicity degree overflow"
        lkpMd := max lkpMd term
  let expectedMd := max userMd lkpMd
  unless c.maxConstraintDegree == expectedMd do
    .error s!"fixed ixvm vk v7: max_constraint_degree {c.maxConstraintDegree} does not match derived {expectedMd}"
  pure ()

def readCircuitV7 (bytes : ByteArray) (pos : Nat) : Except String (SysCircuitData × Nat) := do
  let (mw, p1) ← readU16LE bytes pos
  let (pw, p2) ← readU16LE bytes p1
  let (ph, p3) ← readU32LE bytes p2
  unless (pw == 0) == (ph == 0) do
    .error s!"fixed ixvm vk v7: preprocessed_width {pw} == 0 must match preprocessed_height {ph} == 0"
  unless ph == 0 || (ph &&& (ph - 1)) == 0 do
    .error s!"fixed ixvm vk v7: preprocessed_height {ph} must be zero or a power of two"
  let (md, p4) ← readU16LE bytes p3
  let (kB, p5) ← readU8 bytes p4
  let k := kB.toNat
  unless 1 ≤ k && k ≤ 8 do
    .error s!"fixed ixvm vk v7: lookup_group_size {k} must be in 1..8"
  let (ncount, p6) ← readU16LE bytes p5
  let (lplen, p7) ← readU16LE bytes p6
  unless lplen ≤ ncount do
    .error s!"fixed ixvm vk v7: lookup_prefix_len {lplen} exceeds node_count {ncount}"
  let (nodes, p8) ← readNodesGoV7 bytes p7 0 ncount (Array.mkEmpty ncount)
  let (zcount, p9) ← readU16LE bytes p8
  let (zeros, p10) ← readU16sGo bytes p9 zcount (Array.mkEmpty zcount)
  let (lcount, p11) ← readU16LE bytes p10
  let (lookups, p12) ← readLookupsGo bytes p11 lcount (Array.mkEmpty lcount)
  let circ : SysCircuitData := {
    mainWidth := mw
    preprocessedWidth := pw
    preprocessedHeight := ph
    maxConstraintDegree := md
    lookupGroupSize := k
    lookupPrefixLen := lplen
    nodes
    zeros
    lookups
  }
  validateCircuitDataV7 circ
  pure (circ, p12)

def readCircuitsGoV7 (bytes : ByteArray) (pos : Nat) :
    Nat → Array SysCircuitData → Except String (Array SysCircuitData × Nat)
  | 0, acc => .ok (acc, pos)
  | rem + 1, acc => do
    let (c, p1) ← readCircuitV7 bytes pos
    readCircuitsGoV7 bytes p1 rem (acc.push c)

def readOptCommitV7 (bytes : ByteArray) (pos : Nat) : Except String (Option ByteArray × Nat) := do
  let (tagB, p1) ← readU8 bytes pos
  match tagB.toNat with
  | 0 => pure (none, p1)
  | 1 => do
    let (n, p2) ← readU16LE bytes p1
    unless n == 1 do
      .error s!"fixed ixvm vk v7: expected single-root preprocessed cap, got {n}"
    let (capBytes, p3) ← readBytesExact bytes p2 64
    pure (some capBytes, p3)
  | t => .error s!"fixed ixvm vk v7: invalid opt_commit tag {t}"

/-- Canonical Protocol `v7` (`Fp^5`, `num_publics = 20`) 64-byte verifying-key digest under
`BLAKE2b-512` (`personal = "ix/v7/vk/digest\0"`), matching `VkDigestV7::assert_digest` and
`PureVerifierV7.v7VkDigestPreimage`. -/
def computeVkDigestV7 (circuits : Array SysCircuitData) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  buf := pushU64LE buf 5
  buf := buf.push 1
  buf := pushU64LE buf 3
  buf := pushU64LE buf circuits.size
  for c in circuits do
    let mut degrees : Array Nat := Array.mkEmpty c.nodes.size
    for nd in c.nodes do
      let d := match nd with
        | .const _ | .publicInput _ | .isTransition => 0
        | .var _ _ _ | .isFirstRow | .isLastRow => 1
        | .add a b | .sub a b => max (degrees.getD a 0) (degrees.getD b 0)
        | .mul a b => min (degrees.getD a 0 + degrees.getD b 0) 4294967296
        | .neg a => degrees.getD a 0
      degrees := degrees.push d
    let userMaxDeg := c.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
    buf := pushU64LE buf c.mainWidth
    buf := pushU64LE buf c.preprocessedWidth
    buf := pushU64LE buf c.preprocessedHeight
    buf := pushU64LE buf c.lookups.size
    buf := pushU64LE buf c.stage2WidthV7
    buf := pushU64LE buf 20
    buf := pushU64LE buf c.lookupGroupSize
    buf := pushU64LE buf c.constraintCountV7
    buf := pushU64LE buf c.maxConstraintDegree
    buf := pushU64LE buf c.lookupPrefixLen
    buf := pushU32LE buf userMaxDeg
    buf := pushU64LE buf c.nodes.size
    for nd in c.nodes do
      match nd with
      | .const v => buf := pushU64LE (buf.push 0) v
      | .var src off col =>
        buf := pushU32LE (((buf.push 1).push src.toUInt8).push off.toUInt8) col
      | .publicInput idx => buf := pushU32LE (buf.push 2) idx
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
  return (Cryptix.CertiFRI.P3.V7.Blake2bDomain.hashBytes .v7VerifyingKey buf).toBytes

/-- Split a 64-byte digest into eight 8-byte little-endian limbs (`read_vk_digest64`). -/
def digest64Limbs (d : ByteArray) : Array (Array Nat) :=
  let byteAt (k : Nat) : Nat := (d.data.getD k 0).toNat
  let limbAt (i : Nat) : Array Nat :=
    #[ byteAt (8 * i), byteAt (8 * i + 1), byteAt (8 * i + 2), byteAt (8 * i + 3)
     , byteAt (8 * i + 4), byteAt (8 * i + 5), byteAt (8 * i + 6), byteAt (8 * i + 7) ]
  #[limbAt 0, limbAt 1, limbAt 2, limbAt 3, limbAt 4, limbAt 5, limbAt 6, limbAt 7]

/-- Strict contractive `CDHZ25` 128-bit PQ FRI parameter check aligned 100% with
`MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri` and Rust `check_cdhz25_params`
(rejects retired non-contractive binary `maxLogArity = 1` fail-closed and accepts
both `mla ∈ {3, 4}, lfp = 8` at `lb ∈ {3, 4}`). -/
def cdhz25V7ParamsOk (lb cap lfp mla q cpow qpow : Nat) : Bool :=
  cap == 0 && cpow == 0 && qpow == 28 && (
    (lb == 3 && (mla == 3 || mla == 4) && lfp == 8 && q ≥ 187) ||
    (lb == 4 && (mla == 3 || mla == 4) && lfp == 8 && q ≥ 142) ||
    (lb == 4 && mla == 3 && lfp == 8 && q == 136))

/-- Parse a Protocol `v7` (layout 8, `Fp^5` + `BLAKE2b-512`) Multi-STARK verifying key
matching `SystemDeserializeV7::read_system` and requiring exact EOF. -/
def parseIxvmKeyV7 (bytes : ByteArray) : Except String ParsedIxvmKey := do
  let (protoVer, p1) ← readU16LE bytes 0
  unless protoVer == 8 do
    .error s!"fixed ixvm vk v7: only key layout 8 (Protocol v7) is accepted, got {protoVer}"
  let (extDeg, p2) ← readU16LE bytes p1
  unless extDeg == 5 do
    .error s!"fixed ixvm vk v7: only Fp^5 quintic extension (degree 5) is accepted, got {extDeg}"
  let (friBatching, p3) ← readU16LE bytes p2
  unless friBatching == 1 do
    .error s!"fixed ixvm vk v7: only FriBatching::Tensor (tag 1) is accepted, got {friBatching}"
  let (vkDigestBytes, p4) ← readBytesExact bytes p3 64
  let (p0, q1) ← readU16LE bytes p4
  let (pp1, q2) ← readU16LE bytes q1
  let (pp2, q3) ← readU16LE bytes q2
  let (pp3, q4) ← readU16LE bytes q3
  let (pp4, q5) ← readU16LE bytes q4
  let (pp5, q6) ← readU16LE bytes q5
  let (pp6, q7) ← readU16LE bytes q6
  let (pp7, q7b) ← readU16LE bytes q7
  unless pp7 == 1 do
    .error s!"fixed ixvm vk v7: stage-1 pinning is required, got {pp7}"
  let cdhzOk := cdhz25V7ParamsOk p0 pp1 pp2 pp3 pp4 pp5 pp6
  unless cdhzOk do
    .error s!"fixed ixvm vk v7: FRI parameters (lb={p0}, cap={pp1}, lfp={pp2}, mla={pp3}, q={pp4}, cpow={pp5}, qpow={pp6}) outside proved CDHZ25 v7 presets"
  let (n, q8) ← readU16LE bytes q7b
  unless n > 0 do
    .error "fixed ixvm vk v7: system must have at least one circuit"
  let (circuits, q9) ← readCircuitsGoV7 bytes q8 n (Array.mkEmpty n)
  let maxQd := 2 ^ p0
  let maxLogDeg := if p0 == 3 then 25 else 23
  let maxH := 2 ^ maxLogDeg
  let v7RoundBudget : Nat := 432345563724251136
  let mut maxZb : Nat := 0
  let mut maxCb : Nat := 0
  let mut maxLen : Nat := 3
  for c in circuits do
    unless c.preprocessedHeight ≤ maxH do
      .error s!"fixed ixvm vk v7: preprocessed_height {c.preprocessedHeight} exceeds 2^{maxLogDeg}"
    unless quotientDegreeOf c.maxConstraintDegree ≤ maxQd do
      .error s!"fixed ixvm vk v7: circuit quotient_degree {quotientDegreeOf c.maxConstraintDegree} exceeds 2^{p0}"
    let mut degs : Array Nat := Array.mkEmpty c.nodes.size
    let mut tdegs : Array Nat := Array.mkEmpty c.nodes.size
    let mut maxD : Nat := 0
    let mut maxT : Nat := 0
    for nd in c.nodes do
      let d := match nd with
        | .const _ | .publicInput _ | .isTransition => 0
        | .var _ _ _ | .isFirstRow | .isLastRow => 1
        | .add a b | .sub a b => max (degs.getD a 0) (degs.getD b 0)
        | .mul a b => degs.getD a 0 + degs.getD b 0
        | .neg a => degs.getD a 0
      let td := match nd with
        | .isTransition => 1
        | .add a b | .sub a b => max (tdegs.getD a 0) (tdegs.getD b 0)
        | .mul a b => tdegs.getD a 0 + tdegs.getD b 0
        | .neg a => tdegs.getD a 0
        | _ => 0
      degs := degs.push d
      tdegs := tdegs.push td
      maxD := max maxD d
      maxT := max maxT td
    let nodeUb := maxD * maxH + maxT * (maxH - 1)
    let baseUb := max nodeUb maxH
    let zdeg := max ((c.lookupGroupSize + 1) * baseUb) (maxH * (quotientDegreeOf c.maxConstraintDegree + 1))
    maxZb := max maxZb zdeg
    maxCb := max maxCb c.constraintCountV7
    for lk in c.lookups do
      maxLen := max maxLen lk.args.size
  let cosetPerCirc : Nat := if p0 == 3 then 2147483648 else 1073741824
  unless 14 * (maxCb - 1) ≤ v7RoundBudget && 14 * maxZb + n * cosetPerCirc ≤ v7RoundBudget &&
      393216 * maxLen ≤ v7RoundBudget do
    .error "fixed ixvm vk v7: system exceeds Protocol v7 QROM-Q1 V7_ROUND_BUDGET"
  unless vkDigestBytes == computeVkDigestV7 circuits do
    .error "fixed ixvm vk v7: canonical circuit digest mismatch"
  let (preprocessedCommit, q10) ← readOptCommitV7 bytes q9
  let (preprocessedIndices, q11) ← readOptIndicesGo bytes q10 0 preprocessedCommit.isSome n
    (Array.mkEmpty n)
  checkTrailerRanked circuits preprocessedIndices preprocessedCommit.isSome
  unless q11 == bytes.size do
    .error s!"fixed ixvm vk v7: trailing bytes ({bytes.size - q11} unread)"
  pure {
    vkDigestBytes
    params := {
      logBlowup := p0
      capHeight := pp1
      logFinalPolyLen := pp2
      maxLogArity := pp3
      numQueries := pp4
      commitPowBits := pp5
      queryPowBits := pp6
    }
    circuits
    preprocessedCommit
    preprocessedIndices
  }

/-- The 7 Protocol `v7` transcript shape limbs of one circuit, in exact
`SystemDeserializeV7::read_sys_circuit` order. -/
def circuitShapeLimbsV7 (c : SysCircuitData) : List (Array Nat) :=
  [ u64Bytes c.constraintCountV7
  , u64Bytes c.maxConstraintDegree
  , u64Bytes c.preprocessedHeight
  , u64Bytes c.preprocessedWidth
  , u64Bytes c.mainWidth
  , u64Bytes c.stage2WidthV7
  , u64Bytes c.lookupGroupSize ]

/-- Full Protocol `v7` transcript seed + shape u64 limbs (`24 + 7 * pk.circuits.size` rows,
layout 8 with `stage_1_pinning = 1`), matching `CONST_TLIMBS_V7` and `SHAPE_TLIMB_BASE_V7 = 24`. -/
def buildTlimbsV7 (pk : ParsedIxvmKey) : Array (Array Nat) :=
  let seedHead : List (Array Nat) :=
    [ u64Bytes 5, u64Bytes 1, u64Bytes 3, u64Bytes 1
    , u64Bytes pk.params.logBlowup
    , u64Bytes pk.params.capHeight
    , u64Bytes pk.params.logFinalPolyLen
    , u64Bytes pk.params.maxLogArity
    , u64Bytes pk.params.numQueries
    , u64Bytes pk.params.commitPowBits
    , u64Bytes pk.params.queryPowBits
    , u64Bytes 1 ]
  let shapeHead : List (Array Nat) :=
    [ u64Bytes 5, u64Bytes 1, u64Bytes 3 ] ++
      (digest64Limbs pk.vkDigestBytes).toList ++
      [ u64Bytes pk.circuits.size ]
  let shapeCircuits : List (Array Nat) :=
    pk.circuits.toList.flatMap circuitShapeLimbsV7
  (seedHead ++ shapeHead ++ shapeCircuits).toArray

def addCircuitsV7 (items : List (SysCircuitData × Option Nat))
    (nodes : Array SysNodeData) (ids : Array Nat)
    (lkRows : Array LookupSpan) (circRows : Array (Array Nat))
    (spans : Array CircuitSpan) :
    Array SysNodeData × Array Nat × Array LookupSpan × Array (Array Nat) × Array CircuitSpan :=
  match items with
  | [] => (nodes, ids, lkRows, circRows, spans)
  | (c, prepOpt) :: rest =>
    let nodeBase := nodes.size
    let nodes' := nodes ++ c.nodes
    let zeroBase := ids.size
    let ids1 := ids ++ c.zeros
    let lkBase := lkRows.size
    let (ids2, lkRows') := addLookups c.lookups.toList ids1 lkRows
    let prepPlus1 := match prepOpt with | none => 0 | some v => v + 1
    let cRow : Array Nat :=
      #[ nodeBase, c.nodes.size, zeroBase, c.zeros.size,
         c.maxConstraintDegree, lkBase, c.lookups.size,
         c.lookupGroupSize, c.mainWidth, c.preprocessedWidth,
         c.preprocessedHeight, c.stage2WidthV7, prepPlus1 ]
    let circRows' := circRows.push cRow
    let spans' := spans.push ⟨nodeBase, zeroBase, lkBase⟩
    addCircuitsV7 rest nodes' ids2 lkRows' circRows' spans'

/-- Build the flattened table representation of a parsed Protocol `v7` verifying key and its
64-byte `B2M16` digest. -/
def FlatIxvmTables.ofParsedV7 (pk : ParsedIxvmKey) (digestBytes : ByteArray) : FlatIxvmTables :=
  let items := zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList
  let (nodes, ids, lookups, circuits, circuitSpans) := addCircuitsV7 items #[] #[] #[] #[] #[]
  let (prepCap, hasCommit) := match pk.preprocessedCommit with
    | none => (#[], 0)
    | some cap => (digest64Limbs cap, 1)
  {
    digestWords := MultiStark.FixedIxvmKey.digestWords digestBytes
    params := pk.params
    nodes
    ids
    lookups
    circuits
    circuitSpans
    tlimbs := buildTlimbsV7 pk
    prepCap
    hasCommit
  }

/-- The Protocol `v7` fixed-`IxVM`-VK aggregator template (before table population):
`MultiStark.aggregateV7Source` with `AggregationV7`'s `kind = 0` entry points spliced to
`FixedIxvmKeyV7` and `V7.fixedIxvmKeyV7` appended. -/
def aggregateV7SourceFixedTemplate : Modules.Program Nat :=
  let overrides := match MultiStark.V7.aggregationV7FixedOverrides.findModule? "AggregationV7" with
    | some m => match m.body with
      | .definitions d => d.program.functions
      | .alias _ => []
    | none => []
  (overrideModuleFns "AggregationV7" overrides MultiStark.aggregateV7Source).append
    MultiStark.V7.fixedIxvmKeyV7

#aiur_check MultiStark.aggregateV7Libraries.append (MultiStark.aggregateV7Source.append MultiStark.V7.sysNodeTemplatesV7)
#aiur_check MultiStark.aggregateV7Libraries.append aggregateV7SourceFixedTemplate

/-- Replace ONLY module `FixedIxvmKeyV7`'s `tables` and `consts` inside `prog`. -/
def patchFixedIxvmV7Module (tables : List (Generic.Table Nat)) (consts : List (String × Nat))
    (prog : Modules.Program Nat) : Modules.Program Nat :=
  { prog with
    modules := prog.modules.map fun m =>
      if m.name == "FixedIxvmKeyV7" then
        { m with body := match m.body with
          | .definitions d => .definitions { d with program := { d.program with
              tables := d.program.tables.map fun t =>
                match tables.find? (·.name == t.name) with
                | some t' => { t with rows := t'.rows }
                | none => t
              consts := d.program.consts.map fun c =>
                match consts.find? (·.1 == c.name) with
                | some (_, v) => ⟨c.name, .literal v⟩
                | none => c } }
          | body => body }
      else m }

/-- Round `n` up to the smallest power of two `>= minPow2` (with `minPow2` a power of two). -/
private def padToGridPow2 (n minPow2 : Nat) : Nat :=
  let rec go (p fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | fuel' + 1 => if p ≥ n then p else go (p * 2) fuel'
  go minPow2 32

/-- Populate `FixedIxvmKeyV7`'s constants and `{2^16, 2^12}` grid-aligned tables inside
`aggregateV7SourceFixedTemplate` from a Protocol `v7` `IxVM` verifying key and its 64-byte
`B2M16` digest.

Grid alignment matches the Protocol `v7` `mla = 4, lfp = 8` 4-round FRI schedule:
- `key_node`: 4-way packed `(SysNodeV7, SysNodeV7, SysNodeV7, SysNodeV7)` padded to `>= 2^16`
  (merges into `UInt8::pair_inputs` at `2^16`).
- `key_id`: 2-way packed `[Field; 2]` padded to `>= 2^16` (merges into `2^16`).
- `key_lookup`, `key_circuit`, `key_tlimb`, and non-empty `key_prep_cap`: padded with canonical
  zero rows to `>= 2^12` (`4,096` rows, merging all four onto the single `2^12` FRI level). -/
def aggregateV7SourceWithIxvmKeyFromDigest (vkBytes digestBytes : ByteArray) :
    Except String (Modules.Program Nat) := do
  unless digestBytes.size == 64 do
    .error s!"fixed ixvm vk v7: expected 64-byte B2M16 digest, got {digestBytes.size}"
  let pk ← parseIxvmKeyV7 vkBytes
  let tbl := FlatIxvmTables.ofParsedV7 pk digestBytes
  unless tbl.nodes.size < 67108864 && tbl.ids.size < 33554432 &&
      tbl.lookups.size < 4294967296 do
    .error "fixed ixvm vk v7: table row count exceeds packed index bound"
  let templates ← match MultiStark.V7.sysNodeTemplatesV7.modules.findSome? fun m => match m.body with
      | .definitions d => d.program.tables.find? (·.name == "node_templates")
      | _ => none with
    | some t => .ok t.rows.toArray
    | none => .error "fixed ixvm vk v7: missing sysNodeTemplatesV7"
  let nodeRowsArr := (← tbl.nodes.toList.mapM (instantiateSysNode templates)).toArray
  let padNode ← instantiateSysNode templates (.const 0)
  let lit (n : Nat) : Generic.Expr Nat := .literal n
  let idxRows (count : Nat) : List (Generic.Expr Nat) :=
    (List.range count).map fun i => .tuple [lit i]
  let arrRow (vals : Array Nat) : Generic.Expr Nat := .array (vals.toList.map lit)
  let zeroArrRow (w : Nat) : Generic.Expr Nat := .array (List.replicate w (lit 0))

  -- Pack `key_node` 4-way and pad to power-of-two `>= 65,536` (`2^16`).
  let nodeGroups := (nodeRowsArr.size + 3) / 4
  let nodeGrid := padToGridPow2 nodeGroups 65536
  let packedNodeRows : List (Generic.Expr Nat) :=
    (List.range nodeGrid).map fun q =>
      let b := 4 * q
      .tuple [
        nodeRowsArr.getD b padNode,
        nodeRowsArr.getD (b + 1) padNode,
        nodeRowsArr.getD (b + 2) padNode,
        nodeRowsArr.getD (b + 3) padNode]

  -- Pack `key_id` 2-way and pad to power-of-two `>= 65,536` (`2^16`).
  let idGroups := (tbl.ids.size + 1) / 2
  let idGrid := padToGridPow2 idGroups 65536
  let packedIdRows : List (Generic.Expr Nat) :=
    (List.range idGrid).map fun q =>
      let b := 2 * q
      .array [lit (tbl.ids.getD b 0), lit (tbl.ids.getD (b + 1) 0)]

  -- Pad `key_lookup`, `key_circuit`, `key_tlimb`, and non-empty `key_prep_cap` to `>= 4,096` (`2^12`).
  let lkGrid := padToGridPow2 tbl.lookups.size 4096
  let lkRows :=
    (tbl.lookups.toList.map fun lk =>
      .array [lit lk.multiplicity, lit lk.argBase, lit lk.argCount]) ++
    List.replicate (lkGrid - tbl.lookups.size) (zeroArrRow 3)

  let circGrid := padToGridPow2 tbl.circuits.size 4096
  let circRows :=
    tbl.circuits.toList.map arrRow ++
    List.replicate (circGrid - tbl.circuits.size) (zeroArrRow 13)

  let tlimbGrid := padToGridPow2 tbl.tlimbs.size 4096
  let tlimbRows :=
    tbl.tlimbs.toList.map arrRow ++
    List.replicate (tlimbGrid - tbl.tlimbs.size) (zeroArrRow 8)

  let (prepCapGrid, prepCapRows) :=
    if tbl.prepCap.isEmpty then
      (0, [])
    else
      let g := padToGridPow2 tbl.prepCap.size 4096
      (g, tbl.prepCap.toList.map arrRow ++ List.replicate (g - tbl.prepCap.size) (zeroArrRow 8))

  let nodeTy : Generic.Ty := .named "SystemDeserializeV7::SysNodeV7" []
  let tables : List (Generic.Table Nat) := [
    ⟨"node_inputs", .tuple [.field], idxRows nodeGrid⟩,
    ⟨"node_values", .tuple [nodeTy, nodeTy, nodeTy, nodeTy], packedNodeRows⟩,
    ⟨"id_inputs", .tuple [.field], idxRows idGrid⟩,
    ⟨"id_values", .array .field 2, packedIdRows⟩,
    ⟨"lookup_inputs", .tuple [.field], idxRows lkGrid⟩,
    ⟨"lookup_values", .array .field 3, lkRows⟩,
    ⟨"circuit_inputs", .tuple [.field], idxRows circGrid⟩,
    ⟨"circuit_values", .array .field 13, circRows⟩,
    ⟨"tlimb_inputs", .tuple [.field], idxRows tlimbGrid⟩,
    ⟨"tlimb_values", .array .field 8, tlimbRows⟩,
    ⟨"prep_cap_inputs", .tuple [.field], idxRows prepCapGrid⟩,
    ⟨"prep_cap_values", .array .field 8, prepCapRows⟩]
  let d := tbl.digestWords
  let consts : List (String × Nat) := [
    ("DIGEST_0", d.getD 0 0), ("DIGEST_1", d.getD 1 0),
    ("DIGEST_2", d.getD 2 0), ("DIGEST_3", d.getD 3 0),
    ("DIGEST_4", d.getD 4 0), ("DIGEST_5", d.getD 5 0),
    ("DIGEST_6", d.getD 6 0), ("DIGEST_7", d.getD 7 0),
    ("DIGEST_8", d.getD 8 0), ("DIGEST_9", d.getD 9 0),
    ("DIGEST_10", d.getD 10 0), ("DIGEST_11", d.getD 11 0),
    ("DIGEST_12", d.getD 12 0), ("DIGEST_13", d.getD 13 0),
    ("DIGEST_14", d.getD 14 0), ("DIGEST_15", d.getD 15 0),
    ("PARAMS_0", tbl.params.logBlowup),
    ("PARAMS_1", tbl.params.capHeight),
    ("PARAMS_2", tbl.params.logFinalPolyLen),
    ("PARAMS_3", tbl.params.maxLogArity),
    ("PARAMS_4", tbl.params.numQueries),
    ("PARAMS_5", tbl.params.commitPowBits),
    ("PARAMS_6", tbl.params.queryPowBits),
    ("CIRCUITS", tbl.circuits.size),
    ("TLIMBS", tbl.tlimbs.size),
    ("HAS_COMMIT", tbl.hasCommit),
    ("HAS_UNSEG_ROM", if pk.circuits.any circuitHasUnsegmentedRom then 1 else 0),
    ("MSG_LEN", pk.circuits.foldl (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3)]
  pure (patchFixedIxvmV7Module tables consts aggregateV7SourceFixedTemplate)

/-- Export-time Protocol `v7` fixed-`IxVM`-VK source specialized to `vkBytes`. -/
def aggregateV7SourceWithIxvmKey (vkBytes : ByteArray) : Except String (Modules.Program Nat) :=
  aggregateV7SourceWithIxvmKeyFromDigest vkBytes (Cryptix.B2M16.root vkBytes).toBytes

/-- Goldilocks-instantiated Protocol `v7` aggregator program specialized to `vkBytes`
(with unused `UInt8::byte_inputs` / `sum_inputs` tables stripped for single-table FRI). -/
def aggregateV7ProgramWithIxvmKey (vkBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.V7.stripUnusedU8Tables
    (MultiStark.withAggregateV7Libraries (← aggregateV7SourceWithIxvmKey vkBytes)))

/-- Source identity of the Protocol `v7` fixed-`IxVM`-VK aggregator template. -/
def fixedV7TemplateDigest : String :=
  aiur_eval% MultiStark.hexDigest (reprStr
    (MultiStark.V7.stripUnusedU8Tables (MultiStark.withAggregateV7Libraries aggregateV7SourceFixedTemplate)))

/-- Source-identity digest of a Protocol `v7` fixed-`IxVM`-VK aggregator program. -/
def aggregateV7DigestWithIxvmKey (vkBytes : ByteArray) : Except String String := do
  let _ ← parseIxvmKeyV7 vkBytes
  pure (MultiStark.hexDigest (fixedV7TemplateDigest ++ ":" ++ bytesHexDigest vkBytes))

/-- Function groups extending `MultiStark.aggregateV7FunctionGroups` with compact,
hot/cold-separated circuits for `FixedIxvmKeyV7::*`. -/
def fixedIxvmV7FunctionGroups : List (String × List String) :=
  MultiStark.aggregateV7FunctionGroups ++ [
    ("fixed_ixvm_v7_eval", [
      "FixedIxvmKeyV7::eval_at_fixed",
      "FixedIxvmKeyV7::fold_roots_fixed"]),
    ("fixed_ixvm_v7_logup", [
      "FixedIxvmKeyV7::logup_fingerprint_fixed",
      "FixedIxvmKeyV7::logup_steps_fold_fixed",
      "FixedIxvmKeyV7::ood_loop_fixed"]),
    ("fixed_ixvm_v7_meta", [
      "FixedIxvmKeyV7::fixed_tlimbs",
      "FixedIxvmKeyV7::node_const_opt_fixed",
      "FixedIxvmKeyV7::lookup_memseg_width_fixed",
      "FixedIxvmKeyV7::circuit_memseg_width_fixed",
      "FixedIxvmKeyV7::node_is_main_cur_fixed",
      "FixedIxvmKeyV7::node_is_neg_main_cur_fixed",
      "FixedIxvmKeyV7::lookup_is_call_pull_fixed",
      "FixedIxvmKeyV7::circuit_call_pulls_fixed",
      "FixedIxvmKeyV7::lookup_rom_pull_width_fixed",
      "FixedIxvmKeyV7::circuit_unseg_rom_width_rest_fixed",
      "FixedIxvmKeyV7::circuit_unseg_rom_width_fixed",
      "FixedIxvmKeyV7::select_active_fixed"]),
    ("fixed_ixvm_v7_ctrl", [
      "FixedIxvmKeyV7::circuit_row_weights_fixed",
      "FixedIxvmKeyV7::assert_circuits_qd_ok_fixed",
      "FixedIxvmKeyV7::assert_unsegmented_rom_shards_ok_fixed",
      "FixedIxvmKeyV7::system_rom_widths_fixed",
      "FixedIxvmKeyV7::lookups_ok_fixed",
      "FixedIxvmKeyV7::assert_batch_bounds_fixed",
      "FixedIxvmKeyV7::shard_budget_rows_fixed",
      "FixedIxvmKeyV7::batch_budget_rows_fixed",
      "FixedIxvmKeyV7::assert_row_budget_fixed",
      "FixedIxvmKeyV7::assert_closure_widths_ok_fixed",
      "FixedIxvmKeyV7::split_shard_pins_fixed",
      "FixedIxvmKeyV7::assert_shard_pins_shape_fixed",
      "FixedIxvmKeyV7::assert_batch_pins_shape_fixed",
      "FixedIxvmKeyV7::batch_challenges_fixed",
      "FixedIxvmKeyV7::verify_shard_fixed",
      "FixedIxvmKeyV7::verify_shards_fixed",
      "FixedIxvmKeyV7::verify_batch_fixed",
      "AggregationV7::aggr_verify_child_fixed",
      "AggregationV7::aggr_verify_range_fixed_v7"])
  ]

/-- Compile the Protocol `v7` fixed-`IxVM`-VK aggregator package (`Aiur.Artifact.package`)
for `vkBytes` (`stark-export export-trace --aggregate-v7 --ixvm-vk <vk>`). -/
def compileAggregateV7WithIxvmKeyPackage (vkBytes : ByteArray)
    (groups : List (String × List String) := fixedIxvmV7FunctionGroups)
    (trace : Bool := true) : IO ByteArray := do
  let program ← IO.ofExcept (aggregateV7ProgramWithIxvmKey vkBytes)
  let prepared ← IO.ofExcept (Modules.prepareWithKey ZMod.val program [MultiStark.aggregateV7Entry])
  let specialized ← IO.ofExcept
    (Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
  let inlined ← IO.ofExcept
    (Inlining.prepareChecked specialized.program specialized.valid.1
      specialized.inlineNames prepared.entries)
  let exported ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallelFromInlined MultiStark.modulus ZMod.val
        inlined.program inlined.valid.1 prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported MultiStark.modulus ZMod.val circuits)

end MultiStark.FixedIxvmKey
