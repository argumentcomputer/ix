import MultiStark.Program
import MultiStark.Package
import MultiStark.FunctionGroups
import MultiStark.Modules.FixedIxvmKey
import Aiur.Artifact
import Aiur.Trace.Export
import Blake3.Pure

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
        if c < MultiStark.modulus then
          pure (.const c, p2)
        else
          .error s!"fixed ixvm vk: non-canonical Goldilocks constant {c} at node {nodeIdx}"
      | 2 => do
        let (idxB, p2) ← readU8 bytes p1
        pure (.publicInput idxB.toNat, p2)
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
  pure ({
    mainWidth := mw
    preprocessedWidth := pw
    preprocessedHeight := ph
    maxConstraintDegree := md
    lookupGroupSize := k
    lookupPrefixLen := lplen
    nodes
    zeros
    lookups
  }, p12)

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
  let (n, q8) ← readU16LE bytes q7b
  let (circuits, q9) ← readCircuitsGo bytes q8 n (Array.mkEmpty n)
  let (preprocessedCommit, q10) ← readOptCommit bytes q9
  let (preprocessedIndices, q11) ← readOptIndicesGo bytes q10 0 preprocessedCommit.isSome n
    (Array.mkEmpty n)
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

/-- Eight little-endian `u32` words of a 32-byte digest (`Blake3::pack_digest`). -/
def digestWords (d : ByteArray) : Array Nat :=
  let byteAt (k : Nat) : Nat := (d.data.getD k 0).toNat
  let wordAt (i : Nat) : Nat :=
    byteAt (4 * i) + 256 * byteAt (4 * i + 1) +
      65536 * byteAt (4 * i + 2) + 16777216 * byteAt (4 * i + 3)
  #[wordAt 0, wordAt 1, wordAt 2, wordAt 3, wordAt 4, wordAt 5, wordAt 6, wordAt 7]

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

/-- Full transcript seed + shape u64 limbs (`18 + 7 * pk.circuits.size` rows), matching
`SystemDeserialize::read_system`'s `Lists::concat(seed_head, shape_body)`. -/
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
#aiur_check MultiStark.libraries.append aggregateSourceFixedTemplate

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
Protocol `v6` `IxVM` verifying key and its 32-byte BLAKE3 digest. -/
def aggregateSourceWithIxvmKeyFromDigest (vkBytes digestBytes : ByteArray) :
    Except String (Modules.Program Nat) := do
  unless digestBytes.size == 32 do
    .error s!"fixed ixvm vk: expected 32-byte digest, got {digestBytes.size}"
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
    ("MSG_LEN", pk.circuits.foldl (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3)]
  pure (patchFixedIxvmModule tables consts aggregateSourceFixedTemplate)

/-- Pure-Lean variant computing the BLAKE3 digest via `Blake3.Pure.hash` (for formal proofs). -/
def aggregateSourceWithIxvmKeyPure (vkBytes : ByteArray) : Except String (Modules.Program Nat) :=
  aggregateSourceWithIxvmKeyFromDigest vkBytes (Blake3.Pure.hash vkBytes).val

/-- Export-time variant computing the BLAKE3 digest via `Blake3.Pure.hash`. -/
def aggregateSourceWithIxvmKey (vkBytes : ByteArray) : Except String (Modules.Program Nat) :=
  aggregateSourceWithIxvmKeyFromDigest vkBytes (Blake3.Pure.hash vkBytes).val

/-- Goldilocks-instantiated aggregator program specialized to `(vkBytes, digestBytes)`. -/
def aggregateProgramWithIxvmKeyFromDigest (vkBytes digestBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.withLibraries (← aggregateSourceWithIxvmKeyFromDigest vkBytes digestBytes))

/-- Pure-Lean Goldilocks aggregator program specialized to `vkBytes`. -/
def aggregateProgramWithIxvmKeyPure (vkBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.withLibraries (← aggregateSourceWithIxvmKeyPure vkBytes))

/-- Export-time Goldilocks aggregator program specialized to `vkBytes`. -/
def aggregateProgramWithIxvmKey (vkBytes : ByteArray) :
    Except String (Modules.Program MultiStark.F) := do
  pure (MultiStark.withLibraries (← aggregateSourceWithIxvmKey vkBytes))

/-- Source identity of the fixed-`IxVM`-VK aggregator template (computed at compile time). -/
def fixedTemplateDigest : String :=
  aiur_eval% MultiStark.hexDigest (reprStr (MultiStark.withLibraries aggregateSourceFixedTemplate))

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
      "FixedIxvmKey::select_active_fixed"]),
    ("fixed_ixvm_ctrl", [
      "FixedIxvmKey::circuit_row_weights_fixed",
      "FixedIxvmKey::system_rom_widths_fixed",
      "FixedIxvmKey::lookups_ok_fixed",
      "FixedIxvmKey::assert_batch_bounds_fixed",
      "FixedIxvmKey::assert_closure_widths_ok_fixed",
      "FixedIxvmKey::batch_challenges_fixed",
      "FixedIxvmKey::verify_shard_fixed",
      "FixedIxvmKey::verify_shards_fixed",
      "FixedIxvmKey::verify_batch_fixed",
      "Aggregation::aggr_verify_child_fixed",
      "Aggregation::aggr_verify_range_fixed"])
  ]

/-- Compile the fixed-`IxVM`-VK aggregator package (`Aiur.Artifact.package`) for `vkBytes`. -/
def compileAggregateWithIxvmKeyPackage (vkBytes : ByteArray)
    (groups : List (String × List String) := fixedIxvmFunctionGroups)
    (trace : Bool := true) : IO ByteArray := do
  let program ← IO.ofExcept (aggregateProgramWithIxvmKey vkBytes)
  let prepared ← IO.ofExcept (Modules.prepare program [MultiStark.aggregateEntry])
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallel MultiStark.modulus ZMod.val
        prepared.environment.source prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.package exported MultiStark.modulus ZMod.val circuits)

end MultiStark.FixedIxvmKey
