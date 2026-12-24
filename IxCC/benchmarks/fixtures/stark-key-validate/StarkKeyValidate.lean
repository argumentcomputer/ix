/-! K4 / Self-Hosted `stark-key-validate`: standalone total pure-Lean `ByteArray`
Protocol `v6` Multi-STARK verifying-key structural + BLAKE3 validation kernel,
modeled directly on `Ix/Cert/MultiStark/StarkKey.lean`.

Exercises the full Protocol `v6` validation pipeline over a deterministic
stream of synthetic multi-circuit verifying keys (80% valid, 20% cycling
through 4 tamper negative controls: `vk_digest` flip, `Stage2` constraint leak,
non-canonical Goldilocks constant `== p`, and trailing-byte EOF violation):
1. Strict wire decode (`protoVer == 6`, `extDeg == 3`, `friBatching == 1`,
   canonical Goldilocks `ConstBig`, topological child order, exact EOF).
2. Protocol `v6` 128-bit security floor.
3. Per-circuit metadata, topological DAG check, `u32`-bounded degree
   recomputation, column & public-input bounds, `lookup_prefix_len` isolation,
   descending topological `Stage2` reachability sweep from `zeros`, analytical
   LogUp degree derivation, and PCS blowup budget (`quotientDegree <= 2^logBlowup`).
4. Canonical `vkDigestPreimage` serialization + two-pass pure-Lean
   `BLAKE3_derive_key("multi-stark/v6/vk")` verification + preprocessed trailer.
5. Final 32-byte raw BLAKE3 content digest (`hashBytes`).

Returns `validCount * 1000000007 + foldHash`. -/

namespace StarkKeyValidateBench

/-! ### 1. Pure `ByteArray` BLAKE3 (`hashBytes` + `deriveKeyBytes`) -/

def iv : Array UInt32 := #[
  0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
  0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19
]

def sched0 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def sched1 : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
def sched2 : Array Nat := #[3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1]
def sched3 : Array Nat := #[10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6]
def sched4 : Array Nat := #[12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4]
def sched5 : Array Nat := #[9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7]
def sched6 : Array Nat := #[11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13]

def flagChunkStart : UInt32 := 1
def flagChunkEnd : UInt32 := 2
def flagParent : UInt32 := 4
def flagRoot : UInt32 := 8
def flagDeriveKeyContext : UInt32 := 32
def flagDeriveKeyMaterial : UInt32 := 64

/-- ASCII bytes of `"multi-stark/v6/vk"` (17 bytes). -/
def vkCtxBytes : ByteArray := ⟨#[
  0x6d, 0x75, 0x6c, 0x74, 0x69, 0x2d, 0x73, 0x74, 0x61, 0x72, 0x6b,
  0x2f, 0x76, 0x36, 0x2f, 0x76, 0x6b
]⟩

@[inline] def rotr32 (w c : UInt32) : UInt32 :=
  (w >>> c) ||| (w <<< (32 - c))

@[inline] def g (st : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 :=
  let va := st[a]!
  let vb := st[b]!
  let vc := st[c]!
  let vd := st[d]!
  let va := va + vb + mx
  let vd := rotr32 (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotr32 (vb ^^^ vc) 12
  let va := va + vb + my
  let vd := rotr32 (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotr32 (vb ^^^ vc) 7
  (((st.set! a va).set! b vb).set! c vc).set! d vd

def b3Round (st msg : Array UInt32) (s : Array Nat) : Array UInt32 :=
  let st := g st 0 4 8 12 msg[s[0]!]! msg[s[1]!]!
  let st := g st 1 5 9 13 msg[s[2]!]! msg[s[3]!]!
  let st := g st 2 6 10 14 msg[s[4]!]! msg[s[5]!]!
  let st := g st 3 7 11 15 msg[s[6]!]! msg[s[7]!]!
  let st := g st 0 5 10 15 msg[s[8]!]! msg[s[9]!]!
  let st := g st 1 6 11 12 msg[s[10]!]! msg[s[11]!]!
  let st := g st 2 7 8 13 msg[s[12]!]! msg[s[13]!]!
  g st 3 4 9 14 msg[s[14]!]! msg[s[15]!]!

def compress (cv msg : Array UInt32) (counter : UInt64) (blockLen flags : UInt32) : Array UInt32 :=
  let st : Array UInt32 := #[
    cv[0]!, cv[1]!, cv[2]!, cv[3]!, cv[4]!, cv[5]!, cv[6]!, cv[7]!,
    iv[0]!, iv[1]!, iv[2]!, iv[3]!,
    counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags
  ]
  let st := b3Round st msg sched0
  let st := b3Round st msg sched1
  let st := b3Round st msg sched2
  let st := b3Round st msg sched3
  let st := b3Round st msg sched4
  let st := b3Round st msg sched5
  let st := b3Round st msg sched6
  #[
    st[0]! ^^^ st[8]!,  st[1]! ^^^ st[9]!,  st[2]! ^^^ st[10]!, st[3]! ^^^ st[11]!,
    st[4]! ^^^ st[12]!, st[5]! ^^^ st[13]!, st[6]! ^^^ st[14]!, st[7]! ^^^ st[15]!
  ]

@[inline] def getByteOrZero (buf : ByteArray) (offset len idx : Nat) : UInt32 :=
  if idx < len then (buf.get! (offset + idx)).toUInt32 else 0

def blockWords (buf : ByteArray) (offset len : Nat) : Array UInt32 := Id.run do
  let mut out := Array.emptyWithCapacity 16
  for w in [0:16] do
    let base := w * 4
    let b0 := getByteOrZero buf offset len base
    let b1 := getByteOrZero buf offset len (base + 1)
    let b2 := getByteOrZero buf offset len (base + 2)
    let b3 := getByteOrZero buf offset len (base + 3)
    out := out.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return out

def cvBytes (cv : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:8] do
    let w := cv[i]!
    out := out.push w.toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 24).toUInt8
  return out

structure B3Output where
  cv : Array UInt32
  block : Array UInt32
  blockLen : UInt32
  counter : UInt64
  flags : UInt32

def B3Output.chainingValue (o : B3Output) : Array UInt32 :=
  compress o.cv o.block o.counter o.blockLen o.flags

def chunkLoop (flags : UInt32) (buf : ByteArray) (counter : UInt64) :
    Nat → Nat → Nat → Array UInt32 → Bool → B3Output
  | 0, offset, rem, cv, isStart =>
    { cv, block := blockWords buf offset rem, blockLen := rem.toUInt32,
      counter, flags := flags ||| (if isStart then flagChunkStart else 0) ||| flagChunkEnd }
  | fuel + 1, offset, rem, cv, isStart =>
    let sf := if isStart then flagChunkStart else 0
    if rem ≤ 64 then
      { cv, block := blockWords buf offset rem, blockLen := rem.toUInt32,
        counter, flags := flags ||| sf ||| flagChunkEnd }
    else
      let next := compress cv (blockWords buf offset 64) counter 64 (flags ||| sf)
      chunkLoop flags buf counter fuel (offset + 64) (rem - 64) next false

def parentOutput (key : Array UInt32) (flags : UInt32) (left right : Array UInt32) : B3Output :=
  let block : Array UInt32 := #[
    left[0]!, left[1]!, left[2]!, left[3]!, left[4]!, left[5]!, left[6]!, left[7]!,
    right[0]!, right[1]!, right[2]!, right[3]!, right[4]!, right[5]!, right[6]!, right[7]!
  ]
  { cv := key, block, blockLen := 64, counter := 0, flags := flags ||| flagParent }

def largestPow2Lt (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, p => p
    | fuel + 1, p => if p * 2 < n then go fuel (p * 2) else p
  go 64 1

def subtree (key : Array UInt32) (flags : UInt32) (buf : ByteArray) :
    Nat → Nat → Nat → Nat → B3Output
  | 0, offset, len, counter => chunkLoop flags buf counter.toUInt64 16 offset len key true
  | fuel + 1, offset, len, counter =>
    if len ≤ 1024 then chunkLoop flags buf counter.toUInt64 16 offset len key true
    else
      let split := largestPow2Lt len
      let left := subtree key flags buf fuel offset split counter
      let right := subtree key flags buf fuel (offset + split) (len - split) (counter + split / 1024)
      parentOutput key flags left.chainingValue right.chainingValue

def digestCV (key : Array UInt32) (flags : UInt32) (buf : ByteArray) : Array UInt32 :=
  let out := subtree key flags buf 64 0 buf.size 0
  compress out.cv out.block 0 out.blockLen (out.flags ||| flagRoot)

def hashBytes (buf : ByteArray) : ByteArray :=
  cvBytes (digestCV iv 0 buf)

def deriveKeyBytes (ctx buf : ByteArray) : ByteArray :=
  let ctxCv := digestCV iv flagDeriveKeyContext ctx
  cvBytes (digestCV ctxCv flagDeriveKeyMaterial buf)

/-! ### 2. Protocol `v6` Verifying-Key AST & Helpers -/

def MAX_LOOKUP_GROUP : Nat := 8
def LOOKUP_NUM_PUBLICS : Nat := 12
def MAX_NODE_DEGREE : Nat := 0xFFFFFFFF
def MAX_PROOF_OF_WORK_BITS : Nat := 32
def NO_PREP_INDEX : Nat := 0xFFFF

structure StarkParams where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  deriving Inhabited

inductive ColSource where
  | preprocessed
  | main
  | stage2
  deriving Inhabited

inductive RowOffset where
  | current
  | next
  deriving Inhabited

inductive GraphNode where
  | const (lo hi : UInt32)
  | var (source : ColSource) (offset : RowOffset) (col : Nat)
  | publicInput (index : Nat)
  | isFirstRow
  | isLastRow
  | isTransition
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  deriving Inhabited

structure CompiledLookup where
  multiplicity : Nat
  args : Array Nat
  deriving Inhabited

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
  deriving Inhabited

structure StarkSystem where
  vkDigest : ByteArray
  params : StarkParams
  circuits : Array SysCircuit
  preprocessedCommit : Option (Array ByteArray)
  preprocessedIndices : Array (Option Nat)
  deriving Inhabited

def natLog2 (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, x, acc => if x ≤ 1 then acc else go fuel (x / 2) (acc + 1)
  go 64 n 0

def isPow2 (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

def SysCircuit.logupGroupCount (c : SysCircuit) : Nat :=
  let k := if c.lookupGroupSize == 0 then 1 else c.lookupGroupSize
  (c.lookups.size + k - 1) / k

def SysCircuit.stage2Width (c : SysCircuit) : Nat :=
  let gc := c.logupGroupCount
  (if gc == 0 then 1 else gc) * 3

def SysCircuit.constraintCount (c : SysCircuit) : Nat :=
  let gc := c.logupGroupCount
  c.zeros.size + (if gc == 0 then 1 else gc) * 3

def respectsBlowupBudget (logBlowup : Nat) (c : SysCircuit) : Bool :=
  let m := if c.maxConstraintDegree < 2 then 2 else c.maxConstraintDegree
  let n := m - 1
  n ≤ 1 || natLog2 (n - 1) < logBlowup

def GraphNode.isLookupPlain : GraphNode → Bool
  | .const _ _ => true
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

def GraphNode.childrenLt (idx : Nat) : GraphNode → Bool
  | .add a b | .sub a b | .mul a b => a < idx && b < idx
  | .neg a => a < idx
  | _ => true

/-! ### 3. Little-Endian Serialization & Wire Decoder -/

def pushU16LE (buf : ByteArray) (n : Nat) : ByteArray :=
  (buf.push (n &&& 0xFF).toUInt8).push ((n >>> 8) &&& 0xFF).toUInt8

def pushU32LE (buf : ByteArray) (n : Nat) : ByteArray :=
  let buf := buf.push (n &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 8) &&& 0xFF).toUInt8
  let buf := buf.push ((n >>> 16) &&& 0xFF).toUInt8
  buf.push ((n >>> 24) &&& 0xFF).toUInt8

def pushU64LE (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf n) (n >>> 32)

def pushBytes (dst src : ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [0:src.size] do
    out := out.push (src.get! i)
  return out

def readU8 (b : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  if pos < b.size then some (b.get! pos, pos + 1) else none

def readU16LE (b : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if pos + 2 ≤ b.size then
    let b0 := (b.get! pos).toNat
    let b1 := (b.get! (pos + 1)).toNat
    some (b0 + (b1 <<< 8), pos + 2)
  else none

def readU32LE (b : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if pos + 4 ≤ b.size then
    let b0 := (b.get! pos).toNat
    let b1 := (b.get! (pos + 1)).toNat
    let b2 := (b.get! (pos + 2)).toNat
    let b3 := (b.get! (pos + 3)).toNat
    some (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24), pos + 4)
  else none

def readBytesN (b : ByteArray) (pos n : Nat) : Option (ByteArray × Nat) :=
  if pos + n ≤ b.size then
    let out := Id.run do
      let mut arr := ByteArray.emptyWithCapacity n
      for i in [0:n] do
        arr := arr.push (b.get! (pos + i))
      return arr
    some (out, pos + n)
  else none

def readGraphNode (b : ByteArray) (pos nodeIdx : Nat) : Option (GraphNode × Nat) :=
  match readU8 b pos with
  | none => none
  | some (tag, p1) =>
    match tag.toNat with
    | 0 =>
      match readU16LE b p1 with
      | some (v, p2) => some (.const v.toUInt32 0, p2)
      | none => none
    | 1 =>
      match readU32LE b p1 with
      | none => none
      | some (lo, p2) =>
        match readU32LE b p2 with
        | none => none
        | some (hi, p3) =>
          -- Canonical ConstBig: > 0xFFFF and < GOLDILOCKS_P (0xFFFFFFFF00000001)
          if hi == 0 && lo ≤ 0xFFFF then none
          else if hi == 0xFFFFFFFF && lo ≥ 1 then none
          else some (.const lo.toUInt32 hi.toUInt32, p3)
    | 2 =>
      match readU8 b p1 with
      | some (idx, p2) => some (.publicInput idx.toNat, p2)
      | none => none
    | 3 => some (.isFirstRow, p1)
    | 4 => some (.isLastRow, p1)
    | 5 => some (.isTransition, p1)
    | 6 =>
      match readU16LE b p1 with
      | none => none
      | some (x, p2) =>
        match readU16LE b p2 with
        | none => none
        | some (y, p3) =>
          if x < nodeIdx && y < nodeIdx then some (.add x y, p3) else none
    | 7 =>
      match readU16LE b p1 with
      | none => none
      | some (x, p2) =>
        match readU16LE b p2 with
        | none => none
        | some (y, p3) =>
          if x < nodeIdx && y < nodeIdx then some (.sub x y, p3) else none
    | 8 =>
      match readU16LE b p1 with
      | none => none
      | some (x, p2) =>
        match readU16LE b p2 with
        | none => none
        | some (y, p3) =>
          if x < nodeIdx && y < nodeIdx then some (.mul x y, p3) else none
    | 9 =>
      match readU16LE b p1 with
      | none => none
      | some (x, p2) =>
        if x < nodeIdx then some (.neg x, p2) else none
    | t =>
      if 10 ≤ t && t ≤ 15 then
        let code := t - 10
        let src := match code / 2 with
          | 0 => ColSource.preprocessed
          | 1 => ColSource.main
          | _ => ColSource.stage2
        let off := if code % 2 == 0 then RowOffset.current else RowOffset.next
        match readU16LE b p1 with
        | some (col, p2) => some (.var src off col, p2)
        | none => none
      else none

def readU16Array (b : ByteArray) : Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readU16LE b pos with
    | none => none
    | some (v, pos') => readU16Array b rem pos' (acc.push v)

def readNodes (b : ByteArray) (total : Nat) : Nat → Nat → Array GraphNode → Option (Array GraphNode × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    let idx := total - (rem + 1)
    match readGraphNode b pos idx with
    | none => none
    | some (nd, pos') => readNodes b total rem pos' (acc.push nd)

def readLookups (b : ByteArray) : Nat → Nat → Array CompiledLookup → Option (Array CompiledLookup × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readU16LE b pos with
    | none => none
    | some (mult, p1) =>
      match readU16LE b p1 with
      | none => none
      | some (argc, p2) =>
        if argc > b.size - p2 then none
        else
          match readU16Array b argc p2 (Array.emptyWithCapacity argc) with
          | none => none
          | some (args, p3) =>
            readLookups b rem p3 (acc.push { multiplicity := mult, args })

def readSysCircuit (b : ByteArray) (pos : Nat) : Option (SysCircuit × Nat) :=
  match readU16LE b pos with
  | none => none
  | some (mainWidth, p1) =>
  match readU16LE b p1 with
  | none => none
  | some (preprocessedWidth, p2) =>
  match readU32LE b p2 with
  | none => none
  | some (preprocessedHeight, p3) =>
  match readU16LE b p3 with
  | none => none
  | some (maxConstraintDegree, p4) =>
  match readU8 b p4 with
  | none => none
  | some (lgsB, p5) =>
  match readU16LE b p5 with
  | none => none
  | some (nodeCount, p6) =>
  match readU16LE b p6 with
  | none => none
  | some (lookupPrefixLen, p7) =>
    if lookupPrefixLen > nodeCount || nodeCount > b.size - p7 then none
    else
      match readNodes b nodeCount nodeCount p7 (Array.emptyWithCapacity nodeCount) with
      | none => none
      | some (nodes, p8) =>
      match readU16LE b p8 with
      | none => none
      | some (zeroCount, p9) =>
        if zeroCount > b.size - p9 then none
        else
          match readU16Array b zeroCount p9 (Array.emptyWithCapacity zeroCount) with
          | none => none
          | some (zeros, p10) =>
          match readU16LE b p10 with
          | none => none
          | some (lookupCount, p11) =>
            if lookupCount > b.size - p11 then none
            else
              match readLookups b lookupCount p11 (Array.emptyWithCapacity lookupCount) with
              | none => none
              | some (lookups, p12) =>
                some ({
                  mainWidth, preprocessedWidth, preprocessedHeight, maxConstraintDegree,
                  lookupGroupSize := lgsB.toNat, lookupPrefixLen, nodes, zeros, lookups
                }, p12)

def readCircuits (b : ByteArray) : Nat → Nat → Array SysCircuit → Option (Array SysCircuit × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readSysCircuit b pos with
    | none => none
    | some (c, pos') => readCircuits b rem pos' (acc.push c)

def readDigestArray (b : ByteArray) : Nat → Nat → Array ByteArray → Option (Array ByteArray × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readBytesN b pos 32 with
    | none => none
    | some (d, pos') => readDigestArray b rem pos' (acc.push d)

def readPrepIndices (b : ByteArray) : Nat → Nat → Array (Option Nat) → Option (Array (Option Nat) × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readU16LE b pos with
    | none => none
    | some (idx, pos') =>
      let v := if idx == NO_PREP_INDEX then none else some idx
      readPrepIndices b rem pos' (acc.push v)

def decodeRaw (b : ByteArray) : Option StarkSystem :=
  match readU16LE b 0 with
  | none => none
  | some (protoVer, p1) =>
  if protoVer != 6 then none else
  match readU16LE b p1 with
  | none => none
  | some (extDeg, p2) =>
  if extDeg != 3 then none else
  match readU16LE b p2 with
  | none => none
  | some (friBatching, p3) =>
  if friBatching != 1 then none else
  match readBytesN b p3 32 with
  | none => none
  | some (vkDigest, p4) =>
  match readU16LE b p4 with
  | none => none
  | some (logBlowup, p5) =>
  match readU16LE b p5 with
  | none => none
  | some (capHeight, p6) =>
  match readU16LE b p6 with
  | none => none
  | some (logFinalPolyLen, p7) =>
  match readU16LE b p7 with
  | none => none
  | some (maxLogArity, p8) =>
  match readU16LE b p8 with
  | none => none
  | some (numQueries, p9) =>
  match readU16LE b p9 with
  | none => none
  | some (commitPowBits, p10) =>
  match readU16LE b p10 with
  | none => none
  | some (queryPowBits, p11) =>
  let params : StarkParams := {
    logBlowup, capHeight, logFinalPolyLen, maxLogArity,
    numQueries, commitPowBits, queryPowBits
  }
  match readU16LE b p11 with
  | none => none
  | some (circuitCount, p12) =>
  if circuitCount > b.size - p12 then none else
  match readCircuits b circuitCount p12 (Array.emptyWithCapacity circuitCount) with
  | none => none
  | some (circuits, p13) =>
  match readU8 b p13 with
  | none => none
  | some (optTag, p14) =>
    let commitRes : Option (Option (Array ByteArray) × Nat) :=
      if optTag == 0 then some (none, p14)
      else if optTag == 1 then
        match readU16LE b p14 with
        | none => none
        | some (capLen, p15) =>
          if !isPow2 capLen || capLen * 32 > b.size - p15 then none
          else
            match readDigestArray b capLen p15 (Array.emptyWithCapacity capLen) with
            | none => none
            | some (cap, p16) => some (some cap, p16)
      else none
    match commitRes with
    | none => none
    | some (preprocessedCommit, p17) =>
      match readPrepIndices b circuitCount p17 (Array.emptyWithCapacity circuitCount) with
      | none => none
      | some (preprocessedIndices, p18) =>
        if p18 != b.size then none
        else some { vkDigest, params, circuits, preprocessedCommit, preprocessedIndices }

/-! ### 4. Structural, Security-Floor & Cryptographic Validation -/

def checkSecurityFloor (p : StarkParams) : Bool :=
  if p.capHeight != 0 || p.logFinalPolyLen != 0 || p.maxLogArity != 1 then false
  else if p.logBlowup < 1 || p.logBlowup > 4 then false
  else if p.commitPowBits > MAX_PROOF_OF_WORK_BITS || p.queryPowBits > MAX_PROOF_OF_WORK_BITS then false
  else
    let minQ :=
      match p.logBlowup with
      | 1 => 128
      | 2 => 64
      | 3 => 43
      | _ => 32
    p.numQueries ≥ minQ && p.numQueries * p.logBlowup + p.queryPowBits ≥ 128

def sweepDegrees (nodes : Array GraphNode) : Option (Array Nat) := Id.run do
  let mut degs := Array.emptyWithCapacity nodes.size
  for idx in [0:nodes.size] do
    let nd := nodes[idx]!
    match nd with
    | .const _ _ | .publicInput _ | .isTransition => degs := degs.push 0
    | .var _ _ _ | .isFirstRow | .isLastRow => degs := degs.push 1
    | .add a b | .sub a b =>
      if a < degs.size && b < degs.size then
        let da := degs[a]!
        let db := degs[b]!
        degs := degs.push (if da ≥ db then da else db)
      else return none
    | .mul a b =>
      if a < degs.size && b < degs.size then
        let sum := degs[a]! + degs[b]!
        if sum > MAX_NODE_DEGREE then return none
        degs := degs.push sum
      else return none
    | .neg a =>
      if a < degs.size then degs := degs.push degs[a]!
      else return none
  return some degs

def checkZerosNoStage2 (c : SysCircuit) : Bool := Id.run do
  let n := c.nodes.size
  let mut reached := Array.replicate n false
  for i in [0:c.zeros.size] do
    let z := c.zeros[i]!
    if z < n then reached := reached.set! z true
    else return false
  for k in [0:n] do
    let id := n - 1 - k
    if reached[id]! then
      match c.nodes[id]! with
      | .var .stage2 _ _ => return false
      | .add a b | .sub a b | .mul a b =>
        if a < n then reached := reached.set! a true
        if b < n then reached := reached.set! b true
      | .neg a =>
        if a < n then reached := reached.set! a true
      | _ => pure ()
  return true

def deriveLookupDegree (degs : Array Nat) (lookups : Array CompiledLookup) (groupSize : Nat) : Nat := Id.run do
  let k := if groupSize == 0 then 1 else groupSize
  let numGroups := (lookups.size + k - 1) / k
  let mut lookupDeg := 1
  for g in [0:numGroups] do
    let start := g * k
    let stop := if start + k < lookups.size then start + k else lookups.size
    let mut mDegs := Array.emptyWithCapacity (stop - start)
    let mut sum := 0
    for j in [start:stop] do
      let lk := lookups[j]!
      let mut md := 0
      for ai in [0:lk.args.size] do
        let d := degs[lk.args[ai]!]!
        if d > md then md := d
      sum := sum + md
      mDegs := mDegs.push md
    if sum + 1 > lookupDeg then lookupDeg := sum + 1
    for off in [0:(stop - start)] do
      let lk := lookups[start + off]!
      let md := mDegs[off]!
      let mt := degs[lk.multiplicity]! + (sum - md)
      if mt > lookupDeg then lookupDeg := mt
  return lookupDeg

def validateCircuit (logBlowup : Nat) (c : SysCircuit) : Nat := Id.run do
  -- Returns 0 if valid, else error code 2..7
  if c.preprocessedHeight == 0 then
    if c.preprocessedWidth != 0 then return 2
  else
    if c.preprocessedWidth == 0 || !isPow2 c.preprocessedHeight then return 2
  if c.lookupGroupSize < 1 || c.lookupGroupSize > MAX_LOOKUP_GROUP then return 2
  if c.lookupPrefixLen > c.nodes.size then return 2
  for i in [0:c.nodes.size] do
    if !(c.nodes[i]!).childrenLt i then return 3
  let some degs := sweepDegrees c.nodes | return 3
  let s2w := c.stage2Width
  for i in [0:c.nodes.size] do
    match c.nodes[i]! with
    | .publicInput idx => if idx ≥ LOOKUP_NUM_PUBLICS then return 4
    | .var .preprocessed _ col => if col ≥ c.preprocessedWidth then return 4
    | .var .main _ col => if col ≥ c.mainWidth then return 4
    | .var .stage2 _ col => if col ≥ s2w then return 4
    | _ => pure ()
  let mut userMaxDeg := 0
  for i in [0:c.zeros.size] do
    let z := c.zeros[i]!
    if z ≥ c.nodes.size then return 4
    let d := degs[z]!
    if d > userMaxDeg then userMaxDeg := d
  for i in [0:c.lookupPrefixLen] do
    if !(c.nodes[i]!).isLookupPlain then return 5
  for i in [0:c.lookups.size] do
    let lk := c.lookups[i]!
    if lk.multiplicity ≥ c.lookupPrefixLen then return 5
    for ai in [0:lk.args.size] do
      if lk.args[ai]! ≥ c.lookupPrefixLen then return 5
  if !checkZerosNoStage2 c then return 6
  let lookupDeg := deriveLookupDegree degs c.lookups c.lookupGroupSize
  let expectedMaxDeg := if userMaxDeg ≥ lookupDeg then userMaxDeg else lookupDeg
  if expectedMaxDeg != c.maxConstraintDegree then return 7
  if !respectsBlowupBudget logBlowup c then return 7
  return 0

def vkDigestPreimage (circuits : Array SysCircuit) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity 1024
  buf := pushU64LE buf 3
  buf := buf.push 2
  buf := pushU64LE buf circuits.size
  for ci in [0:circuits.size] do
    let c := circuits[ci]!
    let degs := (sweepDegrees c.nodes).getD #[]
    let mut userMaxDeg := 0
    for zi in [0:c.zeros.size] do
      let z := c.zeros[zi]!
      let d := if z < degs.size then degs[z]! else 0
      if d > userMaxDeg then userMaxDeg := d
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
    for ni in [0:c.nodes.size] do
      match c.nodes[ni]! with
      | .const lo hi =>
        buf := pushU32LE (pushU32LE (buf.push 0) lo.toNat) hi.toNat
      | .var src off col =>
        let srcTag : UInt8 := match src with
          | .preprocessed => 0
          | .main => 1
          | .stage2 => 2
        let offTag : UInt8 := match off with
          | .current => 0
          | .next => 1
        buf := pushU32LE (((buf.push 1).push srcTag).push offTag) col
      | .publicInput idx => buf := pushU32LE (buf.push 2) idx
      | .isFirstRow => buf := buf.push 3
      | .isLastRow => buf := buf.push 4
      | .isTransition => buf := buf.push 5
      | .add a b => buf := pushU32LE (pushU32LE (buf.push 6) a) b
      | .sub a b => buf := pushU32LE (pushU32LE (buf.push 7) a) b
      | .mul a b => buf := pushU32LE (pushU32LE (buf.push 8) a) b
      | .neg a => buf := pushU32LE (buf.push 9) a
    buf := pushU64LE buf c.zeros.size
    for zi in [0:c.zeros.size] do
      buf := pushU32LE buf c.zeros[zi]!
    buf := pushU64LE buf c.lookups.size
    for li in [0:c.lookups.size] do
      let lk := c.lookups[li]!
      buf := pushU32LE buf lk.multiplicity
      buf := pushU64LE buf lk.args.size
      for ai in [0:lk.args.size] do
        buf := pushU32LE buf lk.args[ai]!
  return buf

def checkPreprocessedTrailer (sys : StarkSystem) : Bool := Id.run do
  if sys.preprocessedIndices.size != sys.circuits.size then return false
  let mut ranked := 0
  let mut maxPrepLog := 0
  for ci in [0:sys.circuits.size] do
    let c := sys.circuits[ci]!
    let hasPrep := c.preprocessedHeight > 0
    match sys.preprocessedIndices[ci]! with
    | none => if hasPrep then return false
    | some v =>
      if !hasPrep || v != ranked then return false
      ranked := ranked + 1
      let lg := natLog2 c.preprocessedHeight
      if lg > maxPrepLog then maxPrepLog := lg
  match sys.preprocessedCommit, ranked != 0 with
  | some cap, true =>
    if !isPow2 cap.size then return false
    let maxPrepLdeLog := maxPrepLog + sys.params.logBlowup
    let shift := if sys.params.capHeight < maxPrepLdeLog then sys.params.capHeight else maxPrepLdeLog
    if shift ≥ 32 then return false
    cap.size == (1 <<< shift)
  | none, false => true
  | _, _ => false

def bytesEq32 (a b : ByteArray) : Bool := Id.run do
  if a.size != 32 || b.size != 32 then return false
  for i in [0:32] do
    if a.get! i != b.get! i then return false
  return true

def firstWordLE (b : ByteArray) : Nat :=
  (b.get! 0).toNat + ((b.get! 1).toNat <<< 8) + ((b.get! 2).toNat <<< 16) + ((b.get! 3).toNat <<< 24)

/-- Full Protocol `v6` VK validation: returns `(true, firstWordLE contentDigest)` on accept,
or `(false, errCode)` on reject. -/
def validateV6 (rawBytes : ByteArray) : Bool × Nat := Id.run do
  let some sys := decodeRaw rawBytes | return (false, 1)
  if !checkSecurityFloor sys.params then return (false, 2)
  for ci in [0:sys.circuits.size] do
    let rc := validateCircuit sys.params.logBlowup sys.circuits[ci]!
    if rc != 0 then return (false, rc)
  if !checkPreprocessedTrailer sys then return (false, 8)
  let expectedDigest := deriveKeyBytes vkCtxBytes (vkDigestPreimage sys.circuits)
  if !bytesEq32 expectedDigest sys.vkDigest then return (false, 9)
  let contentDigest := hashBytes rawBytes
  return (true, firstWordLE contentDigest)

/-! ### 5. Deterministic Synthetic Protocol `v6` VK Encoder & Test Harness -/

def encodeNode (buf : ByteArray) : GraphNode → ByteArray
  | .const lo hi =>
    if hi == 0 && lo.toNat ≤ 0xFFFF then pushU16LE (buf.push 0) lo.toNat
    else pushU32LE (pushU32LE (buf.push 1) lo.toNat) hi.toNat
  | .publicInput idx => (buf.push 2).push idx.toUInt8
  | .isFirstRow => buf.push 3
  | .isLastRow => buf.push 4
  | .isTransition => buf.push 5
  | .add a b => pushU16LE (pushU16LE (buf.push 6) a) b
  | .sub a b => pushU16LE (pushU16LE (buf.push 7) a) b
  | .mul a b => pushU16LE (pushU16LE (buf.push 8) a) b
  | .neg a => pushU16LE (buf.push 9) a
  | .var src off col =>
    let s := match src with | .preprocessed => 0 | .main => 1 | .stage2 => 2
    let o := match off with | .current => 0 | .next => 1
    pushU16LE (buf.push (10 + s * 2 + o).toUInt8) col

def mkCircuit (seed ci : Nat) (tamperKind : Nat) : SysCircuit := Id.run do
  let mainW := 8 + (seed + ci) % 4
  let hasPrep := ci == 0
  let prepW := if hasPrep then 4 else 0
  let prepH := if hasPrep then 64 else 0
  let mut nodes : Array GraphNode := Array.emptyWithCapacity 64
  -- Lookup prefix: nodes 0..17 (all lookup-plain: ConstSmall, ConstBig, Main/Prep vars, Add/Sub/Mul/Neg)
  nodes := nodes.push (.const (UInt32.ofNat ((seed * 17 + ci * 3 + 1) % 65000)) 0)  -- 0 (deg 0)
  let bigLo := UInt32.ofNat (0x10001 + ((seed * 97 + ci * 13) % 60000))
  let bigHi := UInt32.ofNat (0x12345600 + ((seed + ci) % 200))
  let bigLo := if tamperKind == 3 && ci == 0 then 1 else bigLo
  let bigHi := if tamperKind == 3 && ci == 0 then 0xFFFFFFFF else bigHi
  nodes := nodes.push (.const bigLo bigHi)                                             -- 1 (deg 0)
  for c in [0:4] do
    nodes := nodes.push (.var .main .current c)                                        -- 2..5 (deg 1)
  for c in [0:4] do
    nodes := nodes.push (.var .main .next c)                                           -- 6..9 (deg 1)
  if hasPrep then
    nodes := nodes.push (.var .preprocessed .current 0)                                -- 10 (deg 1)
    nodes := nodes.push (.var .preprocessed .current 1)                                -- 11 (deg 1)
  else
    nodes := nodes.push (.var .main .current 4)                                        -- 10 (deg 1)
    nodes := nodes.push (.var .main .current 5)                                        -- 11 (deg 1)
  nodes := nodes.push (.add 2 3)                                                       -- 12 (deg 1)
  nodes := nodes.push (.sub 4 0)                                                       -- 13 (deg 1)
  nodes := nodes.push (.add 5 1)                                                       -- 14 (deg 1)
  nodes := nodes.push (.neg 12)                                                        -- 15 (deg 1)
  nodes := nodes.push (.add 13 10)                                                     -- 16 (deg 1)
  nodes := nodes.push (.sub 14 11)                                                     -- 17 (deg 1)
  let lookupPrefixLen := nodes.size -- 18
  -- Constraint region: public inputs, row selectors, Stage2 var (unreferenced unless tamperKind == 2), degree-3 constraints
  nodes := nodes.push (.publicInput ((seed + ci) % 12))                                -- 18 (deg 0)
  nodes := nodes.push .isFirstRow                                                      -- 19 (deg 1)
  nodes := nodes.push .isLastRow                                                       -- 20 (deg 1)
  nodes := nodes.push .isTransition                                                    -- 21 (deg 0)
  nodes := nodes.push (.var .stage2 .current 0)                                        -- 22 (deg 1)
  -- Build a chain of constraint expressions of degree up to 3 (quotientDegree = 2 <= 2^2 = 4)
  let extra := 8 + (seed + ci) % 5
  let mut zeros : Array Nat := Array.emptyWithCapacity extra
  for k in [0:extra] do
    let baseIdx := nodes.size
    let lhs := 2 + (k % 4)
    let rhs := 6 + (k % 4)
    let sel := if k % 3 == 0 then 19 else if k % 3 == 1 then 20 else 21
    let a := if tamperKind == 2 && ci == 0 && k == 0 then 22 else lhs
    nodes := nodes.push (.sub a rhs)                                                   -- baseIdx (deg 1)
    nodes := nodes.push (.mul baseIdx (12 + (k % 4)))                                  -- baseIdx+1 (deg 2)
    nodes := nodes.push (.mul (baseIdx + 1) sel)                                       -- baseIdx+2 (deg 2 or 3)
    nodes := nodes.push (.sub (baseIdx + 2) 18)                                        -- baseIdx+3 (deg 2 or 3)
    zeros := zeros.push (baseIdx + 3)
  let lookups : Array CompiledLookup := #[
    { multiplicity := 0, args := #[12, 13] },
    { multiplicity := 1, args := #[14, 15] },
    { multiplicity := 0, args := #[16, 17] }
  ]
  -- Max degree: user constraints reach degree 3 (deg 2 * isFirstRow/isLastRow deg 1);
  -- lookup group size 2 => group 0 has 2 lookups of deg 1 (sum + 1 = 3), group 1 has 1 lookup (2).
  let maxDeg := 3
  return {
    mainWidth := mainW, preprocessedWidth := prepW, preprocessedHeight := prepH,
    maxConstraintDegree := maxDeg, lookupGroupSize := 2, lookupPrefixLen,
    nodes, zeros, lookups
  }

def mkSyntheticVk (idx : Nat) : ByteArray := Id.run do
  -- Every 5th VK is a negative control cycling tamperKind = 1..4
  let tamperKind := if idx % 5 == 4 then ((idx / 5) % 4) + 1 else 0
  let numCircuits := 3
  let mut circuits := Array.emptyWithCapacity numCircuits
  for ci in [0:numCircuits] do
    circuits := circuits.push (mkCircuit idx ci tamperKind)
  let mut vkDigest := deriveKeyBytes vkCtxBytes (vkDigestPreimage circuits)
  if tamperKind == 1 then
    vkDigest := vkDigest.set! 0 (vkDigest.get! 0 ^^^ 0x80)
  let mut buf := ByteArray.emptyWithCapacity 1024
  -- Global header
  buf := pushU16LE buf 6   -- protoVer
  buf := pushU16LE buf 3   -- extDeg
  buf := pushU16LE buf 1   -- friBatching
  buf := pushBytes buf vkDigest
  -- StarkParams (logBlowup=2, capHeight=0, logFinalPolyLen=0, maxLogArity=1, numQueries=64, pow=16, 16)
  buf := pushU16LE buf 2
  buf := pushU16LE buf 0
  buf := pushU16LE buf 0
  buf := pushU16LE buf 1
  buf := pushU16LE buf 64
  buf := pushU16LE buf 16
  buf := pushU16LE buf 16
  buf := pushU16LE buf circuits.size
  for ci in [0:circuits.size] do
    let c := circuits[ci]!
    buf := pushU16LE buf c.mainWidth
    buf := pushU16LE buf c.preprocessedWidth
    buf := pushU32LE buf c.preprocessedHeight
    buf := pushU16LE buf c.maxConstraintDegree
    buf := buf.push c.lookupGroupSize.toUInt8
    buf := pushU16LE buf c.nodes.size
    buf := pushU16LE buf c.lookupPrefixLen
    for ni in [0:c.nodes.size] do
      buf := encodeNode buf c.nodes[ni]!
    buf := pushU16LE buf c.zeros.size
    for zi in [0:c.zeros.size] do
      buf := pushU16LE buf c.zeros[zi]!
    buf := pushU16LE buf c.lookups.size
    for li in [0:c.lookups.size] do
      let lk := c.lookups[li]!
      buf := pushU16LE buf lk.multiplicity
      buf := pushU16LE buf lk.args.size
      for ai in [0:lk.args.size] do
        buf := pushU16LE buf lk.args[ai]!
  -- Preprocessed commit: Some #[hash(vkDigest)] (capLen = 1 = 2^0)
  buf := buf.push 1
  buf := pushU16LE buf 1
  buf := pushBytes buf (hashBytes vkDigest)
  -- Preprocessed indices: circuit 0 -> 0, circuits 1..2 -> NO_PREP_INDEX (0xFFFF)
  buf := pushU16LE buf 0
  buf := pushU16LE buf NO_PREP_INDEX
  buf := pushU16LE buf NO_PREP_INDEX
  if tamperKind == 4 then
    buf := buf.push 0
  return buf

def runLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, validCount, acc => validCount * 1000000007 + acc
  | fuel + 1, idx, validCount, acc =>
    let raw := mkSyntheticVk idx
    let (ok, val) := validateV6 raw
    let vc' := if ok then validCount + 1 else validCount
    let acc' := (acc * 131 + val) % 1000000007
    runLoop fuel (idx + 1) vc' acc'

def entryAux (n : Nat) : Nat :=
  let count := if n == 0 then 1 else n
  runLoop count 0 0 0

end StarkKeyValidateBench

/-- Pure benchmark entry: Protocol `v6` Multi-STARK VK structural + BLAKE3 validation kernel. -/
def entry (n : Nat) : Nat := StarkKeyValidateBench.entryAux n

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: stark_key_validate N"; pure 1
