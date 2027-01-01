import Lean

/-! # Non-Vacuity Witnesses & Live `ixvm-c` Pin Hygiene Gate (`Scripts/CheckNonVacuityWitnesses.lean`)

Reproducible static/structural CI gate preventing drift or vacuity regressions across the
live certified compiled-IxVM (`ixvm-c`) artifact pins, certified-bindings allowlist,
`tools/formal-aiur.keys`, kernel-checked `Nonempty` inhabitation witnesses, and H3 E2E
capstones:

1. **Live `tools/ixvm-c.pin.json` consistency & arithmetic:**
   - Verifies all 23 pinned fields (`root_address`, `closure_blake3`, `equations_blake3`,
     `program_blake3`, `package_blake3`, `inline_fuse`, `const_fold`, `byte_list_elim`,
     `params_stream_entry`, `u32_d`, `inlined_fn_count`, `max_expand_depth`, `row_cap`,
     `fuel_erase_min`, `bind_slope`, `bind_slack`, `ptr_slope`, `ptr_slack`,
     `rom_depth_per_row`, `rom_depth`, `certified_bindings_allowlist_count`,
     `certified_bindings_allowlist_blake3`, `vk_blake3 == null`), certified flags,
     `rom_depth = row_cap * rom_depth_per_row`, grouped call-depth cap, and
     `checkStaticHfuelParametric`.
   - Cross-checks these constants against `IxCCAiur/IxCCAiur/Translate/PureVerifyBridge.lean`,
     `IxCCAiur/IxCCAiur/ConcreteArtifactWitness.lean`, and
     `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/NonVacuityWitnesses.lean`.
2. **Live `tools/ixvm-c.certified-bindings.json` allowlist integrity:**
   - Pure-Lean 64-byte `B2M16` digest of the raw file bytes matches
     `certified_bindings_allowlist_blake3` (128 lowercase hex).
   - Exactly 29 unique bindings (matching `certified_bindings_allowlist_count`) with 128-hex
     `B2M16` addresses and zero `blake3.hash` intrinsic entry.
3. **Live `tools/formal-aiur.keys` key separation & pin-JSON digest:**
   - `ixvm-c` artifact digest matches `package_blake3` and `entry_index == 0`.
   - `ixvm-c` VK matches `s6ReferenceVkDigest` in `ConcreteArtifactWitness.lean` /
     `NonVacuityWitnesses.lean` (and `PureVerifyBridge.lean` if declared there) and is
     strictly distinct (`≠`) from the handwritten `ixvm` VK.
   - `ixvm-c-pin` matches both pure-Lean `blake3(tools/ixvm-c.pin.json)` and
     `s6ReferencePinJsonDigest`.
4. **Anti-regression structural checks on `NonVacuityWitnesses.lean`,
   `CompiledIxVMAggrE2E.lean`, `CompiledIxVMDlcWitness.lean`, `CompiledIxVMOuterExtract.lean`,
   the 14 H3 capstone files, and `CompiledIxVMClosureManifest.lean`:**
   - `NonVacuityWitnesses.lean` exists, has zero `sorry`/`admit`/`axiom`/`native_decide`/
     `bv_decide`/`unsafe`/`implemented_by`/`sorryAx`, has zero `let _ := @` / `let _ : _ :=` /
     `have _ := @` placeholder-theater bindings, provides kernel-checked `Nonempty`
     inhabitation witness theorems covering every headline capstone family in
     `CompiledIxVMClosureManifest.lean`, fences every witness theorem with
     `#guard_msgs ... in #print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`,
     and registers all witness roots in `CompiledIxVMClosureManifest.lean`.
   - Anti-F48: zero `∨ False` disjunct in `PcdDynamicLinkVSetFails`,
     `PcdLinkedCheckEnvVSetFails`, `PcdFibDlcVSetFails`, and `FrontendPcdFibDlcVSetFails`.
   - Anti-F54/F56: zero `hPtrZero` / `activePtrEqSlope ... = 0` requirement on the live
     `ixvm-c` concrete witness; `hBindFids` uses a subset relation rather than 23-element
     equality `bindings23.map Prod.fst = l.boundFunIds`.

Usage:
  `lean --run Scripts/CheckNonVacuityWitnesses.lean [--check | --self-test | --help]`
-/

namespace CheckNonVacuityWitnesses

open System

def usage : String :=
  "usage: lean --run Scripts/CheckNonVacuityWitnesses.lean [options]\n\n" ++
  "Options:\n" ++
  "  --check      Run self-tests and live repository non-vacuity / pin-hygiene checks (default)\n" ++
  "  --self-test  Run isolated in-memory positive and negative tamper self-tests only\n" ++
  "  --help, -h   Print this help message"

def minCompiledFuelErase : Nat := 2 ^ 55
def maxCompiledRowCap : Nat := 2 ^ 39
def maxCompiledCallDepth : Nat := 2 ^ 56
def constFoldFuelSlack : Nat := 1024
def minInlineFuseU32D : Nat := 16
def expectedAllowlistCount : Nat := 29
def expectedVectorizedCount : Nat := 41

def allowedStandardAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

/-! ## Section 1: Self-Contained Total Pure-Lean BLAKE3 -/

private abbrev CV := Array UInt32
private abbrev Block := Array UInt32

private def b3Iv : CV := #[
  0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
  0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

private def b3Schedules : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
  #[3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
  #[10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
  #[12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
  #[9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
  #[11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13]]

private def b3Rotr (w c : UInt32) : UInt32 :=
  (w >>> c) ||| (w <<< (32 - c))

private def b3G (st : Block) (a b c d : Nat) (x y : UInt32) : Block :=
  let va := st[a]! + st[b]! + x
  let vd := b3Rotr (st[d]! ^^^ va) 16
  let vc := st[c]! + vd
  let vb := b3Rotr (st[b]! ^^^ vc) 12
  let va := va + vb + y
  let vd := b3Rotr (vd ^^^ va) 8
  let vc := vc + vd
  let vb := b3Rotr (vb ^^^ vc) 7
  (((st.set! a va).set! b vb).set! c vc).set! d vd

private def b3Round (st msg : Block) (sched : Array Nat) : Block :=
  let st := b3G st 0 4 8 12 msg[sched[0]!]! msg[sched[1]!]!
  let st := b3G st 1 5 9 13 msg[sched[2]!]! msg[sched[3]!]!
  let st := b3G st 2 6 10 14 msg[sched[4]!]! msg[sched[5]!]!
  let st := b3G st 3 7 11 15 msg[sched[6]!]! msg[sched[7]!]!
  let st := b3G st 0 5 10 15 msg[sched[8]!]! msg[sched[9]!]!
  let st := b3G st 1 6 11 12 msg[sched[10]!]! msg[sched[11]!]!
  let st := b3G st 2 7 8 13 msg[sched[12]!]! msg[sched[13]!]!
  b3G st 3 4 9 14 msg[sched[14]!]! msg[sched[15]!]!

private def b3Compress (cv : CV) (msg : Block) (counter : UInt64) (blockLen flags : UInt32) : CV :=
  Id.run do
    let mut st : Block := #[
      cv[0]!, cv[1]!, cv[2]!, cv[3]!, cv[4]!, cv[5]!, cv[6]!, cv[7]!,
      b3Iv[0]!, b3Iv[1]!, b3Iv[2]!, b3Iv[3]!,
      counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags]
    for sched in b3Schedules do
      st := b3Round st msg sched
    let mut out : CV := Array.mkEmpty 8
    for i in [:8] do
      out := out.push (st[i]! ^^^ st[i + 8]!)
    return out

private def b3BlockWords (bs : ByteArray) (offset len : Nat) : Block := Id.run do
  let mut words : Block := Array.mkEmpty 16
  for w in [:16] do
    let base := w * 4
    let b0 : UInt32 := if base < len then (bs.get! (offset + base)).toUInt32 else 0
    let b1 : UInt32 := if base + 1 < len then (bs.get! (offset + base + 1)).toUInt32 else 0
    let b2 : UInt32 := if base + 2 < len then (bs.get! (offset + base + 2)).toUInt32 else 0
    let b3 : UInt32 := if base + 3 < len then (bs.get! (offset + base + 3)).toUInt32 else 0
    words := words.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return words

private structure B3Output where
  cv : CV
  block : Block
  blockLen : UInt32
  counter : UInt64
  flags : UInt32

private def B3Output.chainingValue (o : B3Output) : CV :=
  b3Compress o.cv o.block o.counter o.blockLen o.flags

private def hexDigitLower (n : UInt8) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('a'.toNat + (n.toNat - 10))

private def b3CvToHex (cv : CV) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty 64
  for w in cv do
    for shift in #[0, 8, 16, 24] do
      let byte : UInt8 := ((w >>> shift.toUInt32) &&& 0xFF).toUInt8
      cs := cs.push (hexDigitLower (byte >>> 4))
      cs := cs.push (hexDigitLower (byte &&& 0x0F))
  return String.ofList cs.toList

private def B3Output.rootHex (o : B3Output) : String :=
  b3CvToHex (b3Compress o.cv o.block 0 o.blockLen (o.flags ||| 8))

private def b3ChunkOutput (counter : UInt64) (bs : ByteArray) (offset len : Nat) : B3Output :=
  Id.run do
    let mut cv := b3Iv
    let mut pos := offset
    let mut rem := len
    let mut isStart := true
    while rem > 64 do
      let blk := b3BlockWords bs pos 64
      cv := b3Compress cv blk counter 64 (if isStart then 1 else 0)
      pos := pos + 64
      rem := rem - 64
      isStart := false
    let blk := b3BlockWords bs pos rem
    let flags : UInt32 := (if isStart then 1 else 0) ||| 2
    return { cv, block := blk, blockLen := rem.toUInt32, counter, flags }

private def b3ParentOutput (left right : CV) : B3Output :=
  { cv := b3Iv, block := left ++ right, blockLen := 64, counter := 0, flags := 4 }

private def b3LeftLen (size : Nat) : Nat := 2 ^ (size - 1).log2

private theorem b3LeftLen_pos (n : Nat) : 0 < b3LeftLen n := Nat.two_pow_pos _

private theorem b3LeftLen_lt {n : Nat} (h : 1024 < n) : b3LeftLen n < n := by
  have := Nat.log2_self_le (n := n - 1) (by omega)
  unfold b3LeftLen
  omega

private def b3Subtree (counter : Nat) (bs : ByteArray) (offset len : Nat) : B3Output :=
  if _h : len ≤ 1024 then b3ChunkOutput counter.toUInt64 bs offset len
  else
    let split := b3LeftLen len
    let left := b3Subtree counter bs offset split
    let right := b3Subtree (counter + split / 1024) bs (offset + split) (len - split)
    b3ParentOutput left.chainingValue right.chainingValue
termination_by len
decreasing_by
  · exact b3LeftLen_lt (by omega)
  · have := b3LeftLen_pos len; omega

/-- Compute the standard unkeyed 32-byte BLAKE3 digest of `bs` as 64 lowercase hex chars. -/
def blake3Hex (bs : ByteArray) : String :=
  (b3Subtree 0 bs 0 bs.size).rootHex

/-! ### Self-Contained Total Pure-Lean RFC 7693 `BLAKE2b-512` & 64-Byte `B2M16` -/

private structure B2Digest64 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64

private structure B2Block where
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64
  m8 : UInt64
  m9 : UInt64
  m10 : UInt64
  m11 : UInt64
  m12 : UInt64
  m13 : UInt64
  m14 : UInt64
  m15 : UInt64

private structure B2State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  v4 : UInt64
  v5 : UInt64
  v6 : UInt64
  v7 : UInt64
  v8 : UInt64
  v9 : UInt64
  v10 : UInt64
  v11 : UInt64
  v12 : UInt64
  v13 : UInt64
  v14 : UInt64
  v15 : UInt64

private def b2Iv : B2Digest64 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

private def b2ByteOrZero (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i]'h else 0

private def b2Word64 (bs : ByteArray) (i : Nat) : UInt64 :=
  (b2ByteOrZero bs i).toUInt64
    ||| ((b2ByteOrZero bs (i + 1)).toUInt64 <<< 8)
    ||| ((b2ByteOrZero bs (i + 2)).toUInt64 <<< 16)
    ||| ((b2ByteOrZero bs (i + 3)).toUInt64 <<< 24)
    ||| ((b2ByteOrZero bs (i + 4)).toUInt64 <<< 32)
    ||| ((b2ByteOrZero bs (i + 5)).toUInt64 <<< 40)
    ||| ((b2ByteOrZero bs (i + 6)).toUInt64 <<< 48)
    ||| ((b2ByteOrZero bs (i + 7)).toUInt64 <<< 56)

private def b2PushWord64 (bs : ByteArray) (w : UInt64) : ByteArray :=
  (((((((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
    (w >>> 48).toUInt8).push (w >>> 56).toUInt8

private def b2PushWord32 (bs : ByteArray) (w : UInt32) : ByteArray :=
  (((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

private def b2RotR64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

private def b2Mix (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b + x
  let d := b2RotR64 (d ^^^ a) 32
  let c := c + d
  let b := b2RotR64 (b ^^^ c) 24
  let a := a + b + y
  let d := b2RotR64 (d ^^^ a) 16
  let c := c + d
  let b := b2RotR64 (b ^^^ c) 63
  (a, b, c, d)

private def b2SigmaBlock (r : Nat) (m : B2Block) : B2Block :=
  match r with
  | 0 | 10 => m
  | 1 | 11 => ⟨m.m14, m.m10, m.m4, m.m8, m.m9, m.m15, m.m13, m.m6,
               m.m1, m.m12, m.m0, m.m2, m.m11, m.m7, m.m5, m.m3⟩
  | 2 => ⟨m.m11, m.m8, m.m12, m.m0, m.m5, m.m2, m.m15, m.m13,
          m.m10, m.m14, m.m3, m.m6, m.m7, m.m1, m.m9, m.m4⟩
  | 3 => ⟨m.m7, m.m9, m.m3, m.m1, m.m13, m.m12, m.m11, m.m14,
          m.m2, m.m6, m.m5, m.m10, m.m4, m.m0, m.m15, m.m8⟩
  | 4 => ⟨m.m9, m.m0, m.m5, m.m7, m.m2, m.m4, m.m10, m.m15,
          m.m14, m.m1, m.m11, m.m12, m.m6, m.m8, m.m3, m.m13⟩
  | 5 => ⟨m.m2, m.m12, m.m6, m.m10, m.m0, m.m11, m.m8, m.m3,
          m.m4, m.m13, m.m7, m.m5, m.m15, m.m14, m.m1, m.m9⟩
  | 6 => ⟨m.m12, m.m5, m.m1, m.m15, m.m14, m.m13, m.m4, m.m10,
          m.m0, m.m7, m.m6, m.m3, m.m9, m.m2, m.m8, m.m11⟩
  | 7 => ⟨m.m13, m.m11, m.m7, m.m14, m.m12, m.m1, m.m3, m.m9,
          m.m5, m.m0, m.m15, m.m4, m.m8, m.m6, m.m2, m.m10⟩
  | 8 => ⟨m.m6, m.m15, m.m14, m.m9, m.m11, m.m3, m.m0, m.m8,
          m.m12, m.m2, m.m13, m.m7, m.m1, m.m4, m.m10, m.m5⟩
  | _ => ⟨m.m10, m.m2, m.m8, m.m4, m.m7, m.m6, m.m1, m.m5,
          m.m15, m.m11, m.m9, m.m14, m.m3, m.m12, m.m13, m.m0⟩

private def b2Round (r : Nat) (s : B2State) (m : B2Block) : B2State :=
  let pm := b2SigmaBlock r m
  let (v0, v4, v8, v12) := b2Mix s.v0 s.v4 s.v8 s.v12 pm.m0 pm.m1
  let (v1, v5, v9, v13) := b2Mix s.v1 s.v5 s.v9 s.v13 pm.m2 pm.m3
  let (v2, v6, v10, v14) := b2Mix s.v2 s.v6 s.v10 s.v14 pm.m4 pm.m5
  let (v3, v7, v11, v15) := b2Mix s.v3 s.v7 s.v11 s.v15 pm.m6 pm.m7
  let (v0, v5, v10, v15) := b2Mix v0 v5 v10 v15 pm.m8 pm.m9
  let (v1, v6, v11, v12) := b2Mix v1 v6 v11 v12 pm.m10 pm.m11
  let (v2, v7, v8, v13) := b2Mix v2 v7 v8 v13 pm.m12 pm.m13
  let (v3, v4, v9, v14) := b2Mix v3 v4 v9 v14 pm.m14 pm.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

private def b2Compress (h : B2Digest64) (m : B2Block) (tLo tHi : UInt64) (isLast : Bool) :
    B2Digest64 := Id.run do
  let f0 : UInt64 := if isLast then 0xffffffffffffffff else 0
  let mut v : B2State :=
    ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7,
     b2Iv.w0, b2Iv.w1, b2Iv.w2, b2Iv.w3,
     b2Iv.w4 ^^^ tLo, b2Iv.w5 ^^^ tHi, b2Iv.w6 ^^^ f0, b2Iv.w7⟩
  for r in [:12] do
    v := b2Round r v m
  return ⟨h.w0 ^^^ v.v0 ^^^ v.v8, h.w1 ^^^ v.v1 ^^^ v.v9,
    h.w2 ^^^ v.v2 ^^^ v.v10, h.w3 ^^^ v.v3 ^^^ v.v11,
    h.w4 ^^^ v.v4 ^^^ v.v12, h.w5 ^^^ v.v5 ^^^ v.v13,
    h.w6 ^^^ v.v6 ^^^ v.v14, h.w7 ^^^ v.v7 ^^^ v.v15⟩

private def b2BytesBlock (bs : ByteArray) (off : Nat) : B2Block :=
  ⟨b2Word64 bs off, b2Word64 bs (off + 8), b2Word64 bs (off + 16), b2Word64 bs (off + 24),
   b2Word64 bs (off + 32), b2Word64 bs (off + 40), b2Word64 bs (off + 48), b2Word64 bs (off + 56),
   b2Word64 bs (off + 64), b2Word64 bs (off + 72), b2Word64 bs (off + 80), b2Word64 bs (off + 88),
   b2Word64 bs (off + 96), b2Word64 bs (off + 104), b2Word64 bs (off + 112), b2Word64 bs (off + 120)⟩

private def b2InitState512 (salt personal : ByteArray) : B2Digest64 :=
  let p0 : UInt64 := (0x01010040 : UInt64)
  let p4 : UInt64 := b2Word64 salt 0
  let p5 : UInt64 := b2Word64 salt 8
  let p6 : UInt64 := b2Word64 personal 0
  let p7 : UInt64 := b2Word64 personal 8
  ⟨b2Iv.w0 ^^^ p0, b2Iv.w1, b2Iv.w2, b2Iv.w3,
   b2Iv.w4 ^^^ p4, b2Iv.w5 ^^^ p5, b2Iv.w6 ^^^ p6, b2Iv.w7 ^^^ p7⟩

private def b2HashWithSaltPersonal (salt personal bs : ByteArray) : B2Digest64 := Id.run do
  let mut h := b2InitState512 salt personal
  if bs.size == 0 then
    return b2Compress h ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0 true
  let numFull := (bs.size - 1) / 128
  let mut tLo : UInt64 := 0
  let mut tHi : UInt64 := 0
  for i in [:numFull] do
    let nextLo := tLo + 128
    if nextLo < tLo then tHi := tHi + 1
    tLo := nextLo
    h := b2Compress h (b2BytesBlock bs (128 * i)) tLo tHi false
  let finalLen := bs.size - 128 * numFull
  let nextLo := tLo + finalLen.toUInt64
  if nextLo < tLo then tHi := tHi + 1
  tLo := nextLo
  return b2Compress h (b2BytesBlock bs (128 * numFull)) tLo tHi true

private def b2m16LeafPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x62, 0x32, 0x6d, 0x2f, 0x6c,
                 0x65, 0x61, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00]

private def b2m16NodePersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x62, 0x32, 0x6d, 0x2f, 0x6e,
                 0x6f, 0x64, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00]

private def b2m16LeafSalt (idx : UInt64) (len : UInt32) (isRoot : Bool) : ByteArray :=
  let b := b2PushWord64 (ByteArray.emptyWithCapacity 16) idx
  let b := b2PushWord32 b len
  b2PushWord32 b (if isRoot then 1 else 0)

private def b2m16NodeSalt (isRoot : Bool) : ByteArray :=
  let b := b2PushWord32 (ByteArray.emptyWithCapacity 16) (if isRoot then 1 else 0)
  let b := b2PushWord32 b 0
  b2PushWord64 b 0

private def b2m16ChunkCount (byteLen : Nat) : Nat :=
  if byteLen == 0 then 1 else (byteLen + 16383) / 16384

private def b2m16LeftSplit (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 2 ^ (n - 1).log2

private theorem b2m16LeftSplit_pos {n : Nat} (h : 1 < n) : 0 < b2m16LeftSplit n := by
  unfold b2m16LeftSplit
  simp only [show ¬ (n ≤ 1) by omega, ↓reduceIte]
  exact Nat.two_pow_pos _

private theorem b2m16LeftSplit_lt {n : Nat} (h : 1 < n) : b2m16LeftSplit n < n := by
  unfold b2m16LeftSplit
  simp only [show ¬ (n ≤ 1) by omega, ↓reduceIte]
  have := Nat.log2_self_le (n := n - 1) (by omega)
  omega

private def b2m16Subtree (bs : ByteArray) (startChunk count : Nat) (isRoot : Bool) : B2Digest64 :=
  if _h : count ≤ 1 then
    let start := startChunk * 16384
    let len := if start + 16384 ≤ bs.size then 16384
               else if start < bs.size then bs.size - start else 0
    let chunk := bs.extract start (start + len)
    b2HashWithSaltPersonal (b2m16LeafSalt startChunk.toUInt64 chunk.size.toUInt32 isRoot)
      b2m16LeafPersonal chunk
  else
    let split := b2m16LeftSplit count
    let l := b2m16Subtree bs startChunk split false
    let r := b2m16Subtree bs (startChunk + split) (count - split) false
    let blk : B2Block := ⟨l.w0, l.w1, l.w2, l.w3, l.w4, l.w5, l.w6, l.w7,
                          r.w0, r.w1, r.w2, r.w3, r.w4, r.w5, r.w6, r.w7⟩
    b2Compress (b2InitState512 (b2m16NodeSalt isRoot) b2m16NodePersonal) blk 128 0 true
termination_by count
decreasing_by
  · exact b2m16LeftSplit_lt (by omega)
  · have := b2m16LeftSplit_pos (n := count) (by omega); omega

private def b2Digest64ToHex (d : B2Digest64) : String := Id.run do
  let ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  let mut cs : Array Char := Array.mkEmpty 128
  for w in ws do
    for shift in #[0, 8, 16, 24, 32, 40, 48, 56] do
      let byte : UInt8 := ((w >>> shift.toUInt64) &&& 0xFF).toUInt8
      cs := cs.push (hexDigitLower (byte >>> 4))
      cs := cs.push (hexDigitLower (byte &&& 0x0F))
  return String.ofList cs.toList

/-- Compute the 64-byte `B2M16` content-address digest of `bs` as 128 lowercase hex chars. -/
def b2m16Hex (bs : ByteArray) : String :=
  b2Digest64ToHex (b2m16Subtree bs 0 (b2m16ChunkCount bs.size) true)

/-! ## Section 2: Lexical, Comment-Stripping, and Nat Expression Utilities -/

def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

def isLowerHex128 (s : String) : Bool :=
  s.length == 128 && s.toList.all isLowerHexChar

/-- Strip Lean `--` line comments, nested `/- ... -/` block comments, and `"..."` string literals
(preserving newlines) for structural hygiene & syntax checks. -/
def stripLeanCommentsAndStrings (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let mut out : Array Char := Array.mkEmpty chars.size
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut esc := false
  for _ in [:chars.size] do
    if h : i < chars.size then
      let c := chars[i]
      let next? := chars[i + 1]?
      if inLine then
        if c == '\n' then
          inLine := false
          out := out.push '\n'
        else
          out := out.push ' '
        i := i + 1
      else if inStr then
        if esc then
          esc := false
          out := out.push ' '
        else if c == '\\' then
          esc := true
          out := out.push ' '
        else if c == '"' then
          inStr := false
          out := out.push ' '
        else
          out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
      else if blockDepth > 0 then
        if c == '/' && next? == some '-' then
          blockDepth := blockDepth + 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '-' && next? == some '/' then
          blockDepth := blockDepth - 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else
          out := out.push (if c == '\n' then '\n' else ' ')
          i := i + 1
      else
        if c == '-' && next? == some '-' then
          inLine := true
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '/' && next? == some '-' then
          blockDepth := 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '"' then
          inStr := true
          out := out.push ' '
          i := i + 1
        else
          out := out.push c
          i := i + 1
    else
      break
  return String.ofList out.toList

/-- Strip Lean `--` line comments and nested `/- ... -/` block comments while preserving
`"..."` string literals intact (for parsing pinned string/constant declarations). -/
def stripLeanCommentsOnly (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let mut out : Array Char := Array.mkEmpty chars.size
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut esc := false
  for _ in [:chars.size] do
    if h : i < chars.size then
      let c := chars[i]
      let next? := chars[i + 1]?
      if inLine then
        if c == '\n' then
          inLine := false
          out := out.push '\n'
        else
          out := out.push ' '
        i := i + 1
      else if inStr then
        out := out.push c
        if esc then
          esc := false
        else if c == '\\' then
          esc := true
        else if c == '"' then
          inStr := false
        i := i + 1
      else if blockDepth > 0 then
        if c == '/' && next? == some '-' then
          blockDepth := blockDepth + 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '-' && next? == some '/' then
          blockDepth := blockDepth - 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else
          out := out.push (if c == '\n' then '\n' else ' ')
          i := i + 1
      else
        if c == '-' && next? == some '-' then
          inLine := true
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '/' && next? == some '-' then
          blockDepth := 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '"' then
          inStr := true
          out := out.push c
          i := i + 1
        else
          out := out.push c
          i := i + 1
    else
      break
  return String.ofList out.toList

def splitWhitespace (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if c.isWhitespace then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else
      cur := c :: cur
  if !cur.isEmpty then
    out := out.push (String.ofList cur.reverse)
  return out

def normalizeSpaces (s : String) : String :=
  " ".intercalate (splitWhitespace s).toList

/-- Tokenize Lean identifier-like tokens (alphanumeric, `_`, `.`, `'`, `?`). -/
def extractIdentTokens (s : String) : Array String := Id.run do
  let isIdChar (c : Char) : Bool :=
    c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '?'
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if isIdChar c then
      cur := c :: cur
    else
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
  if !cur.isEmpty then
    out := out.push (String.ofList cur.reverse)
  return out

private inductive ArithTok where
  | num (n : Nat)
  | plus
  | minus
  | mul
  | pow
  | lparen
  | rparen
  deriving BEq, Repr

private def lexNatExpr (s : String) : Except String (List ArithTok) := do
  let chars := s.toList.toArray
  let mut toks : Array ArithTok := #[]
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    if c.isWhitespace then
      i := i + 1
    else if c.isDigit then
      let mut n : Nat := 0
      while i < chars.size && (chars[i]!.isDigit || chars[i]! == '_') do
        let d := chars[i]!
        if d.isDigit then
          n := n * 10 + (d.toNat - '0'.toNat)
        i := i + 1
      toks := toks.push (.num n)
    else if c == '+' then
      toks := toks.push .plus; i := i + 1
    else if c == '-' then
      toks := toks.push .minus; i := i + 1
    else if c == '*' then
      toks := toks.push .mul; i := i + 1
    else if c == '^' then
      toks := toks.push .pow; i := i + 1
    else if c == '(' then
      toks := toks.push .lparen; i := i + 1
    else if c == ')' then
      toks := toks.push .rparen; i := i + 1
    else
      throw s!"unexpected char '{c}' in Nat expression '{s}'"
  return toks.toList

private partial def parseAdd (ts : List ArithTok) : Except String (Nat × List ArithTok) := do
  let (lhs, rest) ← parseMul ts
  go lhs rest
where
  go (acc : Nat) : List ArithTok → Except String (Nat × List ArithTok)
    | .plus :: rest => do
      let (rhs, rest') ← parseMul rest
      go (acc + rhs) rest'
    | .minus :: rest => do
      let (rhs, rest') ← parseMul rest
      if rhs > acc then
        throw s!"underflow in Nat subtraction: {acc} - {rhs}"
      go (acc - rhs) rest'
    | rest => .ok (acc, rest)

  parseMul (ts : List ArithTok) : Except String (Nat × List ArithTok) := do
    let (lhs, rest) ← parsePow ts
    goMul lhs rest

  goMul (acc : Nat) : List ArithTok → Except String (Nat × List ArithTok)
    | .mul :: rest => do
      let (rhs, rest') ← parsePow rest
      goMul (acc * rhs) rest'
    | rest => .ok (acc, rest)

  parsePow (ts : List ArithTok) : Except String (Nat × List ArithTok) := do
    let (base, rest) ← parseAtom ts
    match rest with
    | .pow :: rest' =>
      let (exp, rest'') ← parsePow rest'
      if exp > 128 then
        throw s!"exponent {exp} too large in Nat expression"
      return (base ^ exp, rest'')
    | _ => return (base, rest)

  parseAtom : List ArithTok → Except String (Nat × List ArithTok)
    | .num n :: rest => .ok (n, rest)
    | .lparen :: rest => do
      let (v, rest') ← parseAdd rest
      match rest' with
      | .rparen :: rest'' => .ok (v, rest'')
      | _ => .error "missing closing ')' in Nat expression"
    | [] => .error "unexpected end of Nat expression"
    | tok :: _ => .error s!"unexpected token {repr tok} in Nat expression"

/-- Evaluate a simple Lean `Nat` expression supporting decimal literals, `(...)`, `+`, `-`, `*`, and `^`. -/
def evalNatExpr (raw : String) : Except String Nat := do
  let trimmed := raw.trimAscii.toString
  let toks ← lexNatExpr trimmed
  let (v, rest) ← parseAdd toks
  unless rest.isEmpty do
    throw s!"trailing tokens in Nat expression '{trimmed}'"
  return v

/-- Strip an optional outer `some (...)` / `some ...` wrapper, returning `none` for `none`. -/
def unwrapOptionExpr (raw : String) : Option String :=
  let s := raw.trimAscii.toString
  if s == "none" then none
  else if s.startsWith "some " then
    some ((s.drop 5).toString.trimAscii.toString)
  else if s.startsWith "Option.some " then
    some ((s.drop 12).toString.trimAscii.toString)
  else
    some s

/-- Strip matching outer parentheses repeatedly. -/
def stripOuterParens (raw : String) : String := Id.run do
  let mut s := raw.trimAscii.toString
  for _ in [:16] do
    if s.startsWith "(" && s.endsWith ")" && s.length ≥ 2 then
      -- Only strip if the opening '(' matches the final ')'.
      let inner := (s.drop 1).dropEnd 1 |>.toString
      let mut depth : Int := 0
      let mut balanced := true
      for c in inner.toList do
        if c == '(' then depth := depth + 1
        else if c == ')' then
          depth := depth - 1
          if depth < 0 then
            balanced := false
            break
      if balanced && depth == 0 then
        s := inner.trimAscii.toString
      else
        break
    else
      break
  return s

/-- Parse a quoted Lean string literal `"..."` (after stripping optional `some` / parens). -/
def parseLeanStringLit (raw : String) : Except String String := do
  let s := stripOuterParens raw
  unless s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 do
    throw s!"expected string literal, got '{raw.trimAscii.toString}'"
  return ((s.drop 1).dropEnd 1).toString

/-- Parse a Lean `Bool` literal (`true` or `false`). -/
def parseLeanBoolLit (raw : String) : Except String Bool := do
  let s := stripOuterParens raw
  if s == "true" then return true
  else if s == "false" then return false
  else throw s!"expected Bool literal, got '{raw.trimAscii.toString}'"

/-! ## Section 3: Pin JSON, Allowlist JSON, and `formal-aiur.keys` Parsers -/

structure LivePinJson where
  rootAddress : String
  closureBlake3 : String
  equationsBlake3 : Option String
  programBlake3 : String
  packageBlake3 : String
  inlineFuse : Bool
  constFold : Bool
  byteListElim : Bool
  paramsStreamEntry : Bool
  vectorized : Bool
  vectorizedCount : Nat
  inlinedFnCount : Nat
  maxExpandDepth : Nat
  chosenMaxDegree : Nat
  entryIndex : Nat
  rowCap : Nat
  fuelEraseMin : Nat
  bindSlope : Nat
  bindSlack : Nat
  ptrSlope : Nat
  ptrSlack : Nat
  romDepthPerRow : Nat
  romDepth : Nat
  u32D : Nat
  programBytes? : Option Nat
  packageBytes? : Option Nat
  certifiedBindingsAllowlistCount : Nat
  certifiedBindingsAllowlistBlake3 : String
  deriving BEq, Repr

def groupedCallDepth (rowCap inlinedFnCount maxExpandDepth : Nat) : Nat :=
  (rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth

def checkGroupedCallDepthCap (inlineFuse : Bool)
    (rowCap inlinedFnCount maxExpandDepth u32D : Nat) : Bool :=
  if inlineFuse && u32D < minInlineFuseU32D then false
  else
    let d := groupedCallDepth rowCap inlinedFnCount maxExpandDepth
    let eff := if inlineFuse then 8 * d + 15 * u32D + 22 else d
    decide (eff + 1 ≤ maxCompiledCallDepth)

def checkStaticHfuelParametric (inlineFuse : Bool)
    (rowCap minFuel inlinedFnCount maxExpandDepth
     bindSlope bindSlack ptrSlope ptrSlack romDepth u32D : Nat)
    (constFold : Bool) : Bool :=
  let slope :=
    if inlineFuse then 8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
    else (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let cfSlack := if constFold then constFoldFuelSlack else 0
  let slack :=
    (if inlineFuse then
      (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
    else
      (bindSlope + 1) * maxExpandDepth +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) + cfSlack
  decide (rowCap * slope + slack ≤ minFuel)

/-- Parse and validate all 23 pinned fields, certified policy flags, `vk_blake3 == null`, and
arithmetic bounds of `tools/ixvm-c.pin.json`. -/
def parseLivePinJson (pinText : String) : Except String LivePinJson := do
  let j ← (Lean.Json.parse pinText).mapError fun e =>
    s!"tools/ixvm-c.pin.json: invalid JSON: {e}"
  let reqStr (k : String) : Except String String :=
    (j.getObjValAs? String k).mapError fun _ =>
      s!"tools/ixvm-c.pin.json: missing or invalid string '{k}'"
  let reqHex64 (k : String) : Except String String := do
    let v ← reqStr k
    unless isLowerHex64 v do
      throw s!"tools/ixvm-c.pin.json: malformed 64-hex '{k}': '{v}'"
    return v
  let reqHex128 (k : String) : Except String String := do
    let v ← reqStr k
    unless isLowerHex128 v do
      throw s!"tools/ixvm-c.pin.json: malformed 128-hex '{k}': '{v}'"
    return v
  let reqBool (k : String) : Except String Bool :=
    (j.getObjValAs? Bool k).mapError fun _ =>
      s!"tools/ixvm-c.pin.json: missing or invalid bool '{k}'"
  let reqExactBool (k : String) (want : Bool) : Except String Unit := do
    let v ← reqBool k
    unless v == want do
      throw s!"tools/ixvm-c.pin.json: '{k}'={v} (required {want})"
  let reqNat (k : String) : Except String Nat :=
    (j.getObjValAs? Nat k).mapError fun _ =>
      s!"tools/ixvm-c.pin.json: missing or invalid Nat '{k}'"

  let fmt ← reqStr "format"
  unless fmt == "ixcc-aiur-pin/1" do
    throw s!"tools/ixvm-c.pin.json: unsupported format '{fmt}' (expected 'ixcc-aiur-pin/1')"
  let entry ← reqStr "entry"
  unless entry == "IxVM::verify_claim" do
    throw s!"tools/ixvm-c.pin.json: unsupported entry '{entry}' (expected 'IxVM::verify_claim')"
  let roots ← (j.getObjValAs? (Array String) "roots").mapError fun _ =>
    "tools/ixvm-c.pin.json: missing or invalid 'roots' array"
  unless roots == #["IxCCAiur.IxVM.verify"] do
    throw s!"tools/ixvm-c.pin.json: unexpected roots {roots} (expected #[\"IxCCAiur.IxVM.verify\"])"
  match j.getObjVal? "vk_blake3" with
  | .ok .null => pure ()
  | .ok other =>
    throw s!"tools/ixvm-c.pin.json: vk_blake3 must be null (got {other.compress})"
  | .error _ =>
    throw "tools/ixvm-c.pin.json: missing required 'vk_blake3' field (expected null)"

  reqExactBool "certified_build" true
  reqExactBool "certified_artifact" true
  reqExactBool "params_entry" true
  reqExactBool "params_stream_entry" true
  reqExactBool "byte_list_elim" true
  reqExactBool "static_hfuel_ok" true
  reqExactBool "vectorized" true
  let vectorized := true
  let vectorizedCount ← reqNat "vectorized_count"
  unless vectorizedCount == expectedVectorizedCount do
    throw s!"tools/ixvm-c.pin.json: vectorized_count={vectorizedCount} (required {expectedVectorizedCount})"

  let rootAddress ← reqHex128 "root_address"
  let closureBlake3 ← reqHex64 "closure_blake3"
  let equationsBlake3 : Option String ← match j.getObjVal? "equations_blake3" with
    | .ok .null => pure none
    | .ok (.str s) =>
      if isLowerHex64 s then pure (some s)
      else throw s!"tools/ixvm-c.pin.json: 'equations_blake3' must be null or 64-hex, got '{s}'"
    | .ok _ => throw "tools/ixvm-c.pin.json: 'equations_blake3' must be null or 64-hex string"
    | .error _ => throw "tools/ixvm-c.pin.json: missing required 'equations_blake3' field"
  let programBlake3 ← reqHex64 "program_blake3"
  let packageBlake3 ← reqHex64 "package_blake3"
  let inlineFuse ← reqBool "inline_fuse"
  unless inlineFuse == true do
    throw s!"tools/ixvm-c.pin.json: 'inline_fuse'={inlineFuse} (required true)"
  let constFold ← reqBool "const_fold"
  let byteListElim := true
  let paramsStreamEntry := true
  let inlinedFnCount ← reqNat "inlined_fn_count"
  let maxExpandDepth ← reqNat "max_expand_depth"
  let chosenMaxDegree ← reqNat "chosen_max_degree"
  let entryIndex ← reqNat "entry_index"
  let rowCap ← reqNat "row_cap"
  let fuelEraseMin ← reqNat "fuel_erase_min"
  let bindSlope ← reqNat "bind_slope"
  let bindSlack ← reqNat "bind_slack"
  let ptrSlope ← reqNat "ptr_slope"
  let ptrSlack ← reqNat "ptr_slack"
  let romDepthPerRow ← reqNat "rom_depth_per_row"
  let romDepth ← reqNat "rom_depth"
  let u32D ← reqNat "u32_d"
  let programBytes? := (j.getObjValAs? Nat "program_bytes").toOption
  let packageBytes? := (j.getObjValAs? Nat "package_bytes").toOption
  let certifiedBindingsAllowlistCount ← reqNat "certified_bindings_allowlist_count"
  let certifiedBindingsAllowlistBlake3 ← reqHex128 "certified_bindings_allowlist_blake3"

  unless entryIndex == 0 do
    throw s!"tools/ixvm-c.pin.json: entry_index={entryIndex} (expected 0)"
  unless rowCap ≥ 1 && rowCap ≤ maxCompiledRowCap do
    throw s!"tools/ixvm-c.pin.json: row_cap={rowCap} out of certified range 1..={maxCompiledRowCap}"
  unless inlinedFnCount ≥ 1 do
    throw s!"tools/ixvm-c.pin.json: inlined_fn_count={inlinedFnCount} (must be >= 1)"
  unless u32D ≥ minInlineFuseU32D do
    throw s!"tools/ixvm-c.pin.json: u32_d={u32D} < {minInlineFuseU32D} (required >= {minInlineFuseU32D} for inline_fuse=true)"
  unless fuelEraseMin ≥ minCompiledFuelErase do
    throw s!"tools/ixvm-c.pin.json: fuel_erase_min={fuelEraseMin} < {minCompiledFuelErase}"
  unless romDepth == rowCap * romDepthPerRow do
    throw s!"tools/ixvm-c.pin.json: rom_depth={romDepth} != row_cap * rom_depth_per_row ({rowCap * romDepthPerRow})"
  unless certifiedBindingsAllowlistCount == expectedAllowlistCount do
    throw s!"tools/ixvm-c.pin.json: certified_bindings_allowlist_count={certifiedBindingsAllowlistCount} (expected {expectedAllowlistCount})"
  unless checkGroupedCallDepthCap inlineFuse rowCap inlinedFnCount maxExpandDepth u32D do
    throw "tools/ixvm-c.pin.json: grouped call depth exceeds natLimit (2^56)"
  unless checkStaticHfuelParametric inlineFuse rowCap fuelEraseMin inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold do
    throw "tools/ixvm-c.pin.json: checkStaticHfuelParametric failed on live pin parameters"

  return {
    rootAddress, closureBlake3, equationsBlake3, programBlake3, packageBlake3,
    inlineFuse, constFold, byteListElim, paramsStreamEntry,
    vectorized, vectorizedCount,
    inlinedFnCount, maxExpandDepth, chosenMaxDegree, entryIndex,
    rowCap, fuelEraseMin, bindSlope, bindSlack, ptrSlope, ptrSlack,
    romDepthPerRow, romDepth, u32D, programBytes?, packageBytes?,
    certifiedBindingsAllowlistCount, certifiedBindingsAllowlistBlake3
  }

/-- Validate `tools/ixvm-c.certified-bindings.json` against `pin`: exact raw 64-byte `B2M16` match,
exact 29 unique bindings with 128-hex addresses, and zero `blake3.hash` entry. -/
def checkAllowlist (pin : LivePinJson) (allowlistRaw : ByteArray) (allowlistText : String) :
    List String := Id.run do
  let mut errs : List String := []
  let actualDigest := b2m16Hex allowlistRaw
  if actualDigest != pin.certifiedBindingsAllowlistBlake3 then
    errs := errs ++ [
      s!"allowlist: b2m16(tools/ixvm-c.certified-bindings.json)={actualDigest} != pin certified_bindings_allowlist_blake3={pin.certifiedBindingsAllowlistBlake3}"]
  match Lean.Json.parse allowlistText with
  | .error e =>
    return errs ++ [s!"allowlist: invalid JSON in tools/ixvm-c.certified-bindings.json: {e}"]
  | .ok j =>
    match j.getObjValAs? String "format" with
    | .ok "ixcc-aiur-certified-bindings/1" => pure ()
    | .ok fmt =>
      errs := errs ++ [s!"allowlist: unexpected format '{fmt}' (expected 'ixcc-aiur-certified-bindings/1')"]
    | .error _ =>
      errs := errs ++ ["allowlist: missing 'format' field"]
    match j.getObjValAs? (Array Lean.Json) "bindings" with
    | .error _ =>
      errs := errs ++ ["allowlist: missing or invalid 'bindings' array"]
    | .ok arr =>
      if arr.size != expectedAllowlistCount then
        errs := errs ++ [
          s!"allowlist: expected exactly {expectedAllowlistCount} entries, found {arr.size}"]
      if arr.size != pin.certifiedBindingsAllowlistCount then
        errs := errs ++ [
          s!"allowlist: entry count {arr.size} != pin certified_bindings_allowlist_count {pin.certifiedBindingsAllowlistCount}"]
      let mut seenAddrs : Std.HashSet String := {}
      let mut seenIntrinsics : Std.HashSet String := {}
      let mut seenLeanNames : Std.HashSet String := {}
      for (entry, idx) in arr.zipIdx do
        match entry.getObjValAs? String "address",
              entry.getObjValAs? String "intrinsic",
              entry.getObjValAs? String "lean_name" with
        | .ok addr, .ok intr, .ok lname =>
          if !isLowerHex128 addr then
            errs := errs ++ [s!"allowlist[{idx}]: malformed 128-hex address '{addr}'"]
          if intr.isEmpty || lname.isEmpty then
            errs := errs ++ [s!"allowlist[{idx}]: empty intrinsic or lean_name"]
          if intr == "blake3.hash" then
            errs := errs ++ [s!"allowlist[{idx}]: forbidden 'blake3.hash' entry present"]
          if seenAddrs.contains addr then
            errs := errs ++ [s!"allowlist[{idx}]: duplicate address '{addr}'"]
          if seenIntrinsics.contains intr then
            errs := errs ++ [s!"allowlist[{idx}]: duplicate intrinsic '{intr}'"]
          if seenLeanNames.contains lname then
            errs := errs ++ [s!"allowlist[{idx}]: duplicate lean_name '{lname}'"]
          seenAddrs := seenAddrs.insert addr
          seenIntrinsics := seenIntrinsics.insert intr
          seenLeanNames := seenLeanNames.insert lname
        | _, _, _ =>
          errs := errs ++ [s!"allowlist[{idx}]: missing string fields address/intrinsic/lean_name"]
  return errs

structure FormalKeysSummary where
  ixvmIdentity : String
  ixvmVk : String
  ixvmEntry : Nat
  ixvmCIdentity : String
  ixvmCVk : String
  ixvmCEntry : Nat
  ixvmCPinDigest : String
  deriving BEq, Repr

/-- Parse `ixvm`, `ixvm-c`, and `ixvm-c-pin` entries from `tools/formal-aiur.keys`. -/
def parseFormalKeys (keysText : String) : Except String FormalKeysSummary := do
  let mut ixvm? : Option (String × String × Nat) := none
  let mut ixvmC? : Option (String × String × Nat) := none
  let mut ixvmCPin? : Option String := none
  for rawLine in keysText.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let cols := (line.splitOn " ").filter (!·.isEmpty)
    match cols with
    | ["ixvm-a", id, vk, entryStr] =>
      if ixvm?.isSome then throw "tools/formal-aiur.keys: duplicate 'ixvm-a' line"
      unless isLowerHex64 id && isLowerHex64 vk do
        throw s!"tools/formal-aiur.keys: malformed 'ixvm-a' digests in '{line}'"
      let some e := entryStr.toNat?
        | throw s!"tools/formal-aiur.keys: invalid entry index in '{line}'"
      ixvm? := some (id, vk, e)
    | ["ixvm-c", id, vk, entryStr] =>
      if ixvmC?.isSome then throw "tools/formal-aiur.keys: duplicate 'ixvm-c' line"
      unless isLowerHex64 id && isLowerHex64 vk do
        throw s!"tools/formal-aiur.keys: malformed 'ixvm-c' digests in '{line}'"
      let some e := entryStr.toNat?
        | throw s!"tools/formal-aiur.keys: invalid entry index in '{line}'"
      ixvmC? := some (id, vk, e)
    | ["ixvm-c-pin", digest] =>
      if ixvmCPin?.isSome then throw "tools/formal-aiur.keys: duplicate 'ixvm-c-pin' line"
      unless isLowerHex64 digest do
        throw s!"tools/formal-aiur.keys: malformed 'ixvm-c-pin' digest '{digest}'"
      ixvmCPin? := some digest
    | _ => pure ()
  let some (ixvmIdentity, ixvmVk, ixvmEntry) := ixvm?
    | throw "tools/formal-aiur.keys: missing 'ixvm-a' line"
  let some (ixvmCIdentity, ixvmCVk, ixvmCEntry) := ixvmC?
    | throw "tools/formal-aiur.keys: missing 'ixvm-c' line"
  let some ixvmCPinDigest := ixvmCPin?
    | throw "tools/formal-aiur.keys: missing 'ixvm-c-pin' line"
  return {
    ixvmIdentity, ixvmVk, ixvmEntry, ixvmCIdentity, ixvmCVk, ixvmCEntry, ixvmCPinDigest
  }

def checkFormalKeysAgainstPin (pin : LivePinJson) (pinRaw : ByteArray)
    (keys : FormalKeysSummary) : List String := Id.run do
  let mut errs : List String := []
  if keys.ixvmCIdentity != pin.packageBlake3 then
    errs := errs ++ [
      s!"formal-aiur.keys: ixvm-c identity ({keys.ixvmCIdentity}) != pin package_blake3 ({pin.packageBlake3})"]
  if keys.ixvmCEntry != pin.entryIndex then
    errs := errs ++ [
      s!"formal-aiur.keys: ixvm-c entry ({keys.ixvmCEntry}) != pin entry_index ({pin.entryIndex})"]
  if keys.ixvmCVk == keys.ixvmVk then
    errs := errs ++ [
      s!"formal-aiur.keys: ixvm-c VK ({keys.ixvmCVk}) must be strictly distinct from handwritten ixvm VK"]
  let actualPinDigest := blake3Hex pinRaw
  if keys.ixvmCPinDigest != actualPinDigest then
    errs := errs ++ [
      s!"formal-aiur.keys: ixvm-c-pin ({keys.ixvmCPinDigest}) != blake3(tools/ixvm-c.pin.json) ({actualPinDigest})"]
  return errs

/-! ## Section 4: Lean Source Parsers for Pinned Constants, Declarations, & Fences -/

/-- Extract the line range of a top-level declaration starting with `<kw> <name>` (with optional
`private`/`protected` prefix) in comment-stripped Lean source. -/
def isTopLevelDeclStart (line : String) : Bool :=
  let t := line.trimAscii.toString
  -- Must begin at column 0 (non-indented) to separate top-level items cleanly.
  !line.isEmpty && !line.startsWith " " && !line.startsWith "\t" &&
  (["def ", "theorem ", "lemma ", "abbrev ", "structure ", "inductive ", "class ",
    "instance ", "private ", "protected ", "noncomputable ", "section ", "section",
    "end ", "end", "namespace ", "variable ", "open ", "universe ", "set_option ",
    "#guard", "#print", "#check", "axiom "].any fun pfx => t.startsWith pfx)

/-- Extract a top-level declaration block (`def`/`theorem`/etc. with exact name `declName`)
from `text` (which should already have comments stripped). Returns the sliced block if found. -/
def extractTopLevelDecl (strippedText : String) (kw declName : String) : Option String := Id.run do
  let lines := (strippedText.splitOn "\n").toArray
  let mut i := 0
  while i < lines.size do
    let line := lines[i]!
    if !line.startsWith " " && !line.startsWith "\t" then
      let toks := splitWhitespace line
      let matched :=
        (toks.size ≥ 2 && toks[0]! == kw && toks[1]! == declName) ||
        (toks.size ≥ 3 && (toks[0]! == "private" || toks[0]! == "protected" || toks[0]! == "noncomputable") &&
          toks[1]! == kw && toks[2]! == declName)
      if matched then
        let mut block : Array String := #[line]
        let mut j := i + 1
        while j < lines.size do
          if isTopLevelDeclStart lines[j]! then
            break
          block := block.push lines[j]!
          j := j + 1
        return some ("\n".intercalate block.toList)
    i := i + 1
  return none

/-- Extract the `{ ... }` record literal body from a declaration block, returning `fieldName ↦ rhs`. -/
def parseRecordFields (declBlock : String) : Except String (Std.HashMap String String) := do
  let chars := declBlock.toList.toArray
  let mut startIdx? : Option Nat := none
  for i in [:chars.size] do
    if chars[i]! == '{' then
      startIdx? := some (i + 1)
      break
  let some startIdx := startIdx?
    | throw "missing '{' in record literal"
  let mut depth : Nat := 1
  let mut inStr := false
  let mut esc := false
  let mut endIdx? : Option Nat := none
  let mut i := startIdx
  while i < chars.size do
    let c := chars[i]!
    if inStr then
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
    else
      if c == '"' then inStr := true
      else if c == '{' then depth := depth + 1
      else if c == '}' then
        depth := depth - 1
        if depth == 0 then
          endIdx? := some i
          break
    i := i + 1
  let some endIdx := endIdx?
    | throw "unclosed '{' in record literal"
  let body := String.ofList ((chars.extract startIdx endIdx).toList)
  -- Split lines into `field := value` entries (supporting multi-line continuations).
  let mut fields : Std.HashMap String String := {}
  let mut curKey? : Option String := none
  let mut curValLines : Array String := #[]
  let flush (f : Std.HashMap String String) (k? : Option String) (vs : Array String) :
      Std.HashMap String String :=
    match k? with
    | none => f
    | some k =>
      let joined := (" ".intercalate vs.toList).trimAscii.toString
      let cleaned := if joined.endsWith "," then (joined.dropEnd 1).toString.trimAscii.toString else joined
      f.insert k cleaned
  for rawLine in body.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let parts := line.splitOn ":="
    if parts.length ≥ 2 then
      let lhs := parts.head!.trimAscii.toString
      let lhsToks := splitWhitespace lhs
      if lhsToks.size == 1 then
        fields := flush fields curKey? curValLines
        curKey? := some lhsToks[0]!
        let rhs := (":=".intercalate parts.tail).trimAscii.toString
        curValLines := #[rhs]
      else
        curValLines := curValLines.push line
    else
      curValLines := curValLines.push line
  fields := flush fields curKey? curValLines
  return fields

/-- Extract the RHS of a simple top-level `def <name> ... := <rhs>` (from comment-stripped text). -/
def extractDefRhs (strippedCommentsOnly : String) (name : String) : Option String := do
  let blk ← extractTopLevelDecl strippedCommentsOnly "def" name
  let parts := blk.splitOn ":="
  if parts.length < 2 then none
  else some ((":=".intercalate parts.tail).trimAscii.toString)

/-- Extract named keyword arguments `(key := val)` from a call expression block. -/
def extractNamedArgs (block : String) : Std.HashMap String String := Id.run do
  let chars := block.toList.toArray
  let mut out : Std.HashMap String String := {}
  let mut i := 0
  while i < chars.size do
    if chars[i]! == '(' then
      let mut depth : Nat := 1
      let mut inStr := false
      let mut esc := false
      let mut j := i + 1
      while j < chars.size && depth > 0 do
        let c := chars[j]!
        if inStr then
          if esc then esc := false
          else if c == '\\' then esc := true
          else if c == '"' then inStr := false
        else
          if c == '"' then inStr := true
          else if c == '(' then depth := depth + 1
          else if c == ')' then depth := depth - 1
        j := j + 1
      if depth == 0 && j > i + 1 then
        let inner := String.ofList ((chars.extract (i + 1) (j - 1)).toList)
        let parts := inner.splitOn ":="
        if parts.length ≥ 2 then
          let lhs := parts.head!.trimAscii.toString
          let lhsToks := splitWhitespace lhs
          if lhsToks.size == 1 then
            let rhs := (":=".intercalate parts.tail).trimAscii.toString
            out := out.insert lhsToks[0]! rhs
      i := j
    else
      i := i + 1
  return out

private def checkStrField (ctx : String) (fields : Std.HashMap String String)
    (key expected : String) (required : Bool := true) : List String :=
  match fields[key]? with
  | none => if required then [s!"{ctx}: missing field '{key}'"] else []
  | some raw =>
    match parseLeanStringLit raw with
    | .ok actual =>
      if actual == expected then []
      else [s!"{ctx}: '{key}' = \"{actual}\" != expected \"{expected}\""]
    | .error e => [s!"{ctx}: '{key}': {e}"]

private def checkOptStrField (ctx : String) (fields : Std.HashMap String String)
    (key : String) (expected : Option String) (required : Bool := true) : List String :=
  match fields[key]? with
  | none => if required then [s!"{ctx}: missing field '{key}'"] else []
  | some raw =>
    match unwrapOptionExpr raw, expected with
    | none, none => []
    | none, some exp => [s!"{ctx}: '{key}' = none != expected some \"{exp}\""]
    | some _, none => [s!"{ctx}: '{key}' = {raw} != expected none (vk_blake3 == null)"]
    | some inner, some exp =>
      match parseLeanStringLit inner with
      | .ok actual =>
        if actual == exp then []
        else [s!"{ctx}: '{key}' = some \"{actual}\" != expected some \"{exp}\""]
      | .error e => [s!"{ctx}: '{key}': {e}"]

private def checkBoolField (ctx : String) (fields : Std.HashMap String String)
    (key : String) (expected : Bool) (required : Bool := true) : List String :=
  match fields[key]? with
  | none => if required then [s!"{ctx}: missing field '{key}'"] else []
  | some raw =>
    match unwrapOptionExpr raw with
    | none => [s!"{ctx}: '{key}' = none != expected {expected}"]
    | some inner =>
      match parseLeanBoolLit inner with
      | .ok actual =>
        if actual == expected then []
        else [s!"{ctx}: '{key}' = {actual} != expected {expected}"]
      | .error e => [s!"{ctx}: '{key}': {e}"]

private def checkNatField (ctx : String) (fields : Std.HashMap String String)
    (key : String) (expected : Nat) (required : Bool := true) : List String :=
  match fields[key]? with
  | none => if required then [s!"{ctx}: missing field '{key}'"] else []
  | some raw =>
    match unwrapOptionExpr raw with
    | none => [s!"{ctx}: '{key}' = none != expected {expected}"]
    | some inner =>
      match evalNatExpr (stripOuterParens inner) with
      | .ok actual =>
        if actual == expected then []
        else [s!"{ctx}: '{key}' = {actual} != expected {expected}"]
      | .error e => [s!"{ctx}: '{key}': {e}"]

private def checkFirstPresentNat (ctx : String) (fields : Std.HashMap String String)
    (keys : List String) (expected : Nat) : Bool × List String :=
  match keys.findSome? fun k => fields[k]?.map (k, ·) with
  | none => (false, [])
  | some (k, raw) =>
    match unwrapOptionExpr raw with
    | none => (true, [s!"{ctx}: '{k}' = none != expected {expected}"])
    | some inner =>
      match evalNatExpr (stripOuterParens inner) with
      | .ok actual =>
        if actual == expected then (true, [])
        else (true, [s!"{ctx}: '{k}' = {actual} != expected {expected}"])
      | .error e => (true, [s!"{ctx}: '{k}': {e}"])

private def checkFirstPresentOptStr (ctx : String) (fields : Std.HashMap String String)
    (keys : List String) (expected : Option String) : Bool × List String :=
  match keys.findSome? fun k => fields[k]?.map (k, ·) with
  | none => (false, [])
  | some (k, _) => (true, checkOptStrField ctx fields k expected true)

private def checkFirstPresentBool (ctx : String) (fields : Std.HashMap String String)
    (keys : List String) (expected : Bool) : Bool × List String :=
  match keys.findSome? fun k => fields[k]?.map (k, ·) with
  | none => (false, [])
  | some (k, raw) =>
    match unwrapOptionExpr raw with
    | none => (true, [s!"{ctx}: '{k}' = none != expected {expected}"])
    | some inner =>
      match parseLeanBoolLit inner with
      | .ok actual =>
        if actual == expected then (true, [])
        else (true, [s!"{ctx}: '{k}' = {actual} != expected {expected}"])
      | .error e => (true, [s!"{ctx}: '{k}': {e}"])

/-- Validate `s6PureVerifyCertManifest` in `PureVerifyBridge.lean` and `s6ReferenceVkDigest` /
`s6ReferencePinJsonDigest` / live `ixvm-c` pin in `ConcreteArtifactWitness.lean` against
`tools/ixvm-c.pin.json` and `tools/formal-aiur.keys`. -/
def checkBridgeAndWitnessPins (pin : LivePinJson) (keys : FormalKeysSummary)
    (pureVerifyBridgeText sq8ConcreteWitnessText : String) : List String := Id.run do
  let mut errs : List String := []
  let bridgeNoComments := stripLeanCommentsOnly pureVerifyBridgeText
  let sq8NoComments := stripLeanCommentsOnly sq8ConcreteWitnessText

  let mut sawPtrSlope := false
  let mut sawPtrSlack := false
  let mut sawRomDepthPerRow := false
  let mut sawRomDepth := false
  let mut sawU32D := false

  -- 1. PureVerifyBridge.lean: `def s6PureVerifyCertManifest`
  match extractTopLevelDecl bridgeNoComments "def" "s6PureVerifyCertManifest" with
  | none =>
    errs := errs ++ ["PureVerifyBridge.lean: missing `def s6PureVerifyCertManifest`"]
  | some blk =>
    match parseRecordFields blk with
    | .error e =>
      errs := errs ++ [s!"PureVerifyBridge.lean: cannot parse s6PureVerifyCertManifest: {e}"]
    | .ok f =>
      let ctx := "PureVerifyBridge.s6PureVerifyCertManifest"
      errs := errs ++ checkStrField ctx f "entry" "IxVM::verify_claim"
      errs := errs ++ checkOptStrField ctx f "rootAddrHex" (some pin.rootAddress)
      errs := errs ++ checkStrField ctx f "closureDigestHex" pin.closureBlake3
      errs := errs ++ checkOptStrField ctx f "equationsDigestHex" pin.equationsBlake3
      errs := errs ++ checkStrField ctx f "programDigestHex" pin.programBlake3
      errs := errs ++ checkStrField ctx f "packageDigestHex" pin.packageBlake3
      errs := errs ++ checkNatField ctx f "chosenMaxDegree" pin.chosenMaxDegree
      errs := errs ++ checkNatField ctx f "inlinedFnCount" pin.inlinedFnCount
      errs := errs ++ checkNatField ctx f "maxExpandDepth" pin.maxExpandDepth
      errs := errs ++ checkNatField ctx f "fuelEraseMin" pin.fuelEraseMin
      errs := errs ++ checkBoolField ctx f "inlineFuse" pin.inlineFuse
      errs := errs ++ checkBoolField ctx f "constFold" pin.constFold
      errs := errs ++ checkBoolField ctx f "certifiedBuild" true
      errs := errs ++ checkBoolField ctx f "certifiedArtifact" true
      errs := errs ++ checkBoolField ctx f "paramsEntry" true
      errs := errs ++ checkNatField ctx f "rowCap?" pin.rowCap
      errs := errs ++ checkNatField ctx f "bindSlope?" pin.bindSlope
      errs := errs ++ checkNatField ctx f "bindSlack?" pin.bindSlack
      errs := errs ++ checkBoolField ctx f "staticHfuelOk?" true
      let (p1, e1) := checkFirstPresentNat ctx f ["ptrSlope?", "ptrSlope"] pin.ptrSlope
      let (p2, e2) := checkFirstPresentNat ctx f ["ptrSlack?", "ptrSlack"] pin.ptrSlack
      let (p3, e3) := checkFirstPresentNat ctx f ["romDepthPerRow?", "romDepthPerRow"] pin.romDepthPerRow
      let (p4, e4) := checkFirstPresentNat ctx f ["romDepth?", "romDepth"] pin.romDepth
      let (pU32, eU32) := checkFirstPresentNat ctx f ["u32D?", "u32D"] pin.u32D
      let (_, eBle) := checkFirstPresentBool ctx f ["byteListElim?", "byteListElim"] pin.byteListElim
      let (_, ePse) := checkFirstPresentBool ctx f ["paramsStreamEntry?", "paramsStreamEntry"] pin.paramsStreamEntry
      let eProgB := match pin.programBytes? with
        | none => []
        | some pb => (checkFirstPresentNat ctx f ["programBytes?", "programBytes"] pb).2
      let ePkgB := match pin.packageBytes? with
        | none => []
        | some pkb => (checkFirstPresentNat ctx f ["packageBytes?", "packageBytes"] pkb).2
      let (_, e5) := checkFirstPresentNat ctx f
        ["certifiedBindingsAllowlistCount?", "certifiedBindingsAllowlistCount", "allowlistCount?"]
        pin.certifiedBindingsAllowlistCount
      let (_, e6) := checkFirstPresentOptStr ctx f
        ["certifiedBindingsAllowlistDigestHex?", "certifiedBindingsAllowlistBlake3?",
         "certifiedBindingsAllowlistBlake3", "allowlistDigestHex?"]
        (some pin.certifiedBindingsAllowlistBlake3)
      let (_, eVec) := checkFirstPresentBool ctx f ["vectorized?", "vectorized"] pin.vectorized
      let (_, e7) := checkFirstPresentOptStr ctx f ["vkBlake3?", "vkDigestHex?"] none
      sawPtrSlope := sawPtrSlope || p1
      sawPtrSlack := sawPtrSlack || p2
      sawRomDepthPerRow := sawRomDepthPerRow || p3
      sawRomDepth := sawRomDepth || p4
      sawU32D := sawU32D || pU32
      errs := errs ++ e1 ++ e2 ++ e3 ++ e4 ++ eU32 ++ eBle ++ ePse ++ eProgB ++ ePkgB ++ e5 ++ e6 ++ eVec ++ e7

  -- Optional VK / pin-JSON digest defs in PureVerifyBridge.lean (if present, must match!)
  let mut resolvedVkInBridge := false
  if let some vkRhs := extractDefRhs bridgeNoComments "s6ReferenceVkDigest" then
    match parseLeanStringLit vkRhs with
    | .ok actual =>
      resolvedVkInBridge := true
      if actual != keys.ixvmCVk then
        errs := errs ++ [
          s!"PureVerifyBridge.s6ReferenceVkDigest = \"{actual}\" != formal-aiur.keys ixvm-c VK \"{keys.ixvmCVk}\""]
      if actual == keys.ixvmVk then
        errs := errs ++ [
          s!"PureVerifyBridge.s6ReferenceVkDigest matches handwritten ixvm VK \"{keys.ixvmVk}\" instead of ixvm-c VK"]
    | .error e =>
      errs := errs ++ [s!"PureVerifyBridge.s6ReferenceVkDigest: {e}"]

  let mut resolvedPinInBridge := false
  if let some pinRhs := extractDefRhs bridgeNoComments "s6ReferencePinJsonDigest" then
    match parseLeanStringLit pinRhs with
    | .ok actual =>
      resolvedPinInBridge := true
      if actual != keys.ixvmCPinDigest then
        errs := errs ++ [
          s!"PureVerifyBridge.s6ReferencePinJsonDigest = \"{actual}\" != formal-aiur.keys ixvm-c-pin \"{keys.ixvmCPinDigest}\""]
    | .error e =>
      errs := errs ++ [s!"PureVerifyBridge.s6ReferencePinJsonDigest: {e}"]

  -- 2. ConcreteArtifactWitness.lean: `s6ReferenceVkDigest`, `s6ReferencePinJsonDigest`, live pin
  match extractDefRhs sq8NoComments "s6ReferenceVkDigest" with
  | none =>
    unless resolvedVkInBridge do
      errs := errs ++ ["ConcreteArtifactWitness.lean: missing `def s6ReferenceVkDigest`"]
  | some vkRhs =>
    let trimmed := stripOuterParens vkRhs
    if resolvedVkInBridge && (trimmed == "Translate.s6ReferenceVkDigest" ||
        trimmed == "IxCC.AiurBackend.Translate.s6ReferenceVkDigest") then
      pure ()
    else
      match parseLeanStringLit vkRhs with
      | .ok actual =>
        if actual != keys.ixvmCVk then
          errs := errs ++ [
            s!"ConcreteArtifactWitness.s6ReferenceVkDigest = \"{actual}\" != formal-aiur.keys ixvm-c VK \"{keys.ixvmCVk}\""]
        if actual == keys.ixvmVk then
          errs := errs ++ [
            s!"ConcreteArtifactWitness.s6ReferenceVkDigest uses handwritten ixvm VK \"{keys.ixvmVk}\" instead of ixvm-c VK"]
      | .error e =>
        errs := errs ++ [s!"ConcreteArtifactWitness.s6ReferenceVkDigest: {e}"]

  match extractDefRhs sq8NoComments "s6ReferencePinJsonDigest" with
  | none =>
    unless resolvedPinInBridge do
      errs := errs ++ ["ConcreteArtifactWitness.lean: missing `def s6ReferencePinJsonDigest`"]
  | some pinRhs =>
    let trimmed := stripOuterParens pinRhs
    if resolvedPinInBridge && (trimmed == "Translate.s6ReferencePinJsonDigest" ||
        trimmed == "IxCC.AiurBackend.Translate.s6ReferencePinJsonDigest") then
      pure ()
    else
      match parseLeanStringLit pinRhs with
      | .ok actual =>
        if actual != keys.ixvmCPinDigest then
          errs := errs ++ [
            s!"ConcreteArtifactWitness.s6ReferencePinJsonDigest = \"{actual}\" != formal-aiur.keys ixvm-c-pin \"{keys.ixvmCPinDigest}\""]
      | .error e =>
        errs := errs ++ [s!"ConcreteArtifactWitness.s6ReferencePinJsonDigest must be exact 64-hex string literal ({e})"]

  -- Inspect live concrete pin definition in ConcreteArtifactWitness.lean
  let livePinDecl? :=
    extractTopLevelDecl sq8NoComments "def" "s6ConcretePin_blake3Slope63" |>.orElse fun _ =>
      extractTopLevelDecl sq8NoComments "def" "s6ConcretePin_live"
  match livePinDecl? with
  | none =>
    errs := errs ++ ["ConcreteArtifactWitness.lean: missing `def s6ConcretePin_blake3Slope63`"]
  | some blk =>
    let ctx := "ConcreteArtifactWitness.s6ConcretePin_blake3Slope63"
    let named := extractNamedArgs blk
    let recFields := (parseRecordFields blk).toOption.getD {}
    let merged : Std.HashMap String String :=
      recFields.fold (fun m k v => m.insert k v) named
    let (_, eRc) := checkFirstPresentNat ctx merged ["rowCap"] pin.rowCap
    let (_, eBs) := checkFirstPresentNat ctx merged ["bindSlope"] pin.bindSlope
    let (_, eBsl) := checkFirstPresentNat ctx merged ["bindSlack"] pin.bindSlack
    let (p1, e1) := checkFirstPresentNat ctx merged ["ptrSlope"] pin.ptrSlope
    let (p2, e2) := checkFirstPresentNat ctx merged ["ptrSlack"] pin.ptrSlack
    let (p3, e3) := checkFirstPresentNat ctx merged ["romDepthPerRow?", "romDepthPerRow"] pin.romDepthPerRow
    let (p4, e4) := checkFirstPresentNat ctx merged ["romDepth"] pin.romDepth
    let (pU32, eU32) := checkFirstPresentNat ctx merged ["u32D?", "u32D"] pin.u32D
    let (_, eFuse) := checkFirstPresentBool ctx merged ["inlineFuse"] pin.inlineFuse
    let (_, eCf) := checkFirstPresentBool ctx merged ["constFold"] pin.constFold
    let (_, eVec) := checkFirstPresentBool ctx merged ["vectorized"] pin.vectorized
    let (_, eVecC) := checkFirstPresentNat ctx merged ["vectorizedCount"] pin.vectorizedCount
    let (_, e5) := checkFirstPresentNat ctx merged ["entryIndex"] pin.entryIndex
    sawPtrSlope := sawPtrSlope || p1
    sawPtrSlack := sawPtrSlack || p2
    sawRomDepthPerRow := sawRomDepthPerRow || p3
    sawRomDepth := sawRomDepth || p4
    sawU32D := sawU32D || pU32
    errs := errs ++ eRc ++ eBs ++ eBsl ++ e1 ++ e2 ++ e3 ++ e4 ++ eU32 ++ eFuse ++ eCf ++ eVec ++ eVecC ++ e5

  unless sawPtrSlope do
    errs := errs ++ [s!"PureVerifyBridge/ConcreteArtifactWitness: missing pinned ptrSlope={pin.ptrSlope}"]
  unless sawPtrSlack do
    errs := errs ++ [s!"PureVerifyBridge/ConcreteArtifactWitness: missing pinned ptrSlack={pin.ptrSlack}"]
  unless sawRomDepthPerRow do
    errs := errs ++ [s!"PureVerifyBridge/ConcreteArtifactWitness: missing pinned romDepthPerRow={pin.romDepthPerRow}"]
  unless sawRomDepth do
    errs := errs ++ [s!"PureVerifyBridge/ConcreteArtifactWitness: missing pinned romDepth={pin.romDepth}"]
  unless sawU32D do
    errs := errs ++ [s!"PureVerifyBridge/ConcreteArtifactWitness: missing pinned u32D={pin.u32D}"]

  -- Check `hFnCount` and `hExpand` in `h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63`
  if let some thmBlk :=
      extractTopLevelDecl sq8NoComments "theorem" "h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63" then
    let norm := normalizeSpaces thmBlk
    let fnOk :=
      hasSubstr norm s!"functions.length = {pin.inlinedFnCount}" ||
      hasSubstr norm "functions.length = s6ConcretePin_blake3Slope63.inlinedFnCount" ||
      hasSubstr norm "functions.length = Translate.s6PureVerifyCertManifest.inlinedFnCount"
    if !fnOk then
      errs := errs ++ [
        s!"ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63: expected `functions.length = {pin.inlinedFnCount}`"]
    let expOk :=
      hasSubstr norm s!"maxExpandDepth = {pin.maxExpandDepth}" ||
      hasSubstr norm "maxExpandDepth = s6ConcretePin_blake3Slope63.maxExpandDepth" ||
      hasSubstr norm "maxExpandDepth = Translate.s6PureVerifyCertManifest.maxExpandDepth"
    if !expOk then
      errs := errs ++ [
        s!"ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63: expected `maxExpandDepth = {pin.maxExpandDepth}`"]

  return errs

/-- Validate all 23 `tools/ixvm-c.pin.json` fields plus `s6ReferenceVkDigest` and
`s6ReferencePinJsonDigest` pinned in `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/NonVacuityWitnesses.lean`. -/
def checkNonVacuityPinnedConstants (pin : LivePinJson) (keys : FormalKeysSummary)
    (nonVacuityText : String) : List String := Id.run do
  let mut errs : List String := []
  let noComments := stripLeanCommentsOnly nonVacuityText

  match extractDefRhs noComments "s6ReferenceVkDigest" with
  | none =>
    errs := errs ++ ["NonVacuityWitnesses.lean: missing `def s6ReferenceVkDigest`"]
  | some vkRhs =>
    match parseLeanStringLit vkRhs with
    | .ok actual =>
      if actual != keys.ixvmCVk then
        errs := errs ++ [
          s!"NonVacuityWitnesses.s6ReferenceVkDigest = \"{actual}\" != formal-aiur.keys ixvm-c VK \"{keys.ixvmCVk}\""]
      if actual == keys.ixvmVk then
        errs := errs ++ [
          s!"NonVacuityWitnesses.s6ReferenceVkDigest uses handwritten ixvm VK \"{keys.ixvmVk}\""]
    | .error e =>
      errs := errs ++ [s!"NonVacuityWitnesses.s6ReferenceVkDigest: {e}"]

  match extractDefRhs noComments "s6ReferencePinJsonDigest" with
  | none =>
    errs := errs ++ ["NonVacuityWitnesses.lean: missing `def s6ReferencePinJsonDigest`"]
  | some pinRhs =>
    match parseLeanStringLit pinRhs with
    | .ok actual =>
      if actual != keys.ixvmCPinDigest then
        errs := errs ++ [
          s!"NonVacuityWitnesses.s6ReferencePinJsonDigest = \"{actual}\" != formal-aiur.keys ixvm-c-pin \"{keys.ixvmCPinDigest}\""]
    | .error e =>
      errs := errs ++ [s!"NonVacuityWitnesses.s6ReferencePinJsonDigest: {e}"]

  if let some hwRhs := extractDefRhs noComments "handwrittenIxvmVkDigest" then
    match parseLeanStringLit hwRhs with
    | .ok actual =>
      if actual != keys.ixvmVk then
        errs := errs ++ [
          s!"NonVacuityWitnesses.handwrittenIxvmVkDigest = \"{actual}\" != formal-aiur.keys handwritten ixvm VK \"{keys.ixvmVk}\""]
      if actual == keys.ixvmCVk then
        errs := errs ++ [
          s!"NonVacuityWitnesses.handwrittenIxvmVkDigest equals compiled ixvm-c VK \"{keys.ixvmCVk}\""]
    | .error e =>
      errs := errs ++ [s!"NonVacuityWitnesses.handwrittenIxvmVkDigest: {e}"]

  match extractTopLevelDecl noComments "def" "liveIxvmCPinConstants" with
  | none =>
    errs := errs ++ ["NonVacuityWitnesses.lean: missing `def liveIxvmCPinConstants`"]
  | some blk =>
    match parseRecordFields blk with
    | .error e =>
      errs := errs ++ [s!"NonVacuityWitnesses.lean: cannot parse liveIxvmCPinConstants: {e}"]
    | .ok f =>
      let ctx := "NonVacuityWitnesses.liveIxvmCPinConstants"
      errs := errs ++ checkStrField ctx f "rootAddress" pin.rootAddress
      errs := errs ++ checkStrField ctx f "closureBlake3" pin.closureBlake3
      errs := errs ++ checkOptStrField ctx f "equationsBlake3" pin.equationsBlake3
      errs := errs ++ checkStrField ctx f "programBlake3" pin.programBlake3
      errs := errs ++ checkStrField ctx f "packageBlake3" pin.packageBlake3
      errs := errs ++ checkBoolField ctx f "inlineFuse" pin.inlineFuse
      errs := errs ++ checkBoolField ctx f "constFold" pin.constFold
      errs := errs ++ checkBoolField ctx f "byteListElim" pin.byteListElim
      errs := errs ++ checkBoolField ctx f "paramsStreamEntry" pin.paramsStreamEntry
      errs := errs ++ (checkFirstPresentBool ctx f ["vectorized", "vectorized?"] pin.vectorized).2
      errs := errs ++ (checkFirstPresentNat ctx f ["vectorizedCount", "vectorizedCount?"] pin.vectorizedCount).2
      errs := errs ++ checkNatField ctx f "u32D" pin.u32D
      errs := errs ++ checkNatField ctx f "inlinedFnCount" pin.inlinedFnCount
      errs := errs ++ checkNatField ctx f "maxExpandDepth" pin.maxExpandDepth
      errs := errs ++ checkNatField ctx f "rowCap" pin.rowCap
      errs := errs ++ checkNatField ctx f "fuelEraseMin" pin.fuelEraseMin
      errs := errs ++ checkNatField ctx f "bindSlope" pin.bindSlope
      errs := errs ++ checkNatField ctx f "bindSlack" pin.bindSlack
      errs := errs ++ checkNatField ctx f "ptrSlope" pin.ptrSlope
      errs := errs ++ checkNatField ctx f "ptrSlack" pin.ptrSlack
      errs := errs ++ checkNatField ctx f "romDepthPerRow" pin.romDepthPerRow
      errs := errs ++ checkNatField ctx f "romDepth" pin.romDepth
      errs := errs ++ checkNatField ctx f "certifiedBindingsAllowlistCount" pin.certifiedBindingsAllowlistCount
      errs := errs ++ checkStrField ctx f "certifiedBindingsAllowlistBlake3" pin.certifiedBindingsAllowlistBlake3
      errs := errs ++ checkOptStrField ctx f "vkBlake3?" none
      if let some pb := pin.programBytes? then
        errs := errs ++ (checkFirstPresentNat ctx f ["programBytes", "programBytes?"] pb).2
      if let some pkb := pin.packageBytes? then
        errs := errs ++ (checkFirstPresentNat ctx f ["packageBytes", "packageBytes?"] pkb).2

  return errs

/-! ## Section 5: Structural Anti-Regression Checks (`Nonempty`, Axiom Fences, F48, F54, F56) -/

/-- Extract every `` ``Name `` root listed inside `def roots : Array Lean.Name := #[ ... ]`. -/
def extractManifestRoots (manifestText : String) : Array String := Id.run do
  let stripped := stripLeanCommentsAndStrings manifestText
  let mut inRoots := false
  let mut out : Array String := #[]
  for rawLine in stripped.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if !inRoots then
      if line.startsWith "def roots" then
        inRoots := true
    else
      if line == "]" then
        break
      for tok in splitWhitespace line do
        match tok.toList with
        | '`' :: '`' :: cs =>
          let cleaned := cs.takeWhile fun c => c != ',' && c != ']'
          if !cleaned.isEmpty then
            out := out.push (String.ofList cleaned)
        | _ => pure ()
  return out

/-- Map a fully-qualified closure-manifest root name to its headline capstone family namespace. -/
def familyOfRoot (root : String) : String :=
  if root.startsWith "Refine.Outer." then
    "Refine.Outer"
  else
    let parts := root.splitOn "."
    if parts.length ≤ 1 then root
    else ".".intercalate parts.dropLast

def shortNameOfRoot (root : String) : String :=
  (root.splitOn ".").getLastD root

/-- Parsed top-level `theorem` declaration from comment-and-string-stripped Lean source. -/
structure ParsedTheorem where
  name : String
  signature : String
  fullBlock : String
  hasNonempty : Bool
  isPrivate : Bool
  deriving BEq, Repr

/-- Extract all top-level `theorem` declarations from `strippedText` (comments & strings stripped). -/
def extractTopLevelTheorems (strippedText : String) : Array ParsedTheorem := Id.run do
  let lines := (strippedText.splitOn "\n").toArray
  let mut out : Array ParsedTheorem := #[]
  let mut i := 0
  while i < lines.size do
    let line := lines[i]!
    if !line.startsWith " " && !line.startsWith "\t" then
      let toks := splitWhitespace line
      let thmInfo? : Option (String × Bool) :=
        if toks.size ≥ 2 && toks[0]! == "theorem" then some (toks[1]!, false)
        else if toks.size ≥ 3 && toks[0]! == "protected" && toks[1]! == "theorem" then
          some (toks[2]!, false)
        else if toks.size ≥ 3 && toks[0]! == "private" && toks[1]! == "theorem" then
          some (toks[2]!, true)
        else none
      if let some (rawName, isPrivate) := thmInfo? then
        -- Strip any trailing `:` or `{` or `(` glued to the name.
        let name := String.ofList (rawName.toList.takeWhile fun c =>
          c.isAlphanum || c == '_' || c == '.' || c == '\'')
        let mut block : Array String := #[line]
        let mut j := i + 1
        while j < lines.size do
          if isTopLevelDeclStart lines[j]! then
            break
          block := block.push lines[j]!
          j := j + 1
        let fullBlock := "\n".intercalate block.toList
        let sig := (fullBlock.splitOn ":=").headD fullBlock
        let sigTokens := extractIdentTokens sig
        let hasNonempty := sigTokens.any fun t => t == "Nonempty" || t.endsWith ".Nonempty"
        out := out.push { name, signature := sig, fullBlock, hasNonempty, isPrivate }
        i := j
        continue
    i := i + 1
  return out

/-- Parse `#guard_msgs ... in #print axioms <name>` fences from raw `NonVacuityWitnesses.lean`
source, validating every preceding doc-comment's axiom list is strictly `⊆ allowedStandardAxioms`,
and rejecting any unguarded `#print axioms`. Returns `(fencedNames, errors)`. -/
def checkAxiomFences (label rawText : String) : Array String × List String := Id.run do
  let mut errs : List String := []
  let mut fenced : Array String := #[]
  let lines := (rawText.splitOn "\n").toArray

  -- Helper: collect the doc-comment block `/-- ... -/` immediately preceding line `idx`.
  let precedingDocComment (idx : Nat) : Option String := Id.run do
    let mut k : Int := idx - 1
    while k ≥ 0 do
      let t := lines[k.toNat]!.trimAscii.toString
      if t.isEmpty then
        k := k - 1
      else if t.endsWith "-/" then
        let mut startK := k
        while startK ≥ 0 do
          let s := lines[startK.toNat]!.trimAscii.toString
          if s.startsWith "/--" then
            let mut slice : Array String := #[]
            for m in [startK.toNat : k.toNat + 1] do
              slice := slice.push lines[m]!
            return some ("\n".intercalate slice.toList)
          startK := startK - 1
        return none
      else
        return none
    return none

  let checkDocAxioms (thmName doc : String) : List String := Id.run do
    let norm := normalizeSpaces doc
    if hasSubstr norm "does not depend on any axioms" then
      return []
    let parts := norm.splitOn "depends on axioms:"
    if parts.length < 2 then
      return [s!"{label}: #guard_msgs fence for '{thmName}' missing 'depends on axioms:' / 'does not depend on any axioms'"]
    let after := parts.getLastD ""
    let bParts := after.splitOn "["
    if bParts.length < 2 then
      return [s!"{label}: #guard_msgs fence for '{thmName}' missing axiom list '[...]'"]
    let inside := ((bParts.tail.headD "").splitOn "]").headD ""
    let mut axErrs : List String := []
    for rawAx in inside.splitOn "," do
      let ax := rawAx.trimAscii.toString
      if ax.isEmpty then continue
      if !allowedStandardAxioms.contains ax then
        axErrs := axErrs ++ [
          s!"{label}: #guard_msgs fence for '{thmName}' contains disallowed axiom '{ax}' (allowed: {allowedStandardAxioms})"]
    return axErrs

  let mut i := 0
  while i < lines.size do
    let line := lines[i]!.trimAscii.toString
    if line.startsWith "#guard_msgs" then
      let doc? := precedingDocComment i
      -- Find `#print axioms <name>` on the same line or the next non-empty line.
      let mut checkLine := line
      let mut nextIdx := i + 1
      if !hasSubstr checkLine "#print axioms" && nextIdx < lines.size then
        while nextIdx < lines.size && lines[nextIdx]!.trimAscii.toString.isEmpty do
          nextIdx := nextIdx + 1
        if nextIdx < lines.size then
          checkLine := lines[nextIdx]!.trimAscii.toString
      let parts := checkLine.splitOn "#print axioms"
      if parts.length ≥ 2 then
        let targetToks := splitWhitespace (parts.getLastD "")
        if let some thmName := targetToks[0]? then
          fenced := fenced.push thmName
          match doc? with
          | none =>
            errs := errs ++ [s!"{label}: `#guard_msgs in #print axioms {thmName}` missing expected-output doc comment"]
          | some doc =>
            errs := errs ++ checkDocAxioms thmName doc
        i := if checkLine == line then i + 1 else nextIdx + 1
        continue
    else if line.startsWith "#print axioms" then
      errs := errs ++ [s!"{label}: unguarded `{line}` (must be fenced with `#guard_msgs`)"]
    i := i + 1

  return (fenced, errs)

/-- Detect syntactic placeholder-theater bindings (`let _ := @Thm`, `let _ : _ := @Thm`,
`have _ := @Thm`, or any discarded `let _` / `have _` binding) in comment-and-string-stripped
Lean source. Fails closed so non-vacuity witnesses cannot rely on uninstantiated theorem references. -/
def checkNoPlaceholderTheater (label stripped : String) : List String := Id.run do
  let mut errs : List String := []
  let norm := normalizeSpaces stripped
  if hasSubstr norm "let _ :=" then
    errs := errs ++ [
      s!"{label}: forbidden placeholder theater `let _ :=` found (use genuine premise-instantiating witnesses)"]
  if hasSubstr norm "let _ : " then
    errs := errs ++ [
      s!"{label}: forbidden placeholder theater `let _ : ...` found (use genuine premise-instantiating witnesses)"]
  if hasSubstr norm "have _ :=" then
    errs := errs ++ [
      s!"{label}: forbidden placeholder theater `have _ :=` found (use genuine premise-instantiating witnesses)"]
  if hasSubstr norm "have _ : " then
    errs := errs ++ [
      s!"{label}: forbidden placeholder theater `have _ : ...` found (use genuine premise-instantiating witnesses)"]
  if hasSubstr norm "Nonempty (∀" || hasSubstr norm "Nonempty ( ∀" ||
     hasSubstr norm "Nonempty (forall" || hasSubstr norm "Nonempty ( forall" then
    errs := errs ++ [
      s!"{label}: forbidden universal-implication wrapper `Nonempty (∀ ...)` found (use genuine premise-inhabiting witnesses)"]
  let toks := splitWhitespace norm
  for i in [:toks.size] do
    let t := toks[i]!
    if t == "let" || t == "have" then
      if let some nm := toks[i + 1]? then
        if nm.startsWith "_" && nm != "_" then
          if toks[i + 2]? == some ":=" && (toks[i + 3]?.map (·.startsWith "@") |>.getD false) then
            errs := errs ++ [
              s!"{label}: forbidden placeholder theater `{t} {nm} := @...` found"]
  return errs

/-- Validate `NonVacuityWitnesses.lean` hygiene, `Nonempty` inhabitation coverage of every
headline capstone family in `CompiledIxVMClosureManifest.lean`, `#guard_msgs in #print axioms`
fences, and bidirectional manifest registration. -/
def checkNonVacuityCoverageAndHygiene (nonVacuityText closureManifestText : String) :
    List String := Id.run do
  let mut errs : List String := []
  if nonVacuityText.trimAscii.toString.isEmpty then
    return ["NonVacuityWitnesses.lean: file is missing or empty"]

  let stripped := stripLeanCommentsAndStrings nonVacuityText
  let idToks := extractIdentTokens stripped
  let forbiddenTokens : List String := [
    "sorry", "admit", "axiom", "native_decide", "bv_decide",
    "unsafe", "implemented_by", "sorryAx", "debug.skipKernelTC"
  ]
  for tok in idToks do
    if forbiddenTokens.contains tok then
      errs := errs ++ [s!"NonVacuityWitnesses.lean: forbidden token '{tok}' found outside comments"]
  if hasSubstr stripped "debug.skipKernelTC" then
    errs := errs ++ ["NonVacuityWitnesses.lean: forbidden 'debug.skipKernelTC' found"]
  errs := errs ++ checkNoPlaceholderTheater "NonVacuityWitnesses.lean" stripped

  let theorems := extractTopLevelTheorems stripped
  let nonemptyTheorems := theorems.filter fun t => t.hasNonempty && !t.isPrivate
  if nonemptyTheorems.isEmpty then
    errs := errs ++ ["NonVacuityWitnesses.lean: no top-level `Nonempty` inhabitation witness theorems found"]

  -- Check `#guard_msgs in #print axioms` fences
  let (fencedNames, fenceErrs) := checkAxiomFences "NonVacuityWitnesses.lean" nonVacuityText
  errs := errs ++ fenceErrs
  let mut fencedSet : Std.HashSet String := {}
  for fn in fencedNames do
    fencedSet := fencedSet.insert fn
  for thm in nonemptyTheorems do
    let shortFenced := fencedSet.contains thm.name
    let fullFenced := fencedSet.contains s!"Refine.EndToEnd.NonVacuityWitnesses.{thm.name}"
    if !shortFenced && !fullFenced then
      errs := errs ++ [
        s!"NonVacuityWitnesses.lean: witness theorem '{thm.name}' lacks a `#guard_msgs in #print axioms` fence"]

  -- Parse `CompiledIxVMClosureManifest.lean` roots
  let manifestRoots := extractManifestRoots closureManifestText
  if manifestRoots.isEmpty then
    return errs ++ ["CompiledIxVMClosureManifest.lean: no roots found in `def roots`"]

  let witnessPfx := "Refine.EndToEnd.NonVacuityWitnesses."
  let witnessRoots := manifestRoots.filter (·.startsWith witnessPfx)
  let capstoneRoots := manifestRoots.filter (!·.startsWith witnessPfx)

  if witnessRoots.isEmpty then
    errs := errs ++ [
      "CompiledIxVMClosureManifest.lean: no `Refine.EndToEnd.NonVacuityWitnesses.*` witness roots registered in `def roots`"]

  let mut witnessRootSet : Std.HashSet String := {}
  for wr in witnessRoots do
    witnessRootSet := witnessRootSet.insert wr
  let mut declaredThmSet : Std.HashSet String := {}
  for thm in theorems do
    declaredThmSet := declaredThmSet.insert thm.name

  -- Every `Nonempty` witness theorem must be registered in `CompiledIxVMClosureManifest.lean`
  for thm in nonemptyTheorems do
    let fullName := s!"{witnessPfx}{thm.name}"
    if !witnessRootSet.contains fullName then
      errs := errs ++ [
        s!"CompiledIxVMClosureManifest.lean: Nonempty witness theorem `{fullName}` is not registered in `def roots`"]

  -- Every `Refine.EndToEnd.NonVacuityWitnesses.*` root in manifest must exist in `NonVacuityWitnesses.lean`
  for wr in witnessRoots do
    let short := (wr.drop witnessPfx.length).toString
    if !declaredThmSet.contains short then
      errs := errs ++ [
        s!"CompiledIxVMClosureManifest.lean: registered witness root `{wr}` not declared as a theorem in NonVacuityWitnesses.lean"]

  -- Group capstone roots by family and verify every family has at least one `Nonempty` witness theorem
  let mut familyRoots : Std.HashMap String (Array String) := {}
  let mut familyOrder : Array String := #[]
  for r in capstoneRoots do
    let fam := familyOfRoot r
    if !familyRoots.contains fam then
      familyOrder := familyOrder.push fam
    familyRoots := familyRoots.insert fam ((familyRoots.getD fam #[]).push r)

  for fam in familyOrder do
    let rs := familyRoots.getD fam #[]
    let covered := nonemptyTheorems.any fun thm =>
      let code := thm.fullBlock
      let codeToks := extractIdentTokens code
      hasSubstr code (fam ++ ".") ||
      rs.any fun r =>
        let short := shortNameOfRoot r
        codeToks.contains r || (short.length ≥ 12 && codeToks.contains short)
    if !covered then
      let sample := rs[0]?.getD fam
      errs := errs ++ [
        s!"NonVacuityWitnesses.lean: missing `Nonempty` inhabitation witness for manifest family `{fam}` (e.g. `{sample}`)"]

  return errs

private def hasOrFalsePattern (normCode : String) : Bool :=
  hasSubstr normCode "∨ False" ||
  hasSubstr normCode "False ∨" ||
  hasSubstr normCode "∨ (False)" ||
  hasSubstr normCode "(False) ∨" ||
  hasSubstr normCode "\\/ False" ||
  hasSubstr normCode "False \\/"

/-- Anti-F48 check: zero `∨ False` disjunct in `PcdDynamicLinkVSetFails`,
`PcdLinkedCheckEnvVSetFails`, `PcdFibDlcVSetFails`, `FrontendPcdFibDlcVSetFails`,
`CompiledIxVMOuterExtract.lean`, and `NonVacuityWitnesses.lean`. -/
def checkAntiF48 (aggrE2EText dlcWitnessText outerExtractText nonVacuityText : String) :
    List String := Id.run do
  let mut errs : List String := []
  let targets : Array (String × String × String) := #[
    ("CompiledIxVMAggrE2E.lean", aggrE2EText, "PcdDynamicLinkVSetFails"),
    ("CompiledIxVMAggrE2E.lean", aggrE2EText, "PcdLinkedCheckEnvVSetFails"),
    ("CompiledIxVMDlcWitness.lean", dlcWitnessText, "PcdFibDlcVSetFails"),
    ("CompiledIxVMDlcWitness.lean", dlcWitnessText, "FrontendPcdFibDlcVSetFails")
  ]
  for (fileLabel, src, defName) in targets do
    let stripped := stripLeanCommentsAndStrings src
    match extractTopLevelDecl stripped "def" defName with
    | none =>
      errs := errs ++ [s!"anti-F48: missing `def {defName}` in {fileLabel}"]
    | some blk =>
      if hasOrFalsePattern (normalizeSpaces blk) then
        errs := errs ++ [s!"anti-F48: forbidden `∨ False` found in `{defName}` ({fileLabel})"]
  for (fileLabel, src) in #[
      ("CompiledIxVMOuterExtract.lean", outerExtractText),
      ("NonVacuityWitnesses.lean", nonVacuityText)] do
    let stripped := stripLeanCommentsAndStrings src
    if hasOrFalsePattern (normalizeSpaces stripped) then
      errs := errs ++ [s!"anti-F48: forbidden `∨ False` found in {fileLabel}"]
  return errs

/-- Check that every `hBindFids* : ...` binder in `src` (comments & strings stripped) uses a
subset relation rather than 23-element equality (`bindings23.map Prod.fst = l.boundFunIds`). -/
def checkAntiF56File (fileLabel src : String) : List String := Id.run do
  let mut errs : List String := []
  let stripped := stripLeanCommentsAndStrings src
  let norm := normalizeSpaces stripped
  if hasSubstr norm "bindings23.map Prod.fst =" ||
     hasSubstr norm "bindings23.map Prod.fst = l.boundFunIds" ||
     hasSubstr norm "l.boundFunIds = c23.bindings23.map Prod.fst" then
    errs := errs ++ [
      s!"anti-F56 ({fileLabel}): forbidden 23-element equality `bindings23.map Prod.fst = l.boundFunIds` (must use subset)"]
  -- Inspect every `(hBindFids... : ...)` binder explicitly (covers hBindFids, hBindFidsV, etc.)
  let parts := norm.splitOn "(hBindFids"
  for seg in parts.tail do
    let binder := (seg.splitOn ")").headD seg
    if hasSubstr binder ":" && hasSubstr binder "bindings23" && hasSubstr binder "=" &&
       !hasSubstr binder "⊆" && !hasSubstr binder "Subset" && !hasSubstr binder "∈" then
      errs := errs ++ [
        s!"anti-F56 ({fileLabel}): `(hBindFids{binder})` uses equality instead of subset"]
  return errs

/-- Anti-F54/F56 check: zero `hPtrZero` requirement on live `ixvm-c` witness; `hBindFids` uses
subset rather than 23-element equality across H3 files. -/
def checkAntiF54F56 (sq8ConcreteWitnessText nonVacuityText aggrE2EText dlcWitnessText
    outerExtractText : String) (extraH3Files : Array (String × String) := #[]) : List String := Id.run do
  let mut errs : List String := []

  -- Anti-F54 on live `ixvm-c` witness in ConcreteArtifactWitness.lean
  let sq8Stripped := stripLeanCommentsAndStrings sq8ConcreteWitnessText
  let liveThmNames := #[
    "h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63",
    "h10_ixvmC_check_no_False_collisionOnly_VSet_s6Live",
    "h10_ixvmC_sound_s6Slope63",
    "h10_ixvmC_sound_s6Live"
  ]
  for thmName in liveThmNames do
    if let some blk := extractTopLevelDecl sq8Stripped "theorem" thmName then
      let sig := (blk.splitOn ":=").headD blk
      let normSig := normalizeSpaces sig
      let toks := extractIdentTokens sig
      if toks.contains "hPtrZero" then
        errs := errs ++ [
          s!"anti-F54 (ConcreteArtifactWitness.{thmName}): forbidden `hPtrZero` requirement on live ixvm-c witness"]
      if hasSubstr normSig "activePtrEqSlope" && hasSubstr normSig "= 0" then
        errs := errs ++ [
          s!"anti-F54 (ConcreteArtifactWitness.{thmName}): forbidden `activePtrEqSlope ... = 0` requirement on live ixvm-c witness"]

  -- Anti-F54 on NonVacuityWitnesses.lean (zero `hPtrZero` requirement anywhere)
  let nvStripped := stripLeanCommentsAndStrings nonVacuityText
  let nvToks := extractIdentTokens nvStripped
  if nvToks.contains "hPtrZero" then
    errs := errs ++ [
      "anti-F54 (NonVacuityWitnesses.lean): forbidden `hPtrZero` requirement on live ixvm-c witness"]

  -- Anti-F56 across ConcreteArtifactWitness, NonVacuityWitnesses, AggrE2E, DlcWitness, OuterExtract, & extra H3 files
  let f56Targets : Array (String × String) := #[
    ("ConcreteArtifactWitness.lean", sq8ConcreteWitnessText),
    ("NonVacuityWitnesses.lean", nonVacuityText),
    ("CompiledIxVMAggrE2E.lean", aggrE2EText),
    ("CompiledIxVMDlcWitness.lean", dlcWitnessText),
    ("CompiledIxVMOuterExtract.lean", outerExtractText)
  ] ++ extraH3Files
  for (lbl, txt) in f56Targets do
    errs := errs ++ checkAntiF56File lbl txt

  return errs

/-! ## Section 6: Unified Pure Snapshot Validator -/

structure RepoSnapshot where
  pinJsonRaw : ByteArray
  pinJsonText : String
  allowlistRaw : ByteArray
  allowlistText : String
  formalKeysText : String
  pureVerifyBridgeText : String
  sq8ConcreteWitnessText : String
  nonVacuityWitnessesText : String
  closureManifestText : String
  aggrE2EText : String
  dlcWitnessText : String
  outerExtractText : String
  extraH3Files : Array (String × String) := #[]

def validateSnapshot (snap : RepoSnapshot) : List String := Id.run do
  let mut errs : List String := []
  let pin? := parseLivePinJson snap.pinJsonText
  let keys? := parseFormalKeys snap.formalKeysText

  match pin? with
  | .error e => errs := errs ++ [e]
  | .ok pin =>
    errs := errs ++ checkAllowlist pin snap.allowlistRaw snap.allowlistText
    match keys? with
    | .error ke => errs := errs ++ [ke]
    | .ok keys =>
      errs := errs ++ checkFormalKeysAgainstPin pin snap.pinJsonRaw keys
      errs := errs ++ checkBridgeAndWitnessPins pin keys
        snap.pureVerifyBridgeText snap.sq8ConcreteWitnessText
      errs := errs ++ checkNonVacuityPinnedConstants pin keys snap.nonVacuityWitnessesText

  if let .error ke := keys? then
    if pin?.toOption.isNone then
      errs := errs ++ [ke]

  errs := errs ++ checkNonVacuityCoverageAndHygiene
    snap.nonVacuityWitnessesText snap.closureManifestText
  errs := errs ++ checkAntiF48
    snap.aggrE2EText snap.dlcWitnessText snap.outerExtractText snap.nonVacuityWitnessesText
  errs := errs ++ checkAntiF54F56
    snap.sq8ConcreteWitnessText snap.nonVacuityWitnessesText
    snap.aggrE2EText snap.dlcWitnessText snap.outerExtractText snap.extraH3Files
  return errs

/-! ## Section 7: Isolated In-Memory Self-Tests (Positive + 23 Negative Tamper Controls) -/

private def syntheticAllowlistJson (count : Nat) (includeBlake3Hash : Bool) : String := Id.run do
  let mut entries : Array String := #[]
  for i in [:count] do
    let hexTail := String.ofList (Nat.toDigits 16 (0x1000 + i))
    let addr := String.ofList (List.replicate (128 - hexTail.length) 'a') ++ hexTail
    let intr :=
      if includeBlake3Hash && i + 1 == count then "blake3.hash"
      else s!"ixvm.prim.synth_{i}"
    let lname := s!"Ix.Kernel.synth{i}"
    entries := entries.push
      s!"    \{\"address\": \"{addr}\", \"intrinsic\": \"{intr}\", \"lean_name\": \"{lname}\"}"
  let body := ",\n".intercalate entries.toList
  return s!"\{\n  \"format\": \"ixcc-aiur-certified-bindings/1\",\n  \"bindings\": [\n{body}\n  ]\n}\n"

private def syntheticRootAddr128 : String :=
  "e13b834462e6b672f3f509e8ccd57a615a147d3797120737f413762b74bf57ade13b834462e6b672f3f509e8ccd57a615a147d3797120737f413762b74bf57ad"

private def syntheticPinJson (allowlistDigest : String) (allowlistCount : Nat := 29)
    (pkgDigest : String := "034f939251ffd8c08b9b9e4f3c1eca7fe318eb851ec3ab7e0979538c533bb6ce")
    (inlinedFnCount : Nat := 2696) (romDepth : Nat := 51495627086888960)
    (vkFieldJson : String := "null") (inlineFuse : Bool := true) (u32D : Nat := 16)
    (byteListElim : Bool := true) (paramsStreamEntry : Bool := true)
    (vectorized : Bool := true) (vectorizedCount : Nat := 41)
    (rootAddr : String := syntheticRootAddr128) : String :=
  "{" ++
  s!"\"vk_blake3\": {vkFieldJson}, " ++
  s!"\"vectorized_count\": {vectorizedCount}, \"vectorized\": {vectorized}, \"u32_d\": {u32D}, " ++
  "\"static_hfuel_ok\": true, \"shape_ok\": false, \"shape_canon_ok\": false, " ++
  "\"row_cap\": 549755813888, " ++
  "\"roots\": [\"IxCCAiur.IxVM.verify\"], " ++
  s!"\"root_address\": \"{rootAddr}\", " ++
  "\"rom_depth_per_row\": 93670, " ++
  s!"\"rom_depth\": {romDepth}, " ++
  "\"ptr_slope\": 1, \"ptr_slack\": 45, " ++
  "\"program_bytes\": 10797924, " ++
  "\"program_blake3\": \"22ed4d9592e9e61705d959838201f691316e2215e8e127d58ba7845379e4c52e\", " ++
  s!"\"params_stream_entry\": {paramsStreamEntry}, \"params_entry\": true, " ++
  "\"package_bytes\": 29474837, " ++
  s!"\"package_blake3\": \"{pkgDigest}\", " ++
  "\"max_expand_depth\": 5, " ++
  s!"\"inlined_fn_count\": {inlinedFnCount}, " ++
  s!"\"inline_fuse\": {inlineFuse}, \"fuel_erase_min\": 4611686018427387903, " ++
  "\"format\": \"ixcc-aiur-pin/1\", \"export\": 0, \"entry_index\": 0, " ++
  "\"equations_blake3\": null, " ++
  "\"entry\": \"IxVM::verify_claim\", \"const_fold\": true, " ++
  "\"closure_blake3\": \"5160a14ae640738f6cf93b641fbd5e86b09d1e9217518ef9c1aba32eb63d5ae9\", " ++
  "\"chosen_max_degree\": 5, \"certified_build\": true, " ++
  s!"\"certified_bindings_allowlist_count\": {allowlistCount}, " ++
  s!"\"certified_bindings_allowlist_blake3\": \"{allowlistDigest}\", " ++
  s!"\"certified_artifact\": true, \"byte_list_elim\": {byteListElim}, " ++
  "\"bind_slope\": 63, \"bind_slack\": 256, \"artifact_format_version\": 2, \"args\": []}"

private def mkCleanSyntheticSnapshot : RepoSnapshot :=
  let alText := syntheticAllowlistJson 29 false
  let alRaw := alText.toUTF8
  let alDigest := b2m16Hex alRaw
  let pinText := syntheticPinJson alDigest
  let pinRaw := pinText.toUTF8
  let pinDigest := blake3Hex pinRaw
  let pkgHex := "034f939251ffd8c08b9b9e4f3c1eca7fe318eb851ec3ab7e0979538c533bb6ce"
  let vkC := "cd52be61b76a1955dcc6e76d3700e29b8a8aa7f8a9fe80608f2f3e998e41d10b"
  let vkA := "81c00ddc4120f8fd6ae4fd3a5f46d23f64d6fefcb448e83493cb35f5d7478ef5"
  let keysText :=
    "parameters log_blowup 2 num_queries 128\n" ++
    s!"ixvm-a 9820ebe1ae23fa531f920cf4b97e0df2589687c86e64e554fe37bd6e77cb39df {vkA} 0\n" ++
    s!"ixvm-c {pkgHex} {vkC} 0\n" ++
    s!"ixvm-c-pin {pinDigest}\n"
  let bridgeText :=
    "def s6PureVerifyCertManifest : PinnedArtifactManifest := {\n" ++
    "  entry := \"IxVM::verify_claim\"\n" ++
    "  roots := [\"IxCCAiur.IxVM.verify\"]\n" ++
    s!"  rootAddrHex := some \"{syntheticRootAddr128}\"\n" ++
    "  closureDigestHex := \"5160a14ae640738f6cf93b641fbd5e86b09d1e9217518ef9c1aba32eb63d5ae9\"\n" ++
    "  equationsDigestHex := none\n" ++
    "  programDigestHex := \"22ed4d9592e9e61705d959838201f691316e2215e8e127d58ba7845379e4c52e\"\n" ++
    s!"  packageDigestHex := \"{pkgHex}\"\n" ++
    "  chosenMaxDegree := 5\n" ++
    "  inlinedFnCount := 2696\n" ++
    "  maxExpandDepth := 5\n" ++
    "  fuelEraseMin := 4611686018427387903\n" ++
    "  certifiedBuild := true\n" ++
    "  certifiedArtifact := true\n" ++
    "  constFold := true\n" ++
    "  paramsEntry := true\n" ++
    "  inlineFuse := true\n" ++
    "  rowCap? := some (2 ^ 39)\n" ++
    "  bindSlope? := some 63\n" ++
    "  bindSlack? := some 256\n" ++
    "  staticHfuelOk? := some true\n" ++
    "  ptrSlope? := some 1\n" ++
    "  ptrSlack? := some 45\n" ++
    "  romDepth? := some 51495627086888960\n" ++
    "  romDepthPerRow? := some 93670\n" ++
    "  u32D? := some 16\n" ++
    "  certifiedBindingsAllowlistCount? := some 29\n" ++
    s!"  certifiedBindingsAllowlistDigestHex? := some \"{alDigest}\"\n" ++
    "  programBytes? := some 10797924\n" ++
    "  packageBytes? := some 29474837\n" ++
    "  vectorized? := some true\n" ++
    "  vkDigestHex? := none\n" ++
    "}\n"
  let sq8Text :=
    s!"def s6ReferenceVkDigest : String :=\n  \"{vkC}\"\n\n" ++
    s!"def s6ReferencePinJsonDigest : String :=\n  \"{pinDigest}\"\n\n" ++
    "def s6ConcretePin_blake3Slope63 : ConcreteIxvmArtifactPin :=\n" ++
    "  ConcreteIxvmArtifactPin.ofPinnedManifest Translate.s6PureVerifyCertManifest\n" ++
    "    s6ReferenceVkDigest s6ReferencePinJsonDigest\n" ++
    "    (entryIndex := 0) (bindSlope := 63) (bindSlack := 256) (rowCap := 2 ^ 39)\n" ++
    "    (ptrSlope := 1) (ptrSlack := 45) (romDepth := 51495627086888960)\n" ++
    "    (u32D := 16) (inlineFuse := true) (constFold := true)\n" ++
    "    (vectorized := true) (vectorizedCount := 41)\n" ++
    "    (romDepthPerRow? := some 93670)\n\n" ++
    "theorem h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63\n" ++
    "    (hFnCount : c.circuit.inlined.program.functions.length = 2696)\n" ++
    "    (hExpand : c.circuit.inlined.maxExpandDepth = 5)\n" ++
    "    (hBindFids : l.boundFunIds ⊆ c23.bindings23.map Prod.fst) : True := trivial\n"
  let nvText :=
    s!"def s6ReferenceVkDigest : String := \"{vkC}\"\n\n" ++
    s!"def s6ReferencePinJsonDigest : String := \"{pinDigest}\"\n\n" ++
    s!"def handwrittenIxvmVkDigest : String := \"{vkA}\"\n\n" ++
    "def liveIxvmCPinConstants : LiveIxvmCPinConstants := {\n" ++
    s!"  rootAddress := \"{syntheticRootAddr128}\"\n" ++
    "  closureBlake3 := \"5160a14ae640738f6cf93b641fbd5e86b09d1e9217518ef9c1aba32eb63d5ae9\"\n" ++
    "  equationsBlake3 := none\n" ++
    "  programBlake3 := \"22ed4d9592e9e61705d959838201f691316e2215e8e127d58ba7845379e4c52e\"\n" ++
    s!"  packageBlake3 := \"{pkgHex}\"\n" ++
    "  inlineFuse := true\n" ++
    "  constFold := true\n" ++
    "  byteListElim := true\n" ++
    "  paramsStreamEntry := true\n" ++
    "  vectorized := true\n" ++
    "  vectorizedCount := 41\n" ++
    "  u32D := 16\n" ++
    "  inlinedFnCount := 2696\n" ++
    "  maxExpandDepth := 5\n" ++
    "  rowCap := 549755813888\n" ++
    "  fuelEraseMin := 4611686018427387903\n" ++
    "  bindSlope := 63\n" ++
    "  bindSlack := 256\n" ++
    "  ptrSlope := 1\n" ++
    "  ptrSlack := 45\n" ++
    "  romDepthPerRow := 93670\n" ++
    "  romDepth := 51495627086888960\n" ++
    "  programBytes := 10797924\n" ++
    "  packageBytes := 29474837\n" ++
    "  certifiedBindingsAllowlistCount := 29\n" ++
    s!"  certifiedBindingsAllowlistBlake3 := \"{alDigest}\"\n" ++
    "  vkBlake3? := none\n" ++
    "}\n\n" ++
    "theorem witness_compiledIxVM128_nonempty : Nonempty (Refine.EndToEnd.CompiledIxVM128.BudgetOk) :=\n" ++
    "  ⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩\n\n" ++
    "theorem witness_aggrE2E_nonempty : Nonempty (Refine.EndToEnd.CompiledIxVMAggrE2E.EmptyControl) :=\n" ++
    "  ⟨Refine.EndToEnd.CompiledIxVMAggrE2E.not_pcdRootAggrClaims_empty⟩\n\n" ++
    "/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.witness_compiledIxVM128_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs (whitespace := lax) in\n" ++
    "#print axioms witness_compiledIxVM128_nonempty\n\n" ++
    "/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.witness_aggrE2E_nonempty' does not depend on any axioms -/\n" ++
    "#guard_msgs (whitespace := lax) in\n" ++
    "#print axioms witness_aggrE2E_nonempty\n"
  let manifestText :=
    "def roots : Array Lean.Name := #[\n" ++
    "  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124,\n" ++
    "  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict,\n" ++
    "  ``Refine.EndToEnd.NonVacuityWitnesses.witness_compiledIxVM128_nonempty,\n" ++
    "  ``Refine.EndToEnd.NonVacuityWitnesses.witness_aggrE2E_nonempty\n" ++
    "]\n"
  let aggrText :=
    "def PcdDynamicLinkVSetFails (n0 : Nat) : Prop :=\n" ++
    "  CompiledIxVMVSetFullConsumerFails n0 ∨ DynamicLinkTiedFailure n0\n\n" ++
    "def PcdLinkedCheckEnvVSetFails (n0 : Nat) : Prop :=\n" ++
    "  CompiledIxVMVSetFullConsumerFails n0 ∨ LinkedCheckEnvTiedFailure (fun _ => False) n0\n\n" ++
    "theorem aggr_sample (hBindFids : l.boundFunIds ⊆ c23.bindings23.map Prod.fst) : True := trivial\n"
  let dlcText :=
    "def PcdFibDlcVSetFails (n0 : Nat) : Prop :=\n" ++
    "  PcdDynamicLinkVSetFails n0 ∨ FibDlcTiedFailure n0\n\n" ++
    "def FrontendPcdFibDlcVSetFails (n0 : Nat) : Prop :=\n" ++
    "  PcdFibDlcVSetFails n0 ∨ FrontendTiedFailure n0\n\n" ++
    "theorem dlc_sample (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst) : True := trivial\n"
  let outerExtractText :=
    "theorem extract_sample (hBindFids : l.boundFunIds ⊆ c23.bindings23.map Prod.fst) : True := trivial\n"
  {
    pinJsonRaw := pinRaw, pinJsonText := pinText,
    allowlistRaw := alRaw, allowlistText := alText,
    formalKeysText := keysText,
    pureVerifyBridgeText := bridgeText,
    sq8ConcreteWitnessText := sq8Text,
    nonVacuityWitnessesText := nvText,
    closureManifestText := manifestText,
    aggrE2EText := aggrText,
    dlcWitnessText := dlcText,
    outerExtractText := outerExtractText
  }

private def expectFailure (label : String) (errs : List String) (expectedNeedle : String) :
    IO Unit := do
  if errs.isEmpty then
    throw <| IO.userError s!"self-test FAILED ({label}): tampered input unexpectedly passed"
  unless errs.any (hasSubstr · expectedNeedle) do
    throw <| IO.userError
      s!"self-test FAILED ({label}): expected error containing '{expectedNeedle}', got: {errs}"

def selfCheck : IO Unit := do
  -- 0. Pure-Lean BLAKE3, 64-byte B2M16, and Nat-expression parser unit checks
  let emptyHash := blake3Hex ByteArray.empty
  unless emptyHash == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" do
    throw <| IO.userError s!"self-test failed: BLAKE3(\"\") = {emptyHash}"
  let multiChunk := ByteArray.mk (Array.replicate 1500 0x42)
  unless isLowerHex64 (blake3Hex multiChunk) do
    throw <| IO.userError "self-test failed: multi-chunk BLAKE3 digest malformed"
  let b2Empty := b2m16Hex ByteArray.empty
  unless b2Empty == "8f1eb52066beab0cb504f2c802d05b87fe40c6e5d0044e6a2b5ece7fabc59a81f1015c6d0a90afce8329d98c14944ee5609f035e160d485d333b2a8b5afd8d8b" do
    throw <| IO.userError s!"self-test failed: B2M16(\"\") = {b2Empty}"
  let b2Abc := b2m16Hex "abc".toUTF8
  unless b2Abc == "c8e0c29e35c71a838bf054955cd2420d46d540c4575bfb7568adba21f94fec0a0beb43f3a847ec41a1f8a4e6176a2b3811503fe14fad9170d6c6c577d9bb2974" do
    throw <| IO.userError s!"self-test failed: B2M16(\"abc\") = {b2Abc}"
  let b2Multi := b2m16Hex (ByteArray.mk (Array.replicate 20000 0x42))
  unless b2Multi == "af16cb12048bdf46d8bec940cf9d9d00072842af52b449d3e775e76a83a876488d2f09d8751d1643435a463b522c35835ae4484715ca80f904f9ef158a8f3fb8" do
    throw <| IO.userError s!"self-test failed: multi-chunk B2M16(20000x0x42) = {b2Multi}"
  unless (evalNatExpr "2 ^ 39").toOption == some 549755813888 do
    throw <| IO.userError "self-test failed: evalNatExpr (2 ^ 39)"
  unless (evalNatExpr "2 ^ 39 * 93670").toOption == some 51495627086888960 do
    throw <| IO.userError "self-test failed: evalNatExpr (2 ^ 39 * 93670)"
  unless (evalNatExpr "2 ^ 62 - 1").toOption == some 4611686018427387903 do
    throw <| IO.userError "self-test failed: evalNatExpr (2 ^ 62 - 1)"

  -- Positive control: clean synthetic snapshot MUST pass with 0 violations
  let clean := mkCleanSyntheticSnapshot
  let cleanErrs := validateSnapshot clean
  unless cleanErrs.isEmpty do
    throw <| IO.userError s!"self-test FAILED (positive control): clean snapshot rejected: {cleanErrs}"

  -- Negative control 1: tampered `package_blake3`
  let badPkg := "1111111111111111111111111111111111111111111111111111111111111111"
  let mutPkgText := clean.pinJsonText.replace
    "034f939251ffd8c08b9b9e4f3c1eca7fe318eb851ec3ab7e0979538c533bb6ce" badPkg
  expectFailure "tampered package_blake3"
    (validateSnapshot { clean with pinJsonRaw := mutPkgText.toUTF8, pinJsonText := mutPkgText })
    "packageDigestHex"

  -- Negative control 2a: tampered `inlined_fn_count`
  let mutFnBridge := clean.pureVerifyBridgeText.replace "inlinedFnCount := 2696" "inlinedFnCount := 3708"
  expectFailure "tampered inlined_fn_count"
    (validateSnapshot { clean with pureVerifyBridgeText := mutFnBridge })
    "inlinedFnCount"

  -- Negative control 2b: tampered `rom_depth`
  let mutRomNv := clean.nonVacuityWitnessesText.replace
    "romDepth := 51495627086888960" "romDepth := 0"
  expectFailure "tampered rom_depth"
    (validateSnapshot { clean with nonVacuityWitnessesText := mutRomNv })
    "romDepth"

  -- Negative control 3: wrong `ixvm-c` VK (substituting handwritten `ixvm` VK)
  let vkA := "81c00ddc4120f8fd6ae4fd3a5f46d23f64d6fefcb448e83493cb35f5d7478ef5"
  let vkC := "cd52be61b76a1955dcc6e76d3700e29b8a8aa7f8a9fe80608f2f3e998e41d10b"
  let mutVkKeys := clean.formalKeysText.replace vkC vkA
  let mutVkSq8 := clean.sq8ConcreteWitnessText.replace vkC vkA
  let mutVkNv := clean.nonVacuityWitnessesText.replace vkC vkA
  expectFailure "wrong ixvm-c VK (handwritten ixvm VK substituted)"
    (validateSnapshot { clean with
      formalKeysText := mutVkKeys, sq8ConcreteWitnessText := mutVkSq8,
      nonVacuityWitnessesText := mutVkNv })
    "strictly distinct from handwritten ixvm VK"

  -- Negative control 4: missing `Nonempty` witness for a manifest root/family
  let mutManifest := clean.closureManifestText.replace
    "  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict,\n"
    ("  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict,\n" ++
     "  ``Refine.EndToEnd.UnwitnessedFamily.unwitnessed_capstone_theorem,\n")
  expectFailure "missing Nonempty witness for manifest root"
    (validateSnapshot { clean with closureManifestText := mutManifest })
    "missing `Nonempty` inhabitation witness for manifest family"

  -- Negative control 5: re-introduced `∨ False` in `PcdDynamicLinkVSetFails`
  let mutF48 := clean.aggrE2EText.replace
    "DynamicLinkTiedFailure n0"
    "DynamicLinkTiedFailure n0 ∨ False"
  expectFailure "re-introduced ∨ False in PcdDynamicLinkVSetFails"
    (validateSnapshot { clean with aggrE2EText := mutF48 })
    "anti-F48"

  -- Negative control 6a: tampered `certified_bindings_allowlist_blake3`
  let badAlDigest := String.ofList (List.replicate 128 '2')
  let cleanAlDigest := b2m16Hex clean.allowlistRaw
  let mutAlPin := clean.pinJsonText.replace cleanAlDigest badAlDigest
  let mutAlPinRaw := mutAlPin.toUTF8
  let mutAlKeys := clean.formalKeysText.replace (blake3Hex clean.pinJsonRaw) (blake3Hex mutAlPinRaw)
  let mutAlSq8 := clean.sq8ConcreteWitnessText.replace (blake3Hex clean.pinJsonRaw) (blake3Hex mutAlPinRaw)
  let mutAlBridge := clean.pureVerifyBridgeText.replace cleanAlDigest badAlDigest
  let mutAlNv := (clean.nonVacuityWitnessesText.replace (blake3Hex clean.pinJsonRaw) (blake3Hex mutAlPinRaw)).replace
    cleanAlDigest badAlDigest
  expectFailure "tampered certified_bindings_allowlist_blake3"
    (validateSnapshot { clean with
      pinJsonRaw := mutAlPinRaw, pinJsonText := mutAlPin,
      formalKeysText := mutAlKeys, pureVerifyBridgeText := mutAlBridge,
      sq8ConcreteWitnessText := mutAlSq8, nonVacuityWitnessesText := mutAlNv })
    "certified_bindings_allowlist_blake3"

  -- Negative control 6b: 30-entry allowlist containing `blake3.hash`
  let al30Text := syntheticAllowlistJson 30 true
  let al30Raw := al30Text.toUTF8
  let al30Digest := b2m16Hex al30Raw
  let pin30Text := syntheticPinJson al30Digest (allowlistCount := 30)
  expectFailure "30-entry allowlist with blake3.hash"
    (validateSnapshot { clean with
      pinJsonRaw := pin30Text.toUTF8, pinJsonText := pin30Text,
      allowlistRaw := al30Raw, allowlistText := al30Text })
    "certified_bindings_allowlist_count=30"

  -- Negative control 6c: stale 22-entry allowlist
  let al22Text := syntheticAllowlistJson 22 false
  let al22Raw := al22Text.toUTF8
  let al22Digest := b2m16Hex al22Raw
  let pin22Text := syntheticPinJson al22Digest (allowlistCount := 22)
  expectFailure "stale 22-entry allowlist"
    (validateSnapshot { clean with
      pinJsonRaw := pin22Text.toUTF8, pinJsonText := pin22Text,
      allowlistRaw := al22Raw, allowlistText := al22Text })
    "certified_bindings_allowlist_count=22"

  -- Negative control 6d: 29-entry allowlist smuggling `blake3.hash`
  let al29BadText := syntheticAllowlistJson 29 true
  let al29BadRaw := al29BadText.toUTF8
  let al29BadDigest := b2m16Hex al29BadRaw
  let pin29BadText := syntheticPinJson al29BadDigest (allowlistCount := 29)
  expectFailure "29-entry allowlist smuggling blake3.hash"
    (validateSnapshot { clean with
      pinJsonRaw := pin29BadText.toUTF8, pinJsonText := pin29BadText,
      allowlistRaw := al29BadRaw, allowlistText := al29BadText })
    "forbidden 'blake3.hash' entry"

  -- Negative control 7: non-null `vk_blake3` in `ixvm-c.pin.json`
  let nonNullVkPin := clean.pinJsonText.replace "\"vk_blake3\": null" s!"\"vk_blake3\": \"{vkC}\""
  expectFailure "non-null vk_blake3 in pin.json"
    (validateSnapshot { clean with pinJsonRaw := nonNullVkPin.toUTF8, pinJsonText := nonNullVkPin })
    "vk_blake3 must be null"

  -- Negative control 8: re-introduced `hPtrZero` requirement on live `ixvm-c` witness (anti-F54)
  let mutF54 := clean.sq8ConcreteWitnessText.replace
    "(hFnCount :" "(hPtrZero : CertifiedBuild.activePtrEqSlope = 0)\n    (hFnCount :"
  expectFailure "re-introduced hPtrZero on live ixvm-c witness"
    (validateSnapshot { clean with sq8ConcreteWitnessText := mutF54 })
    "anti-F54"

  -- Negative control 9: re-introduced 23-element equality `bindings23.map Prod.fst = l.boundFunIds` (anti-F56)
  let mutF56 := clean.aggrE2EText.replace
    "l.boundFunIds ⊆ c23.bindings23.map Prod.fst"
    "c23.bindings23.map Prod.fst = l.boundFunIds"
  expectFailure "re-introduced 23-element hBindFids equality"
    (validateSnapshot { clean with aggrE2EText := mutF56 })
    "anti-F56"

  -- Negative control 10: `sorry` or non-standard axiom (`sorryAx`) in `NonVacuityWitnesses.lean`
  let mutSorry := clean.nonVacuityWitnessesText.replace
    "[propext, Classical.choice, Quot.sound]"
    "[propext, sorryAx]"
  expectFailure "non-standard axiom in #guard_msgs fence"
    (validateSnapshot { clean with nonVacuityWitnessesText := mutSorry })
    "disallowed axiom 'sorryAx'"

  -- Negative control 11a: unfused `inline_fuse = false` in `ixvm-c.pin.json`
  let unfusedPin := syntheticPinJson cleanAlDigest (inlineFuse := false)
  expectFailure "inline_fuse=false in pin.json"
    (validateSnapshot { clean with pinJsonRaw := unfusedPin.toUTF8, pinJsonText := unfusedPin })
    "'inline_fuse'=false"

  -- Negative control 11b: insufficient `u32_d < 16` in `ixvm-c.pin.json`
  let lowU32Pin := syntheticPinJson cleanAlDigest (u32D := 15)
  expectFailure "u32_d < 16 in pin.json"
    (validateSnapshot { clean with pinJsonRaw := lowU32Pin.toUTF8, pinJsonText := lowU32Pin })
    "u32_d=15"

  -- Negative control 11c: disabled `byte_list_elim = false` in `ixvm-c.pin.json`
  let noBlePin := syntheticPinJson cleanAlDigest (byteListElim := false)
  expectFailure "byte_list_elim=false in pin.json"
    (validateSnapshot { clean with pinJsonRaw := noBlePin.toUTF8, pinJsonText := noBlePin })
    "'byte_list_elim'=false"

  -- Negative control 11d: disabled `params_stream_entry = false` in `ixvm-c.pin.json`
  let noPsePin := syntheticPinJson cleanAlDigest (paramsStreamEntry := false)
  expectFailure "params_stream_entry=false in pin.json"
    (validateSnapshot { clean with pinJsonRaw := noPsePin.toUTF8, pinJsonText := noPsePin })
    "'params_stream_entry'=false"

  -- Negative control 11e: disabled `vectorized = false` / `vectorized_count = 0` in `ixvm-c.pin.json`
  let noVecPin := syntheticPinJson cleanAlDigest (vectorized := false) (vectorizedCount := 0)
  expectFailure "vectorized=false in pin.json"
    (validateSnapshot { clean with pinJsonRaw := noVecPin.toUTF8, pinJsonText := noVecPin })
    "'vectorized'=false"

  -- Negative control 12a: `let _ := @Thm` placeholder theater in `NonVacuityWitnesses.lean`
  let mutTheater1 := clean.nonVacuityWitnessesText.replace
    "⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩"
    "let _ := @Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124\n  ⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩"
  expectFailure "let _ := @ placeholder theater"
    (validateSnapshot { clean with nonVacuityWitnessesText := mutTheater1 })
    "forbidden placeholder theater `let _ :=`"

  -- Negative control 12b: `let _ : _ := @Thm` placeholder theater in `NonVacuityWitnesses.lean`
  let mutTheater2 := clean.nonVacuityWitnessesText.replace
    "⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩"
    "let _ : _ := @Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124\n  ⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩"
  expectFailure "let _ : _ := @ placeholder theater"
    (validateSnapshot { clean with nonVacuityWitnessesText := mutTheater2 })
    "forbidden placeholder theater `let _ : ...`"

  -- Negative control 12c: `have _ := @Thm` placeholder theater in `NonVacuityWitnesses.lean`
  let mutTheater3 := clean.nonVacuityWitnessesText.replace
    "⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩"
    "have _ := @Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124\n  ⟨Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124⟩"
  expectFailure "have _ := @ placeholder theater"
    (validateSnapshot { clean with nonVacuityWitnessesText := mutTheater3 })
    "forbidden placeholder theater `have _ :=`"

  -- Negative control 12d: truncated 64-hex `root_address` in `ixvm-c.pin.json` (must be 128-hex B2M16)
  let shortRootPin := syntheticPinJson cleanAlDigest
    (rootAddr := "e13b834462e6b672f3f509e8ccd57a615a147d3797120737f413762b74bf57ad")
  expectFailure "64-hex root_address instead of 128-hex B2M16"
    (validateSnapshot { clean with pinJsonRaw := shortRootPin.toUTF8, pinJsonText := shortRootPin })
    "malformed 128-hex 'root_address'"

  -- Negative control 12e: bare universal-implication wrapper `Nonempty (∀ ...)` in `NonVacuityWitnesses.lean`
  let mutTheater4 := clean.nonVacuityWitnessesText.replace
    "Nonempty (Refine.EndToEnd.CompiledIxVM128.BudgetOk)"
    "Nonempty (∀ x : Nat, x = 0 → Refine.EndToEnd.CompiledIxVM128.BudgetOk)"
  expectFailure "bare Nonempty (∀ ...) universal-implication wrapper"
    (validateSnapshot { clean with nonVacuityWitnessesText := mutTheater4 })
    "forbidden universal-implication wrapper `Nonempty (∀ ...)`"

/-! ## Section 8: Live Repository Loader & CLI Entry Point -/

partial def findRepoRoot (dir : FilePath) : IO FilePath := do
  if ← (dir / "lakefile.lean").pathExists then
    return dir
  match dir.parent with
  | some parent =>
    if parent == dir then
      throw <| IO.userError "could not locate repository root (lakefile.lean)"
    findRepoRoot parent
  | none =>
    throw <| IO.userError "could not locate repository root (lakefile.lean)"

def h3ExtraCapstoneFiles : Array FilePath := #[
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVM128.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMQrom.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMOuterE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMOuterQrom.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFullQrom.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMShippedOuterQrom.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ConstructiveMultiHopE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ConstructiveMultiHopAllShapesE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompressWrapMultiHopE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ShippedCompressWrapMultiHopE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/FrontendOuterE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/FrontendTiling2E2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/FrontendMultiHopE2E.lean",
  "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMDlcOuterE2E.lean"
]

private def readTextOrEmpty (p : FilePath) : IO (Except String String) := do
  if ← p.pathExists then
    try return .ok (← IO.FS.readFile p)
    catch e => return .error s!"cannot read {p}: {e}"
  else
    return .error s!"missing required file: {p}"

/-- Read a Lean module file plus any split submodules under its sibling directory `Foo/`
(sorted lexicographically) so structural anti-F48 / anti-F56 checks cover both the barrel
and every split submodule uniformly. -/
private def readModuleTree (p : FilePath) : IO (Except String String) := do
  let .ok rootTxt ← readTextOrEmpty p | return ← readTextOrEmpty p
  let stem := p.withExtension ""
  if ← stem.isDir then
    let entries ← stem.readDir
    let leanFiles :=
      entries.filter (fun e => e.fileName.endsWith ".lean")
        |>.qsort (fun a b => a.fileName < b.fileName)
    let mut parts : Array String := #[rootTxt]
    for e in leanFiles do
      match ← readTextOrEmpty e.path with
      | .ok txt => parts := parts.push txt
      | .error err => return .error err
    return .ok ("\n".intercalate parts.toList)
  else
    return .ok rootTxt

def checkLiveRepo (repo : FilePath) : IO (List String) := do
  let mut ioErrs : List String := []
  let pinPath := repo / "tools" / "ixvm-c.pin.json"
  let alPath := repo / "tools" / "ixvm-c.certified-bindings.json"
  let keysPath := repo / "tools" / "formal-aiur.keys"
  let bridgePath := repo / "IxCCAiur" / "IxCCAiur" / "Translate" / "PureVerifyBridge.lean"
  let sq8Path := repo / "IxCCAiur" / "IxCCAiur" / "ConcreteArtifactWitness.lean"
  let nvPath := repo / "IxCCAiur" / "IxCCAiur" / "Compression" / "Refine" / "EndToEnd" / "NonVacuityWitnesses.lean"
  let manifestPath := repo / "IxCCAiur" / "IxCCAiur" / "Compression" / "Refine" / "EndToEnd" / "CompiledIxVMClosureManifest.lean"
  let aggrPath := repo / "IxCCAiur" / "IxCCAiur" / "Compression" / "Refine" / "EndToEnd" / "CompiledIxVMAggrE2E.lean"
  let dlcPath := repo / "IxCCAiur" / "IxCCAiur" / "Compression" / "Refine" / "EndToEnd" / "CompiledIxVMDlcWitness.lean"
  let extractPath := repo / "IxCCAiur" / "IxCCAiur" / "Compression" / "Refine" / "EndToEnd" / "CompiledIxVMOuterExtract.lean"

  let readBin (p : FilePath) : IO (Except String ByteArray) := do
    if ← p.pathExists then
      try return .ok (← IO.FS.readBinFile p)
      catch e => return .error s!"cannot read {p}: {e}"
    else
      return .error s!"missing required file: {p}"

  let pinRaw ← match ← readBin pinPath with
    | .ok b => pure b | .error e => ioErrs := ioErrs ++ [e]; pure ByteArray.empty
  let pinText ← match ← readTextOrEmpty pinPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let alRaw ← match ← readBin alPath with
    | .ok b => pure b | .error e => ioErrs := ioErrs ++ [e]; pure ByteArray.empty
  let alText ← match ← readTextOrEmpty alPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let keysText ← match ← readTextOrEmpty keysPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let bridgeText ← match ← readTextOrEmpty bridgePath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let sq8Text ← match ← readTextOrEmpty sq8Path with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let nvText ← match ← readTextOrEmpty nvPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let manifestText ← match ← readTextOrEmpty manifestPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let aggrText ← match ← readModuleTree aggrPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let dlcText ← match ← readModuleTree dlcPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""
  let extractText ← match ← readModuleTree extractPath with
    | .ok s => pure s | .error e => ioErrs := ioErrs ++ [e]; pure ""

  let mut extraH3 : Array (String × String) := #[]
  for rel in h3ExtraCapstoneFiles do
    match ← readModuleTree (repo / rel) with
    | .ok txt => extraH3 := extraH3.push (rel.toString, txt)
    | .error e => ioErrs := ioErrs ++ [e]

  let snap : RepoSnapshot := {
    pinJsonRaw := pinRaw, pinJsonText := pinText,
    allowlistRaw := alRaw, allowlistText := alText,
    formalKeysText := keysText,
    pureVerifyBridgeText := bridgeText,
    sq8ConcreteWitnessText := sq8Text,
    nonVacuityWitnessesText := nvText,
    closureManifestText := manifestText,
    aggrE2EText := aggrText,
    dlcWitnessText := dlcText,
    outerExtractText := extractText,
    extraH3Files := extraH3
  }
  return ioErrs ++ validateSnapshot snap

structure Config where
  selfTestOnly : Bool := false
  help : Bool := false
  deriving BEq, Repr

def parseArgs (args : List String) : Except String Config :=
  go args {}
where
  go : List String → Config → Except String Config
    | [], cfg => .ok cfg
    | "--check" :: rest, cfg => go rest cfg
    | "--self-test" :: rest, cfg => go rest { cfg with selfTestOnly := true }
    | "--help" :: rest, cfg | "-h" :: rest, cfg => go rest { cfg with help := true }
    | other :: _, _ => .error s!"unexpected argument: {other}"

end CheckNonVacuityWitnesses

open System CheckNonVacuityWitnesses in
def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}\n{usage}"
      return 2
  if cfg.help then
    IO.println usage
    return 0
  selfCheck
  if cfg.selfTestOnly then
    IO.println "Non-vacuity witness & live pin hygiene self-tests passed (positive + 24 negative controls)."
    return 0
  let repo ← findRepoRoot (← IO.currentDir)
  let errs ← checkLiveRepo repo
  if errs.isEmpty then
    IO.println s!"Non-vacuity witness & live pin hygiene gate passed: all ixvm-c.pin.json fields (vectorized=true/{expectedVectorizedCount}, 128-hex B2M16), 29-entry allowlist B2M16, formal-aiur.keys VK separation, zero let _ := @ placeholder theater, Nonempty manifest coverage, axiom fences, and anti-F48/F54/F56 checks clean."
    return 0
  else
    for e in errs do
      IO.eprintln s!"FAIL: {e}"
    IO.eprintln s!"Non-vacuity witness & live pin hygiene gate failed with {errs.length} violation(s)."
    return 1
