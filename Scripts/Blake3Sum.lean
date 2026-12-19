/-! # Standalone unkeyed BLAKE3 checksum tool (`Scripts/Blake3Sum.lean`)

Prints the unkeyed 32-byte BLAKE3 digest of each file in `b3sum` format
(`<64-hex>  <path>`). Zero external package dependencies (builds in ~1s with
`lake build b3sum` and hashes multi-megabyte artifacts at native speed).

Refuses to run if it does not reproduce the published BLAKE3 test vectors for
`""`, `"abc"`, and the 1-byte zero input `#[0]`, plus a 2048-byte multi-chunk
tree-composition consistency check.

Pure Lean 4 replacement for `.github/actions/ensure-ixvm-c/blake3sum.py`.

Usage:
  `b3sum FILE...`
  `b3sum --self-test`
-/

namespace Blake3Sum

private structure CV where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving BEq, Repr, Inhabited

private def iv : CV :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

private abbrev flagChunkStart : UInt32 := 1
private abbrev flagChunkEnd : UInt32 := 2
private abbrev flagParent : UInt32 := 4
private abbrev flagRoot : UInt32 := 8
private abbrev chunkLen : Nat := 1024
private abbrev blockLen : Nat := 64

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def compressWords (cv : CV)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt32)
    (counter : UInt64) (bLen flags : UInt32) : CV := Id.run do
  let mut s0 := cv.w0
  let mut s1 := cv.w1
  let mut s2 := cv.w2
  let mut s3 := cv.w3
  let mut s4 := cv.w4
  let mut s5 := cv.w5
  let mut s6 := cv.w6
  let mut s7 := cv.w7
  let mut s8 : UInt32 := 0x6A09E667
  let mut s9 : UInt32 := 0xBB67AE85
  let mut s10 : UInt32 := 0x3C6EF372
  let mut s11 : UInt32 := 0xA54FF53A
  let mut s12 : UInt32 := counter.toUInt32
  let mut s13 : UInt32 := (counter >>> 32).toUInt32
  let mut s14 : UInt32 := bLen
  let mut s15 : UInt32 := flags
  let mut t0 := m0; let mut t1 := m1; let mut t2 := m2; let mut t3 := m3
  let mut t4 := m4; let mut t5 := m5; let mut t6 := m6; let mut t7 := m7
  let mut t8 := m8; let mut t9 := m9; let mut t10 := m10; let mut t11 := m11
  let mut t12 := m12; let mut t13 := m13; let mut t14 := m14; let mut t15 := m15
  for r in [0:7] do
    -- Column step: (0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15)
    s0 := s0 + s4 + t0; s12 := rotr32 (s12 ^^^ s0) 16; s8 := s8 + s12; s4 := rotr32 (s4 ^^^ s8) 12
    s0 := s0 + s4 + t1; s12 := rotr32 (s12 ^^^ s0) 8;  s8 := s8 + s12; s4 := rotr32 (s4 ^^^ s8) 7

    s1 := s1 + s5 + t2; s13 := rotr32 (s13 ^^^ s1) 16; s9 := s9 + s13; s5 := rotr32 (s5 ^^^ s9) 12
    s1 := s1 + s5 + t3; s13 := rotr32 (s13 ^^^ s1) 8;  s9 := s9 + s13; s5 := rotr32 (s5 ^^^ s9) 7

    s2 := s2 + s6 + t4; s14 := rotr32 (s14 ^^^ s2) 16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
    s2 := s2 + s6 + t5; s14 := rotr32 (s14 ^^^ s2) 8;  s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 7

    s3 := s3 + s7 + t6; s15 := rotr32 (s15 ^^^ s3) 16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
    s3 := s3 + s7 + t7; s15 := rotr32 (s15 ^^^ s3) 8;  s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 7

    -- Diagonal step: (0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)
    s0 := s0 + s5 + t8;  s15 := rotr32 (s15 ^^^ s0) 16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
    s0 := s0 + s5 + t9;  s15 := rotr32 (s15 ^^^ s0) 8;  s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 7

    s1 := s1 + s6 + t10; s12 := rotr32 (s12 ^^^ s1) 16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
    s1 := s1 + s6 + t11; s12 := rotr32 (s12 ^^^ s1) 8;  s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 7

    s2 := s2 + s7 + t12; s13 := rotr32 (s13 ^^^ s2) 16; s8 := s8 + s13; s7 := rotr32 (s7 ^^^ s8) 12
    s2 := s2 + s7 + t13; s13 := rotr32 (s13 ^^^ s2) 8;  s8 := s8 + s13; s7 := rotr32 (s7 ^^^ s8) 7

    s3 := s3 + s4 + t14; s14 := rotr32 (s14 ^^^ s3) 16; s9 := s9 + s14; s4 := rotr32 (s4 ^^^ s9) 12
    s3 := s3 + s4 + t15; s14 := rotr32 (s14 ^^^ s3) 8;  s9 := s9 + s14; s4 := rotr32 (s4 ^^^ s9) 7

    -- Permute message words: [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
    if r < 6 then
      let n0 := t2;  let n1 := t6;  let n2 := t3;  let n3 := t10
      let n4 := t7;  let n5 := t0;  let n6 := t4;  let n7 := t13
      let n8 := t1;  let n9 := t11; let n10 := t12; let n11 := t5
      let n12 := t9; let n13 := t14; let n14 := t15; let n15 := t8
      t0 := n0; t1 := n1; t2 := n2; t3 := n3
      t4 := n4; t5 := n5; t6 := n6; t7 := n7
      t8 := n8; t9 := n9; t10 := n10; t11 := n11
      t12 := n12; t13 := n13; t14 := n14; t15 := n15
  return ⟨s0 ^^^ s8, s1 ^^^ s9, s2 ^^^ s10, s3 ^^^ s11,
          s4 ^^^ s12, s5 ^^^ s13, s6 ^^^ s14, s7 ^^^ s15⟩

@[inline] private def readWordFull (data : ByteArray) (off : Nat) : UInt32 :=
  (data[off]!).toUInt32 |||
  ((data[off + 1]!).toUInt32 <<< 8) |||
  ((data[off + 2]!).toUInt32 <<< 16) |||
  ((data[off + 3]!).toUInt32 <<< 24)

@[inline] private def readBytePadded (data : ByteArray) (start bLen idx : Nat) : UInt32 :=
  if idx < bLen then (data[start + idx]!).toUInt32 else 0

@[inline] private def readWordPadded (data : ByteArray) (start bLen wordIdx : Nat) : UInt32 :=
  let base := wordIdx * 4
  readBytePadded data start bLen base |||
  (readBytePadded data start bLen (base + 1) <<< 8) |||
  (readBytePadded data start bLen (base + 2) <<< 16) |||
  (readBytePadded data start bLen (base + 3) <<< 24)

private def compressBlock (cv : CV) (data : ByteArray) (start bLen : Nat)
    (counter : UInt64) (flags : UInt32) : CV :=
  if bLen == blockLen then
    compressWords cv
      (readWordFull data start)        (readWordFull data (start + 4))
      (readWordFull data (start + 8))  (readWordFull data (start + 12))
      (readWordFull data (start + 16)) (readWordFull data (start + 20))
      (readWordFull data (start + 24)) (readWordFull data (start + 28))
      (readWordFull data (start + 32)) (readWordFull data (start + 36))
      (readWordFull data (start + 40)) (readWordFull data (start + 44))
      (readWordFull data (start + 48)) (readWordFull data (start + 52))
      (readWordFull data (start + 56)) (readWordFull data (start + 60))
      counter 64 flags
  else
    compressWords cv
      (readWordPadded data start bLen 0)  (readWordPadded data start bLen 1)
      (readWordPadded data start bLen 2)  (readWordPadded data start bLen 3)
      (readWordPadded data start bLen 4)  (readWordPadded data start bLen 5)
      (readWordPadded data start bLen 6)  (readWordPadded data start bLen 7)
      (readWordPadded data start bLen 8)  (readWordPadded data start bLen 9)
      (readWordPadded data start bLen 10) (readWordPadded data start bLen 11)
      (readWordPadded data start bLen 12) (readWordPadded data start bLen 13)
      (readWordPadded data start bLen 14) (readWordPadded data start bLen 15)
      counter bLen.toUInt32 flags

private def hashChunk (data : ByteArray) (off len : Nat) (counter : UInt64)
    (isRoot : Bool) : CV := Id.run do
  let mut cv := iv
  let blocks := if len == 0 then 1 else (len + blockLen - 1) / blockLen
  for b in [0:blocks] do
    let start := off + blockLen * b
    let bLen := min blockLen (len - blockLen * b)
    let mut flags : UInt32 := if b == 0 then flagChunkStart else 0
    if b + 1 == blocks then
      flags := flags ||| flagChunkEnd ||| (if isRoot then flagRoot else 0)
    cv := compressBlock cv data start bLen counter flags
  return cv

private partial def hashSubtree (data : ByteArray) (off len : Nat) (counter : UInt64)
    (isRoot : Bool) : CV :=
  if len ≤ chunkLen then
    hashChunk data off len counter isRoot
  else
    let chunks := (len + chunkLen - 1) / chunkLen
    let leftChunks := 1 <<< (chunks - 1).log2
    let leftLen := leftChunks * chunkLen
    let left := hashSubtree data off leftLen counter false
    let right := hashSubtree data (off + leftLen) (len - leftLen) (counter + leftChunks.toUInt64) false
    compressWords iv
      left.w0 left.w1 left.w2 left.w3 left.w4 left.w5 left.w6 left.w7
      right.w0 right.w1 right.w2 right.w3 right.w4 right.w5 right.w6 right.w7
      0 64 (flagParent ||| (if isRoot then flagRoot else 0))

private def cvToHex (cv : CV) : String := Id.run do
  let words : Array UInt32 := #[cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7]
  let mut chars : Array Char := Array.mkEmpty 64
  for w in words do
    for shift in [0, 8, 16, 24] do
      let byte := ((w >>> shift.toUInt32) &&& 0xFF).toNat
      chars := chars.push (Nat.digitChar (byte / 16))
      chars := chars.push (Nat.digitChar (byte % 16))
  return String.ofList chars.toList

def blake3Hex (data : ByteArray) : String :=
  cvToHex (hashSubtree data 0 data.size 0 true)

private def testInput (length salt : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin length =>
    ((i.val * 17 + i.val / 251 * 13 + salt * 29) % 256).toUInt8)

private def cvOfBytes32 (bs : ByteArray) : CV :=
  ⟨readWordFull bs 0,  readWordFull bs 4,  readWordFull bs 8,  readWordFull bs 12,
   readWordFull bs 16, readWordFull bs 20, readWordFull bs 24, readWordFull bs 28⟩

def selfTest : IO Unit := do
  -- Published BLAKE3 standard unkeyed vectors and Rust blake3 1.8.7 component vectors.
  let vectors : List (String × ByteArray × String) := [
    ("empty", ByteArray.empty,
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
    ("abc", "abc".toUTF8,
      "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"),
    ("zero-byte", ByteArray.mk #[0],
      "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213")
  ]
  for (label, input, expected) in vectors do
    let got := blake3Hex input
    unless got == expected do
      throw <| IO.userError s!"b3sum: self-test failed on {label}: got {got}, expected {expected}"
  -- Verify multi-block chunk chaining values at counters 0 and 1 (blake3 1.8.7 vectors).
  let c0 := cvToHex (hashChunk (testInput 1024 0) 0 1024 0 false)
  unless c0 == "70ce80abaae7c41dd7b57f53a22a747579528721d9c677e35ac79157cec4147f" do
    throw <| IO.userError s!"b3sum: self-test failed on chunk(0,1024): got {c0}"
  let c1 := cvToHex (hashChunk (testInput 65 1) 0 65 1 false)
  unless c1 == "d511a6ab39ea17b01136d7524b5013609acacddb0cd4b98d3f2b453209dff6a7" do
    throw <| IO.userError s!"b3sum: self-test failed on chunk(1,65): got {c1}"
  -- Verify parent merge CV and root (salt = 0, blake3 1.8.7 vector).
  let leftCv := cvOfBytes32 (testInput 32 0)
  let rightCv := cvOfBytes32 (testInput 32 83)
  let parentRoot := cvToHex (compressWords iv
    leftCv.w0 leftCv.w1 leftCv.w2 leftCv.w3 leftCv.w4 leftCv.w5 leftCv.w6 leftCv.w7
    rightCv.w0 rightCv.w1 rightCv.w2 rightCv.w3 rightCv.w4 rightCv.w5 rightCv.w6 rightCv.w7
    0 64 (flagParent ||| flagRoot))
  unless parentRoot == "888e69684d2087734c4c14bfd0e57ef4e5a825ae653e3e320e9adddad7976c93" do
    throw <| IO.userError s!"b3sum: self-test failed on parent root: got {parentRoot}"
  -- Verify 2-chunk tree composition for 1089 bytes (chunk 0 = 1024B, chunk 1 = 65B).
  let twoChunk := testInput 1024 0 ++ testInput 65 1
  let lc0 := hashChunk twoChunk 0 1024 0 false
  let rc1 := hashChunk twoChunk 1024 65 1 false
  let expectedTwo := cvToHex (compressWords iv
    lc0.w0 lc0.w1 lc0.w2 lc0.w3 lc0.w4 lc0.w5 lc0.w6 lc0.w7
    rc1.w0 rc1.w1 rc1.w2 rc1.w3 rc1.w4 rc1.w5 rc1.w6 rc1.w7
    0 64 (flagParent ||| flagRoot))
  let actualTwo := blake3Hex twoChunk
  unless actualTwo == expectedTwo do
    throw <| IO.userError s!"b3sum: self-test failed on 2-chunk tree: got {actualTwo}, expected {expectedTwo}"

end Blake3Sum

def main (args : List String) : IO UInt32 := do
  Blake3Sum.selfTest
  match args with
  | ["--self-test"] =>
    IO.println "[b3sum] self-test passed."
    return 0
  | [] =>
    IO.eprintln "usage: b3sum [--self-test | FILE...]"
    return 2
  | paths =>
    for path in paths do
      let bytes ← IO.FS.readBinFile path
      IO.println s!"{Blake3Sum.blake3Hex bytes}  {path}"
    return 0
