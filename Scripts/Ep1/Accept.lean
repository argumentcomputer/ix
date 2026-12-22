/-! # EP1 verifier ELF acceptance wrapper (`Scripts/Ep1/Accept.lean`)

Run a Route D-checked EP1 verifier ELF (`Scripts/VerifyEp1Elf.lean`) on one
frame and turn its verdict into an exit status: `0` when it accepts, `1` when
it rejects, `2` on a usage error.

The ELF itself exits `0` and prints `#0` when it rejects a frame. The theorem
Route D applies, `IxCC.Correct.Ep1Bridge.Cells.verify_sound` with
`verifyEp1*Pinned_sound_bits_124_ep1` or `verifyEp1Claim*Pinned_sound_bits_124_ep1`,
concerns the runs that exit `0` with standard output exactly `#1` and a newline
(`0x23 0x31 0x0a`), and nothing else; this wrapper accepts ONLY those runs AND
verifies that:
1. the input frame decodes cleanly as `u32 vkLen ‖ vk ‖ u32 claimLen ‖ claim ‖ u32 proofLen ‖ proof`
   with zero trailing bytes;
2. writing the full frame to the ELF's stdin completed without error;
3. `--expected-claim-digest` and `--expected-vk-digest` are both required by default
   (failing closed with exit `2` unless explicit non-release dev flags `--allow-any-claim`
   / `--allow-any-vk` are passed) and both must match the frame's BLAKE3 digests
   (`vk_blake3` and `claim_blake3`).

On acceptance, prints `vk_blake3` and `claim_blake3` (the BLAKE3 digest of the
middle payload — `Ix.Claim.ser` for claim-binding ELFs, outer claims for legacy
ELFs) so callers cannot accept a proof without seeing which claim was verified.
Passes no arguments to the ELF, as the theorem requires.

Zero external imports: runs directly under bare `lean --run`.

Usage:
  `lean --run Scripts/Ep1/Accept.lean --expected-vk-digest HEX --expected-claim-digest HEX ELF FRAME`
  `lean --run Scripts/Ep1/Accept.lean --expected-claim-digest HEX --allow-any-vk ELF FRAME`
  `lean --run Scripts/Ep1/Accept.lean --allow-any-vk --allow-any-claim ELF FRAME`
  `lean --run Scripts/Ep1/Accept.lean --self-test`
-/

namespace Ep1Accept

open System (FilePath)

private def expectedStdout : ByteArray :=
  ByteArray.mk #[0x23, 0x31, 0x0a]

/-! ## Compact Pure-Lean BLAKE3 (standard single- and multi-chunk) -/

private def blake3Iv : Array UInt32 := #[
  0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
  0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19
]

private def blake3Perm : Array Nat := #[
  2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
]

private def blake3ChunkStart : UInt32 := 1
private def blake3ChunkEnd   : UInt32 := 2
private def blake3Parent     : UInt32 := 4
private def blake3Root       : UInt32 := 8

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def blake3G (s : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 :=
  let sa := s[a]! + s[b]! + mx
  let sd := rotr32 (s[d]! ^^^ sa) 16
  let sc := s[c]! + sd
  let sb := rotr32 (s[b]! ^^^ sc) 12
  let sa := sa + sb + my
  let sd := rotr32 (sd ^^^ sa) 8
  let sc := sc + sd
  let sb := rotr32 (sb ^^^ sc) 7
  (((s.set! a sa).set! b sb).set! c sc).set! d sd

private def blake3Round (s m : Array UInt32) : Array UInt32 :=
  let s := blake3G s 0 4 8  12 m[0]!  m[1]!
  let s := blake3G s 1 5 9  13 m[2]!  m[3]!
  let s := blake3G s 2 6 10 14 m[4]!  m[5]!
  let s := blake3G s 3 7 11 15 m[6]!  m[7]!
  let s := blake3G s 0 5 10 15 m[8]!  m[9]!
  let s := blake3G s 1 6 11 12 m[10]! m[11]!
  let s := blake3G s 2 7 8  13 m[12]! m[13]!
  blake3G s 3 4 9 14 m[14]! m[15]!

private def blake3Permute (m : Array UInt32) : Array UInt32 :=
  blake3Perm.map fun idx => m[idx]!

private def blake3Compress (cv block : Array UInt32) (counter : UInt64)
    (blockLen flags : UInt32) : Array UInt32 := Id.run do
  let mut s : Array UInt32 := #[
    cv[0]!, cv[1]!, cv[2]!, cv[3]!, cv[4]!, cv[5]!, cv[6]!, cv[7]!,
    blake3Iv[0]!, blake3Iv[1]!, blake3Iv[2]!, blake3Iv[3]!,
    counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags
  ]
  let mut m := block
  for r in [0:7] do
    s := blake3Round s m
    if r < 6 then
      m := blake3Permute m
  let mut out := Array.mkEmpty 8
  for i in [0:8] do
    out := out.push (s[i]! ^^^ s[i + 8]!)
  return out

private def loadBlockWords (bs : ByteArray) (offset len : Nat) : Array UInt32 := Id.run do
  let mut words := Array.mkEmpty 16
  for w in [0:16] do
    let base := w * 4
    let b0 : UInt32 := if base < len then (bs[offset + base]!).toUInt32 else 0
    let b1 : UInt32 := if base + 1 < len then (bs[offset + base + 1]!).toUInt32 else 0
    let b2 : UInt32 := if base + 2 < len then (bs[offset + base + 2]!).toUInt32 else 0
    let b3 : UInt32 := if base + 3 < len then (bs[offset + base + 3]!).toUInt32 else 0
    words := words.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return words

private def chunkCv (bs : ByteArray) (chunkStart chunkLen : Nat) (chunkCounter : UInt64)
    (isRoot : Bool) : Array UInt32 := Id.run do
  let mut cv := blake3Iv
  if chunkLen == 0 then
    let block := Array.replicate 16 (0 : UInt32)
    let flags := blake3ChunkStart ||| blake3ChunkEnd ||| (if isRoot then blake3Root else 0)
    return blake3Compress cv block chunkCounter 0 flags
  let numBlocks := (chunkLen + 63) / 64
  for bi in [0:numBlocks] do
    let bOff := bi * 64
    let bLen := min 64 (chunkLen - bOff)
    let block := loadBlockWords bs (chunkStart + bOff) bLen
    let mut flags : UInt32 := 0
    if bi == 0 then flags := flags ||| blake3ChunkStart
    if bi + 1 == numBlocks then
      flags := flags ||| blake3ChunkEnd
      if isRoot then flags := flags ||| blake3Root
    cv := blake3Compress cv block chunkCounter bLen.toUInt32 flags
  return cv

private def parentCv (left right : Array UInt32) (isRoot : Bool) : Array UInt32 :=
  let block := left ++ right
  let flags := blake3Parent ||| (if isRoot then blake3Root else 0)
  blake3Compress blake3Iv block 0 64 flags

private def wordsToHex (ws : Array UInt32) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty 64
  for w in ws do
    for shift in #[0, 8, 16, 24] do
      let byte := ((w >>> shift.toUInt32) &&& 0xFF).toNat
      chars := chars.push (Nat.digitChar (byte / 16))
      chars := chars.push (Nat.digitChar (byte % 16))
  return String.ofList chars.toList

def blake3Hex (bs : ByteArray) : String := Id.run do
  if bs.size ≤ 1024 then
    return wordsToHex (chunkCv bs 0 bs.size 0 true)
  let numChunks := (bs.size + 1023) / 1024
  let mut stack : Array (Array UInt32) := #[]
  for ci in [0:numChunks - 1] do
    let off := ci * 1024
    let mut cv := chunkCv bs off 1024 ci.toUInt64 false
    let mut totalChunks := ci + 1
    while (totalChunks &&& 1) == 0 do
      let left := stack.back!
      stack := stack.pop
      cv := parentCv left cv false
      totalChunks := totalChunks >>> 1
    stack := stack.push cv
  let lastIdx := numChunks - 1
  let lastOff := lastIdx * 1024
  let lastLen := bs.size - lastOff
  let mut cv := chunkCv bs lastOff lastLen lastIdx.toUInt64 false
  while stack.size > 1 do
    let left := stack.back!
    stack := stack.pop
    cv := parentCv left cv false
  let left := stack.back!
  return wordsToHex (parentCv left cv true)

/-! ## Strict EP1 Frame Decoder -/

private structure DecodedFrame where
  vkBytes : ByteArray
  claimBytes : ByteArray
  proofBytes : ByteArray

private def readU32Le? (bs : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 4 ≤ bs.size then
    let b0 := bs[pos]!.toNat
    let b1 := bs[pos + 1]!.toNat
    let b2 := bs[pos + 2]!.toNat
    let b3 := bs[pos + 3]!.toNat
    some (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
  else none

private def readSlice? (bs : ByteArray) (pos : Nat) : Option (ByteArray × Nat) := do
  let len ← readU32Le? bs pos
  let start := pos + 4
  let stop := start + len
  if stop ≤ bs.size then
    some (bs.extract start stop, stop)
  else none

private def decodeFrame? (bs : ByteArray) : Option DecodedFrame := do
  let (vkBytes, pos1) ← readSlice? bs 0
  let (claimBytes, pos2) ← readSlice? bs pos1
  let (proofBytes, pos3) ← readSlice? bs pos2
  if pos3 == bs.size then
    some { vkBytes, claimBytes, proofBytes }
  else none

private def pushU32Le (b : ByteArray) (n : Nat) : ByteArray :=
  (((b.push (UInt8.ofNat n)).push (UInt8.ofNat (n >>> 8))).push
    (UInt8.ofNat (n >>> 16))).push (UInt8.ofNat (n >>> 24))

private def encodeFrame (vk claim proof : ByteArray) : ByteArray :=
  let b := pushU32Le ByteArray.empty vk.size ++ vk
  let b := pushU32Le b claim.size ++ claim
  pushU32Le b proof.size ++ proof

/-! ## Acceptance Logic & Formatting -/

private def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def formatPreview (bs : ByteArray) : String := Id.run do
  let limit := min 64 bs.size
  let mut parts : Array String := #[]
  for i in [0:limit] do
    let b := bs[i]!
    let s :=
      if b == 0x0a then "\\n"
      else if b == 0x0d then "\\r"
      else if b == 0x09 then "\\t"
      else if b == 0x00 then "\\0"
      else if 0x20 ≤ b && b ≤ 0x7e then String.singleton (Char.ofNat b.toNat)
      else
        let hi := Nat.digitChar (b.toNat / 16)
        let lo := Nat.digitChar (b.toNat % 16)
        s!"\\x{hi}{lo}"
    parts := parts.push s
  return " ".intercalate parts.toList

private def checkAccepted (status : UInt32) (stdoutBytes : ByteArray)
    (writeOk : Bool) : Bool :=
  status == 0 && stdoutBytes == expectedStdout && writeOk

private structure Opts where
  expectedVk? : Option String := none
  expectedClaim? : Option String := none
  allowAnyVk : Bool := false
  allowAnyClaim : Bool := false
  devAllowUnpinned : Bool := false
  releaseMode : Bool := false
  selfTest : Bool := false
  positional : List String := []

private def usage : String :=
  "usage: Scripts/Ep1/Accept.lean [--release] --expected-vk-digest HEX --expected-claim-digest HEX ELF FRAME\n" ++
  "       Scripts/Ep1/Accept.lean --dev-allow-unpinned --allow-any-vk --expected-claim-digest HEX ELF FRAME\n" ++
  "       Scripts/Ep1/Accept.lean --dev-allow-unpinned --allow-any-vk --allow-any-claim ELF FRAME\n" ++
  "       Scripts/Ep1/Accept.lean --self-test"

private def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok { o with positional := o.positional.reverse }
  | "--self-test" :: rest, o => parseArgs rest { o with selfTest := true }
  | "--release" :: rest, o => parseArgs rest { o with releaseMode := true }
  | "--dev-allow-unpinned" :: rest, o => parseArgs rest { o with devAllowUnpinned := true }
  | "--allow-any-vk" :: rest, o => parseArgs rest { o with allowAnyVk := true }
  | "--allow-any-claim" :: rest, o => parseArgs rest { o with allowAnyClaim := true }
  | ["--expected-vk-digest"], _ => .error "--expected-vk-digest requires a 64-hex value"
  | "--expected-vk-digest" :: v :: rest, o =>
    if o.expectedVk?.isSome then .error "duplicate --expected-vk-digest flag"
    else if isHex64 v then parseArgs rest { o with expectedVk? := some v.toLower }
    else .error s!"--expected-vk-digest must be 64 hex chars, got '{v}'"
  | ["--expected-claim-digest"], _ => .error "--expected-claim-digest requires a 64-hex value"
  | "--expected-claim-digest" :: v :: rest, o =>
    if o.expectedClaim?.isSome then .error "duplicate --expected-claim-digest flag"
    else if isHex64 v then parseArgs rest { o with expectedClaim? := some v.toLower }
    else .error s!"--expected-claim-digest must be 64 hex chars, got '{v}'"
  | a :: rest, o =>
    if a.startsWith "--" then .error s!"unknown flag '{a}'"
    else parseArgs rest { o with positional := a :: o.positional }

private def validateRunOpts (o : Opts) (envRelease : Bool := false) : Except String Unit := do
  let isRelease := o.releaseMode || envRelease
  if isRelease && (o.allowAnyVk || o.allowAnyClaim || o.devAllowUnpinned) then
    throw "unpinned flags (--allow-any-*, --dev-allow-unpinned) are forbidden in release mode"
  if (o.allowAnyVk || o.allowAnyClaim) && !o.devAllowUnpinned then
    throw "--allow-any-vk/--allow-any-claim require explicit --dev-allow-unpinned (refused fail-closed by default)"
  if o.allowAnyVk && o.expectedVk?.isSome then
    throw "cannot combine --allow-any-vk with --expected-vk-digest"
  if o.expectedVk?.isNone && !o.allowAnyVk then
    throw "--expected-vk-digest HEX is required (refused fail-closed by default)"
  if o.allowAnyClaim && o.expectedClaim?.isSome then
    throw "cannot combine --allow-any-claim with --expected-claim-digest"
  if o.expectedClaim?.isNone && !o.allowAnyClaim then
    throw "--expected-claim-digest HEX is required (refused fail-closed by default)"

private def selfTest : IO Unit := do
  -- 1. Acceptance verdict checks (including stdin write failure)
  unless checkAccepted 0 (ByteArray.mk #[0x23, 0x31, 0x0a]) true do
    throw <| IO.userError "Ep1Accept self-test rejected valid #1\\n"
  if checkAccepted 0 (ByteArray.mk #[0x23, 0x30, 0x0a]) true then
    throw <| IO.userError "Ep1Accept self-test accepted #0\\n"
  if checkAccepted 1 (ByteArray.mk #[0x23, 0x31, 0x0a]) true then
    throw <| IO.userError "Ep1Accept self-test accepted nonzero exit code"
  if checkAccepted 0 (ByteArray.mk #[0x23, 0x31, 0x0a, 0x20]) true then
    throw <| IO.userError "Ep1Accept self-test accepted trailing byte"
  if checkAccepted 0 (ByteArray.mk #[0x23, 0x31, 0x0a]) false then
    throw <| IO.userError "Ep1Accept self-test accepted despite stdin write failure"

  -- 2. Official BLAKE3 test vectors (empty, "abc", 65 bytes, 1025 bytes, 2049 bytes)
  let hEmpty := blake3Hex ByteArray.empty
  unless hEmpty == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" do
    throw <| IO.userError s!"Ep1Accept BLAKE3(\"\") mismatch: {hEmpty}"
  let hAbc := blake3Hex "abc".toUTF8
  unless hAbc == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" do
    throw <| IO.userError s!"Ep1Accept BLAKE3(\"abc\") mismatch: {hAbc}"
  -- Official BLAKE3 test vector: input_len = 65, bytes[i] = i % 251
  let v65 := ByteArray.mk ((Array.range 65).map fun i => UInt8.ofNat (i % 251))
  let h65 := blake3Hex v65
  unless h65 == "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee" do
    throw <| IO.userError s!"Ep1Accept BLAKE3(seq 65) mismatch: {h65}"
  -- Official BLAKE3 test vector: input_len = 1025 (2 chunks), bytes[i] = i % 251
  let v1025 := ByteArray.mk ((Array.range 1025).map fun i => UInt8.ofNat (i % 251))
  let h1025 := blake3Hex v1025
  unless h1025 == "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444" do
    throw <| IO.userError s!"Ep1Accept BLAKE3(seq 1025) mismatch: {h1025}"
  -- Official BLAKE3 test vector: input_len = 2049 (3 chunks), bytes[i] = i % 251
  let v2049 := ByteArray.mk ((Array.range 2049).map fun i => UInt8.ofNat (i % 251))
  let h2049 := blake3Hex v2049
  unless h2049 == "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030" do
    throw <| IO.userError s!"Ep1Accept BLAKE3(seq 2049) mismatch: {h2049}"
  -- Official BLAKE3 test vector: input_len = 5000 (5 chunks), bytes[i] = i % 251
  let v5000 := ByteArray.mk ((Array.range 5000).map fun i => UInt8.ofNat (i % 251))
  let h5000 := blake3Hex v5000
  unless h5000 == "ee78d92070de3df1c57c37002abf0a6b1a6589acdeef4d8ffac7cf3d9e8f2836" do
    throw <| IO.userError s!"Ep1Accept BLAKE3(seq 5000) mismatch: {h5000}"

  -- 3. Strict EP1 frame decoder tests
  let vk := "vk-data".toUTF8
  let cl := "claim-data".toUTF8
  let pf := "proof-data".toUTF8
  let frame := encodeFrame vk cl pf
  match decodeFrame? frame with
  | some d =>
    unless d.vkBytes == vk && d.claimBytes == cl && d.proofBytes == pf do
      throw <| IO.userError "Ep1Accept frame decode roundtrip mismatch"
  | none =>
    throw <| IO.userError "Ep1Accept rejected valid frame"
  if (decodeFrame? (frame.push 0x00)).isSome then
    throw <| IO.userError "Ep1Accept accepted frame with trailing byte"
  if (decodeFrame? (frame.extract 0 (frame.size - 1))).isSome then
    throw <| IO.userError "Ep1Accept accepted truncated frame"

  -- 4. Fail-closed VK + claim-digest CLI policy checks
  let sampleHex := "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
  match parseArgs ["elf", "frame"] {} >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted missing digests"
  | .error _ => pure ()
  match parseArgs ["--expected-claim-digest", sampleHex, "elf", "frame"] {}
      >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted missing --expected-vk-digest"
  | .error _ => pure ()
  match parseArgs ["--expected-vk-digest", sampleHex, "elf", "frame"] {}
      >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted missing --expected-claim-digest"
  | .error _ => pure ()
  match parseArgs ["--allow-any-vk", "--expected-vk-digest", sampleHex,
      "--expected-claim-digest", sampleHex, "elf", "frame"] {} >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted combined --allow-any-vk and --expected-vk-digest"
  | .error _ => pure ()
  match parseArgs ["--allow-any-claim", "--expected-claim-digest", sampleHex,
      "--expected-vk-digest", sampleHex, "elf", "frame"] {} >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted combined --allow-any-claim and --expected-claim-digest"
  | .error _ => pure ()
  match parseArgs ["--expected-vk-digest", sampleHex,
      "--expected-claim-digest", sampleHex, "elf", "frame"] {} >>= fun o => validateRunOpts o with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"Ep1Accept self-test rejected valid pinned digests: {e}"
  match parseArgs ["--allow-any-vk", "--expected-claim-digest", sampleHex, "elf", "frame"] {}
      >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted --allow-any-vk without --dev-allow-unpinned"
  | .error _ => pure ()
  match parseArgs ["--dev-allow-unpinned", "--allow-any-vk", "--expected-claim-digest", sampleHex, "elf", "frame"] {}
      >>= fun o => validateRunOpts o with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"Ep1Accept self-test rejected valid --dev-allow-unpinned --allow-any-vk: {e}"
  match parseArgs ["--dev-allow-unpinned", "--allow-any-vk", "--allow-any-claim", "elf", "frame"] {}
      >>= fun o => validateRunOpts o with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"Ep1Accept self-test rejected valid --dev-allow-unpinned --allow-any-vk --allow-any-claim: {e}"
  match parseArgs ["--release", "--dev-allow-unpinned", "--allow-any-vk", "--allow-any-claim", "elf", "frame"] {}
      >>= fun o => validateRunOpts o with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted unpinned flags under --release"
  | .error _ => pure ()
  match parseArgs ["--dev-allow-unpinned", "--allow-any-vk", "--allow-any-claim", "elf", "frame"] {}
      >>= fun o => validateRunOpts o true with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted unpinned flags under IX_RELEASE=1"
  | .error _ => pure ()
  match parseArgs ["--expected-vk-digest", sampleHex, "--expected-vk-digest", sampleHex,
      "--expected-claim-digest", sampleHex, "elf", "frame"] {} with
  | .ok _ => throw <| IO.userError "Ep1Accept self-test accepted duplicate --expected-vk-digest"
  | .error _ => pure ()

def run (opts : Opts) (elf frame : String) : IO UInt32 := do
  let envRelease := (← IO.getEnv "IX_RELEASE") == some "1"
  match validateRunOpts opts envRelease with
  | .ok _ => pure ()
  | .error msg =>
    IO.eprintln s!"Scripts/Ep1/Accept.lean: {msg}"
    IO.eprintln usage
    return 2
  if opts.allowAnyVk then
    IO.eprintln "warning: --allow-any-vk disables expected VK binding (non-release dev testing only)"
  if opts.allowAnyClaim then
    IO.eprintln "warning: --allow-any-claim disables expected claim binding (non-release dev testing only)"
  let checkPerms ← IO.Process.output { cmd := "test", args := #["-x", elf, "-a", "-r", frame] }
  unless checkPerms.exitCode == 0 do
    IO.eprintln "Scripts/Ep1/Accept.lean: need an executable ELF and a readable frame"
    return 2
  let frameBytes ← IO.FS.readBinFile (FilePath.mk frame)
  if frameBytes.isEmpty then
    IO.eprintln s!"rejected: {frame} is empty"
    return 1
  let some decoded := decodeFrame? frameBytes
    | do
      IO.eprintln s!"rejected: {frame} is not a valid EP1 frame (truncated or trailing bytes)"
      return 1
  if decoded.vkBytes.isEmpty || decoded.claimBytes.isEmpty || decoded.proofBytes.isEmpty then
    IO.eprintln s!"rejected: {frame} contains an empty vk, claim, or proof segment"
    return 1
  let vkDigest := blake3Hex decoded.vkBytes
  let claimDigest := blake3Hex decoded.claimBytes
  if let some wantVk := opts.expectedVk? then
    unless vkDigest == wantVk do
      IO.eprintln s!"rejected: frame vk_blake3 {vkDigest} does not match --expected-vk-digest {wantVk}"
      return 1
  if let some wantClaim := opts.expectedClaim? then
    unless claimDigest == wantClaim do
      IO.eprintln s!"rejected: frame claim_blake3 {claimDigest} does not match --expected-claim-digest {wantClaim}"
      return 1
  let child ← IO.Process.spawn {
    cmd := elf
    args := #[]
    stdin := .piped
    stdout := .piped
    stderr := .inherit
  }
  let (stdin, child) ← child.takeStdin
  let writeTask ← IO.asTask (do
    try
      stdin.write frameBytes
      stdin.flush
      return (Except.ok () : Except String Unit)
    catch e =>
      return Except.error (toString e))
  let stdoutTask ← IO.asTask child.stdout.readBinToEnd
  let writeRes ← IO.ofExcept writeTask.get
  let status ← child.wait
  let stdoutBytes ← IO.ofExcept stdoutTask.get
  let writeOk := match writeRes with | .ok () => true | .error _ => false
  if checkAccepted status stdoutBytes writeOk then
    IO.println s!"accepted: {elf} exited 0 and printed #1 (vk_blake3={vkDigest}, claim_blake3={claimDigest}, claim_bytes={decoded.claimBytes.size}, proof_bytes={decoded.proofBytes.size})"
    return 0
  else
    let writeNote := match writeRes with
      | .ok () => ""
      | .error err => s!"; stdin write error: {err}"
    IO.eprintln s!"rejected: {elf} exited {status} and printed {formatPreview stdoutBytes}{writeNote} (vk_blake3={vkDigest}, claim_blake3={claimDigest})"
    return 1

end Ep1Accept

def main (args : List String) : IO UInt32 := do
  let opts ← match Ep1Accept.parseArgs args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"Scripts/Ep1/Accept.lean: {msg}"
      IO.eprintln Ep1Accept.usage
      return 2
  if opts.selfTest then
    if !opts.positional.isEmpty then
      IO.eprintln Ep1Accept.usage
      return 2
    Ep1Accept.selfTest
    IO.println "[ep1-accept] self-test passed."
    return 0
  match opts.positional with
  | [elf, frame] => Ep1Accept.run opts elf frame
  | _ =>
    IO.eprintln Ep1Accept.usage
    return 2
