import Ix.Address
import Ix.Address.Pure
import Ix.Address.Admission
import Lean.Compiler.ImplementedByAttr

/-! # Pure and Rust BLAKE3 agreement on `Address`

`Address.blake3Pure` (the pure Lean implementation) and `Address.blake3` (the
Rust backend) must agree. The Blake3 package tests the two implementations
against each other at block and tree boundaries; these checks cover the
`Address` wrappers on the empty input, a short string, and lengths around the
64-byte block and 1024-byte chunk boundaries. They run at elaboration time,
which needs the Blake3 package's precompiled backend.

The admission hash `Address.admissionHash` is `Address.blake3Pure` for every
theorem and executes as `Address.blake3`; the owner-approved assumption that
licenses that substitution is this agreement, so it is checked here on the
admission hash as executed too. -/

private def pattern (n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => (i.val % 251).toUInt8⟩

/-- Deterministic LCG pseudo-random byte array for differential fuzzing of `Address.blake3Pure`
against Rust `Address.blake3` and `Address.admissionHash`. -/
private def prngBytes (seed len : Nat) : ByteArray := Id.run do
  let mut s : UInt64 := seed.toUInt64 * 6364136223846793005 + 1442695040888963407
  let mut arr : Array UInt8 := Array.mkEmpty len
  for _ in [:len] do
    s := s * 6364136223846793005 + 1442695040888963407
    arr := arr.push (s >>> 56).toUInt8
  return ⟨arr⟩

private def agreeBytes (bs : ByteArray) : Bool :=
  Address.blake3Pure bs == Address.blake3 bs &&
    Address.admissionHash bs == Address.blake3Pure bs

private def agree (n : Nat) : Bool :=
  agreeBytes (pattern n)

#guard Address.blake3Pure ⟨#[]⟩ == Address.blake3 ⟨#[]⟩
#guard Address.blake3Pure "Hello".toUTF8 == Address.blake3 "Hello".toUTF8
#guard toString (Address.blake3Pure ⟨#[]⟩) ==
  "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard toString (Address.admissionHash ⟨#[]⟩) ==
  "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
-- Block (64 B), chunk (1024 B), and multi-chunk Merkle tree boundaries up to 16 KiB
#guard [0, 1, 2, 31, 32, 63, 64, 65, 127, 128, 129, 511, 512,
        1023, 1024, 1025, 2047, 2048, 2049, 3072, 4095, 4096, 4097,
        7168, 8191, 8192, 8193, 16384].all agree
-- Deterministic pseudo-random differential vectors across block & multi-chunk sizes
#guard [(1, 0), (2, 17), (3, 63), (4, 64), (5, 65), (6, 255), (7, 1023),
        (8, 1024), (9, 1025), (10, 2048), (11, 3073), (12, 4096),
        (13, 6144), (14, 8192), (15, 12289), (16, 16385)].all
  (fun (seed, len) => agreeBytes (prngBytes seed len))
-- the executed admission hash is the Rust backend's
run_cmd do
  unless Lean.Compiler.getImplementedBy? (← Lean.getEnv) ``Address.admissionHash == some ``Address.blake3 do
    throwError "Address.admissionHash does not execute as Address.blake3"
