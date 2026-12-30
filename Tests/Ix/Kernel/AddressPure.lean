import LSpec
import Ix.Address
import Ix.Address.Pure
import Ix.Address.Admission
import Ix.Address.LegacyBlake3
import Lean.Compiler.ImplementedByAttr

/-! # Pure `B2M16` `Address` & zero-`@[implemented_by]` admission hash

`Address.b2m16Pure`, `Address.b2m16`, and `Address.admissionHash` are all
definitionally pure `B2M16` (`BLAKE2b-512` 64-byte Merkle-16) with zero
`@[implemented_by]` substitution on `Address.admissionHash`.

Legacy `AddressV05.blake3Pure` and `AddressV05.blake3` (32-byte BLAKE3) are
also differential-checked across block and chunk boundaries for `v0.5`
migration archives. -/

namespace Tests.Ix.Kernel.AddressPure

private def pattern (n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => (i.val % 251).toUInt8⟩

/-- Deterministic LCG pseudo-random byte array for differential fuzzing. -/
private def prngBytes (seed len : Nat) : ByteArray := Id.run do
  let mut s : UInt64 := seed.toUInt64 * 6364136223846793005 + 1442695040888963407
  let mut arr : Array UInt8 := Array.mkEmpty len
  for _ in [:len] do
    s := s * 6364136223846793005 + 1442695040888963407
    arr := arr.push (s >>> 56).toUInt8
  return ⟨arr⟩

private def agreeBytes (bs : ByteArray) : Bool :=
  Address.b2m16Pure bs == Address.b2m16 bs &&
    Address.admissionHash bs == Address.b2m16Pure bs &&
    (Address.admissionHash bs).hash.size == 64 &&
    AddressV05.blake3Pure bs == AddressV05.blake3 bs

private def agree (n : Nat) : Bool :=
  agreeBytes (pattern n)

def suite : LSpec.Spec := do
  itBool "b2m16Pure agrees with b2m16 on empty input"
    (Address.b2m16Pure ⟨#[]⟩ == Address.b2m16 ⟨#[]⟩)
  itBool "b2m16Pure agrees with b2m16 on Hello"
    (Address.b2m16Pure "Hello".toUTF8 == Address.b2m16 "Hello".toUTF8)
  itBool "admissionHash agrees with b2m16Pure on empty input"
    (Address.admissionHash ⟨#[]⟩ == Address.b2m16Pure ⟨#[]⟩)
  itBool "AddressV05.blake3Pure empty vector"
    (toString (AddressV05.blake3Pure ⟨#[]⟩) ==
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")
  -- Block (64 B / 128 B), chunk (1024 B), and multi-chunk Merkle tree boundaries
  itBool "block, chunk, and multi-chunk Merkle boundaries agree"
    ([0, 1, 2, 31, 32, 63, 64, 65, 127, 128, 129, 511, 512,
      1023, 1024, 1025, 2047, 2048, 2049, 3072, 4095, 4096, 4097,
      7168, 8191, 8192, 8193, 16384].all agree)
  -- Deterministic pseudo-random differential vectors across block & multi-chunk sizes
  itBool "deterministic PRNG differential vectors across block & multi-chunk sizes agree"
    ([(1, 0), (2, 17), (3, 63), (4, 64), (5, 65), (6, 255), (7, 1023),
      (8, 1024), (9, 1025), (10, 2048), (11, 3073), (12, 4096),
      (13, 6144), (14, 8192), (15, 12289), (16, 16385)].all
      (fun (seed, len) => agreeBytes (prngBytes seed len)))

end Tests.Ix.Kernel.AddressPure

-- Address.admissionHash MUST have zero @[implemented_by] substitution!
run_cmd do
  if let some impl := Lean.Compiler.getImplementedBy? (← Lean.getEnv) ``Address.admissionHash then
    throwError s!"Address.admissionHash unexpectedly has @[implemented_by {impl}]"
