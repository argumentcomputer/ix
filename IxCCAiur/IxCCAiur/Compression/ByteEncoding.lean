import IxCCAiur.Compression.StarkWire

open StarkWire
open scoped Ix.Circuit

namespace CompressionByteEncoding

/-- Extracting each half as a word bounds the dividend used for its four bytes. -/
@[circuit_inline] def splitBytes (v : Nat) : U64Bytes :=
  u64OfTwoU32 (UInt32.ofNat v) (UInt32.ofNat (v >>> 32))

private theorem byte_of_mod_32 (v d rest : Nat) (h : d * (256 * rest) = 2^32) :
    v / d % 256 = (v % 2^32) / d % 256 := by
  rw [← h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.dvd_mul_right 256 rest

private theorem high_byte (v d rest : Nat) (h : d * (256 * rest) = 2^32) :
    v / (2^32 * d) % 256 = (v / 2^32 % 2^32) / d % 256 := by
  rw [← Nat.div_div_eq_div_mul]
  exact byte_of_mod_32 (v / 2^32) d rest h

theorem u64BytesOfNat_eq_splitBytes (v : Nat) : u64BytesOfNat v = splitBytes v := by
  simp only [u64BytesOfNat, splitBytes, u64OfTwoU32, U64Bytes.mk.injEq, UInt32.toNat_ofNat',
    byteOf_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact byte_of_mod_32 v 256 65536 (by decide)
  · exact byte_of_mod_32 v 65536 256 (by decide)
  · exact byte_of_mod_32 v 16777216 1 (by decide)
  · simp
  · exact high_byte v 256 65536 (by decide)
  · exact high_byte v 65536 256 (by decide)
  · exact high_byte v 16777216 1 (by decide)

end CompressionByteEncoding
