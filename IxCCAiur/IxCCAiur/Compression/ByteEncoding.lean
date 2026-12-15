import IxCCAiur.Compression.StarkWire

open StarkWire
open scoped Ix.Circuit

namespace CompressionByteEncoding

/-- Extracting each half as a word bounds the dividend used for its four bytes. -/
@[circuit_inline] def splitBytes (v : Nat) : U64Bytes :=
  let w := UInt64.ofNat v
  u64OfTwoU32 w.toUInt32 (w >>> 32).toUInt32

private theorem lo_toNat (v : Nat) :
    (UInt64.ofNat v).toUInt32.toNat = v % 2^32 := by
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_ofNat']
  exact Nat.mod_mod_of_dvd v (by decide : 2^32 ∣ 2^64)

private theorem hi_toNat (v : Nat) :
    ((UInt64.ofNat v) >>> 32).toUInt32.toNat = v / 2^32 % 2^32 := by
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
  have hmod : (32 : UInt64).toNat % 64 = 32 := by decide
  have h64 : (2^64 : Nat) = 2^32 * 2^32 := by decide
  rw [hmod, Nat.shiftRight_eq_div_pow, h64, Nat.mod_mul_right_div_self, Nat.mod_mod]

private theorem byte_of_mod_32 (v d rest : Nat) (h : d * (256 * rest) = 2^32) :
    v / d % 256 = (v % 2^32) / d % 256 := by
  rw [← h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.dvd_mul_right 256 rest

private theorem high_byte (v d rest : Nat) (h : d * (256 * rest) = 2^32) :
    v / (2^32 * d) % 256 = (v / 2^32 % 2^32) / d % 256 := by
  rw [← Nat.div_div_eq_div_mul]
  exact byte_of_mod_32 (v / 2^32) d rest h

theorem u64BytesOfNat_eq_splitBytes (v : Nat) : u64BytesOfNat v = splitBytes v := by
  simp only [u64BytesOfNat, splitBytes, u64OfTwoU32, U64Bytes.mk.injEq, lo_toNat, hi_toNat,
    byteOf_eq, Nat.div_div_eq_div_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact byte_of_mod_32 v 256 65536 (by decide)
  · exact byte_of_mod_32 v 65536 256 (by decide)
  · exact byte_of_mod_32 v 16777216 1 (by decide)
  · simp
  · exact high_byte v 256 65536 (by decide)
  · exact high_byte v 65536 256 (by decide)
  · exact high_byte v 16777216 1 (by decide)

/-- info: 'CompressionByteEncoding.u64BytesOfNat_eq_splitBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u64BytesOfNat_eq_splitBytes

end CompressionByteEncoding
