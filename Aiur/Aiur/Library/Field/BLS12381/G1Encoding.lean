import Aiur.Library.Field.BLS12381.G1

/-! Canonical compressed BLS12-381 G1 pairs as six little-endian 128-bit scalar
chunks (three 16-byte chunks per 48-byte compressed point). Byte membership and
recomposition enforce the chunk bound before point decoding. -/
namespace Aiur.Library.Field.BLS12381.G1Encoding
open Aiur

theorem chunk_bound : 2^128 < BLS12381.modulus := by decide

def dependencies : Modules.Program Nat := G1.dependencies.append G1.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381G1Encoding {
  type Point = BLS12381G1::Point;
  inline fn pack(bytes: [Field; 16]) -> Field {
    BLS12381Fq::byte(bytes[0]);
    BLS12381Fq::byte(bytes[1]);
    BLS12381Fq::byte(bytes[2]);
    BLS12381Fq::byte(bytes[3]);
    BLS12381Fq::byte(bytes[4]);
    BLS12381Fq::byte(bytes[5]);
    BLS12381Fq::byte(bytes[6]);
    BLS12381Fq::byte(bytes[7]);
    BLS12381Fq::byte(bytes[8]);
    BLS12381Fq::byte(bytes[9]);
    BLS12381Fq::byte(bytes[10]);
    BLS12381Fq::byte(bytes[11]);
    BLS12381Fq::byte(bytes[12]);
    BLS12381Fq::byte(bytes[13]);
    BLS12381Fq::byte(bytes[14]);
    BLS12381Fq::byte(bytes[15]);
    1 * bytes[0] + 256 * bytes[1] + 65536 * bytes[2] + 16777216 * bytes[3] + 4294967296 * bytes[4] + 1099511627776 * bytes[5] + 281474976710656 * bytes[6] + 72057594037927936 * bytes[7] + 18446744073709551616 * bytes[8] + 4722366482869645213696 * bytes[9] + 1208925819614629174706176 * bytes[10] + 309485009821345068724781056 * bytes[11] + 79228162514264337593543950336 * bytes[12] + 20282409603651670423947251286016 * bytes[13] + 5192296858534827628530496329220096 * bytes[14] + 1329227995784915872903807060280344576 * bytes[15]
  }
  fn chunk_bytes(value: Field) -> [Field; 16] {
    let bytes = hint::<[Field; 16]>("bls12_381.g1.u128_bytes", value);
    assert_eq!(pack(bytes), value, "canonical 128-bit chunk");
    bytes
  }
  fn from_chunks(chunks: [Field; 6]) -> (Point, Point) {
    let a0 = chunk_bytes(chunks[0]); let a1 = chunk_bytes(chunks[1]); let a2 = chunk_bytes(chunks[2]);
    let b0 = chunk_bytes(chunks[3]); let b1 = chunk_bytes(chunks[4]); let b2 = chunk_bytes(chunks[5]);
    let p0 = BLS12381G1::from_bytes([
      a0[0], a0[1], a0[2], a0[3], a0[4], a0[5], a0[6], a0[7], a0[8], a0[9], a0[10], a0[11], a0[12], a0[13], a0[14], a0[15],
      a1[0], a1[1], a1[2], a1[3], a1[4], a1[5], a1[6], a1[7], a1[8], a1[9], a1[10], a1[11], a1[12], a1[13], a1[14], a1[15],
      a2[0], a2[1], a2[2], a2[3], a2[4], a2[5], a2[6], a2[7], a2[8], a2[9], a2[10], a2[11], a2[12], a2[13], a2[14], a2[15]]);
    let p1 = BLS12381G1::from_bytes([
      b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7], b0[8], b0[9], b0[10], b0[11], b0[12], b0[13], b0[14], b0[15],
      b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7], b1[8], b1[9], b1[10], b1[11], b1[12], b1[13], b1[14], b1[15],
      b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7], b2[8], b2[9], b2[10], b2[11], b2[12], b2[13], b2[14], b2[15]]);
    (p0, p1)
  }
  fn to_chunks(a: Point, b: Point) -> [Field; 6] {
    let x = BLS12381G1::to_bytes(a); let y = BLS12381G1::to_bytes(b);
    [pack([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15]]),
     pack([x[16], x[17], x[18], x[19], x[20], x[21], x[22], x[23], x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31]]),
     pack([x[32], x[33], x[34], x[35], x[36], x[37], x[38], x[39], x[40], x[41], x[42], x[43], x[44], x[45], x[46], x[47]]),
     pack([y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7], y[8], y[9], y[10], y[11], y[12], y[13], y[14], y[15]]),
     pack([y[16], y[17], y[18], y[19], y[20], y[21], y[22], y[23], y[24], y[25], y[26], y[27], y[28], y[29], y[30], y[31]]),
     pack([y[32], y[33], y[34], y[35], y[36], y[37], y[38], y[39], y[40], y[41], y[42], y[43], y[44], y[45], y[46], y[47]])]
  }
}
⟧

def program : Modules.Program BLS12381.F := (dependencies.append declarations).toField BLS12381.F
end Aiur.Library.Field.BLS12381.G1Encoding
