import Aiur.Modules.Frontend
import MultiStark.Modules.V7.TranscriptV7

/-! # Protocol `v7` / `v7-zk` Single-Block `128 B` `BLAKE2b-512` Merkle Module (`MmcsV7`)

Matches `Ix.Cert.V7.Transcript` and `IxCC.Verifiers.CertiFriV7Verify`:
- Single-block `128 B` 2-to-1 compression (`left[64] || right[64]`) under
  `init_v7_merkle_compress` (`F9 00`) or `init_v7zk_merkle_compress` (`F9 02`).
- Transparent `F9 00` leaf hashing (`saltBytes = 0`, single `80 B` block under
  `init_v7_merkle_leaf`).
- ZK `F9 02` leaf hashing (`saltBytes = 64`, exact 2-block `144 B` RFC 7693 absorption
  under `init_v7zk_merkle_leaf`).
-/

namespace MultiStark.V7

open Aiur

def mmcsV7Deps : Modules.Program Nat :=
  dependencies.append primitives |>.append transcriptV7

def mmcsV7 : Modules.Program Nat := aiur_library% mmcsV7Deps ⟦
module MmcsV7 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Block128 = [U64; 16];
  type Ext5 = [Field; 5];

  -- Single-block `128 B` `BLAKE2b-512` Merkle node compression (`MmcsV7::mmcs_compress` oracle gate).
  fn mmcs_compress(left: Digest64, right: Digest64, is_zk: Field) -> Digest64 {
    let init_h = match is_zk {
      0 => { TranscriptV7::init_v7_merkle_compress() },
      _ => { TranscriptV7::init_v7zk_merkle_compress() },
    };
    Blake2b512::compress_pair(init_h, left, right)
  }

  -- Transparent `F9 00` pair leaf hash (`y0[40] || y1[40]`, 80 bytes, single compression).
  fn leaf_hash_pair(y0: [U64; 5], y1: [U64; 5]) -> Digest64 {
    let blk: Block128 = [
      y0[0], y0[1], y0[2], y0[3], y0[4],
      y1[0], y1[1], y1[2], y1[3], y1[4],
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO
    ];
    let t80: U64 = [UInt8::BYTE_80, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                    UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    Blake2b512::compress(TranscriptV7::init_v7_merkle_leaf(), blk, t80, UInt64::ZERO, 1)
  }

  -- ZK `F9 02` salted pair leaf hash (`y0[40] || y1[40] || salt[64]`, 144 bytes = 128 + 16).
  fn leaf_hash_pair_zk(y0: [U64; 5], y1: [U64; 5], salt: Digest64) -> Digest64 {
    let blk0: Block128 = [
      y0[0], y0[1], y0[2], y0[3], y0[4],
      y1[0], y1[1], y1[2], y1[3], y1[4],
      salt[0], salt[1], salt[2], salt[3], salt[4], salt[5]
    ];
    let t128: U64 = [UInt8::BYTE_128, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let h1 = Blake2b512::compress(TranscriptV7::init_v7zk_merkle_leaf(), blk0, t128, UInt64::ZERO, 0);
    let blk1: Block128 = [
      salt[6], salt[7],
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO
    ];
    let t144: U64 = [UInt8::BYTE_144, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    Blake2b512::compress(h1, blk1, t144, UInt64::ZERO, 1)
  }

  -- Step one level up a binary `BLAKE2b-512` Merkle path (`dir ∈ {0, 1}`).
  fn mmcs_step(curr: Digest64, sibling: Digest64, dir: Field, is_zk: Field) -> Digest64 {
    assert_eq!(dir * (dir - 1), 0);
    match dir {
      0 => { mmcs_compress(curr, sibling, is_zk) },
      _ => { mmcs_compress(sibling, curr, is_zk) },
    }
  }

  -- Assert two `Digest64` values are equal word-for-word.
  fn assert_digest64_eq(a: Digest64, b: Digest64) -> Field {
    assert_eq!(V7Primitives::digest64_eq(a, b), 1);
    1
  }
}
⟧

end MultiStark.V7
