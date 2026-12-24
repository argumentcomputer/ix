import Aiur.Modules.Frontend
import Aiur.Library.Blake2b512
import Aiur.Library.Field.GoldilocksExt5
import Aiur.Library.Field.Goldilocks

/-! # MultiStark Protocol `v7` In-Circuit Verifier Primitives

Combines `Aiur.Library.Blake2b512` (RFC 7693 `BLAKE2b-512` reusing existing `UInt8`
lookup tables) and `Aiur.Library.Field.GoldilocksExt5` (`Goldilocks^5 = Fp[X]/(X^5 - 3)`
14-mul split-Karatsuba + hinted inverse) to provide Protocol `v7` in-circuit:
- 64-byte (`Digest64 = [UInt64::U64; 8]`) domain-separated Merkle compression and
  Merkle authentication-path verification (`MmcsV7`),
- Fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir squeezing &
  `GoldilocksExt5` challenge sampling (`TranscriptV7`),
- Out-of-domain Stage-1 pinning (`z_0`) quotient and evaluation helpers.
-/
namespace MultiStark.V7
open Aiur

def dependencies : Modules.Program Nat :=
  Aiur.Library.Blake2b512.dependencies
    |>.append Aiur.Library.Blake2b512.declarations
    |>.append Aiur.Library.Field.GoldilocksExt5.declarations
    |>.append Aiur.Library.Field.Goldilocks.declarations

def primitives : Modules.Program Nat := aiur_library% dependencies ⟦
module V7Primitives {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  -- Check equality of two 64-byte `BLAKE2b-512` digests word-by-word.
  fn digest64_eq(a: Digest64, b: Digest64) -> Field {
    let e0 = UInt64::eq(a[0], b[0]);
    let e1 = UInt64::eq(a[1], b[1]);
    let e2 = UInt64::eq(a[2], b[2]);
    let e3 = UInt64::eq(a[3], b[3]);
    let e4 = UInt64::eq(a[4], b[4]);
    let e5 = UInt64::eq(a[5], b[5]);
    let e6 = UInt64::eq(a[6], b[6]);
    let e7 = UInt64::eq(a[7], b[7]);
    Fields::is_zero(8 - (e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7))
  }

  -- Domain-separated 2-to-1 Protocol `v7` Merkle node compression
  -- (`personal = "ix/v7/merkle/nd\0"`, single 128-byte BLAKE2b compression).
  fn v7_merkle_compress(left: Digest64, right: Digest64) -> Digest64 {
    Blake2b512::compress_pair(Blake2b512::v7_merkle_compress_init(), left, right)
  }

  -- Step one level up a binary `BLAKE2b-512` Merkle authentication path:
  -- `dir = 0` means `curr` is left child, `dir = 1` means `curr` is right child.
  fn v7_merkle_step(curr: Digest64, sibling: Digest64, dir: Field) -> Digest64 {
    match dir {
      0 => { v7_merkle_compress(curr, sibling) },
      _ => { v7_merkle_compress(sibling, curr) },
    }
  }

  -- Protocol `v7` batch-mode counter-squeeze block:
  -- `H_sqz_bt(round_le || state[0..7] || ctr_le)` (80-byte single compression),
  -- yielding 8 `U64` words (enough for a full `Ext5` challenge in 1 compression!).
  fn v7_batch_squeeze_block(round_w: U64, state: Digest64, ctr_w: U64) -> Digest64 {
    Blake2b512::v7_squeeze_block(Blake2b512::v7_fs_sqz_bt_init(), round_w, state, ctr_w)
  }

  -- Fast-path `Goldilocks^5` challenge extraction from a single counter-mode
  -- squeeze block when the first 5 words are canonical (`< p`, probability
  -- `>= 1 - 5 * 2^-32`), matching `Blake2b512V7Challenger::sample_algebra_element`.
  fn v7_ext5_from_squeeze_block(words: Digest64) -> Ext5 {
    [
      Goldilocks::gl_from_bytes(words[0]),
      Goldilocks::gl_from_bytes(words[1]),
      Goldilocks::gl_from_bytes(words[2]),
      Goldilocks::gl_from_bytes(words[3]),
      Goldilocks::gl_from_bytes(words[4])
    ]
  }

  -- Sample a Protocol `v7` `Goldilocks^5` challenge at `(round_w, state, ctr_w)`.
  fn v7_batch_sample_ext5(round_w: U64, state: Digest64, ctr_w: U64) -> Ext5 {
    let words = v7_batch_squeeze_block(round_w, state, ctr_w);
    v7_ext5_from_squeeze_block(words)
  }

  -- One DEEP / Stage-1 pinning quotient contribution:
  -- `acc + weight * (claimed - opened) * inv_denom` in `Goldilocks^5`.
  inline fn v7_deep_accum(acc: Ext5, weight: Ext5, claimed: Ext5, opened: Ext5, inv_denom: Ext5) -> Ext5 {
    let diff = GoldilocksExt5::eg5_sub(claimed, opened);
    let term = GoldilocksExt5::eg5_mul(GoldilocksExt5::eg5_mul(weight, diff), inv_denom);
    GoldilocksExt5::eg5_add(acc, term)
  }
}
⟧

end MultiStark.V7
