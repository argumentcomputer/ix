import Aiur.Modules.Frontend
import Aiur.Library.U8
import Aiur.Library.U64
import Aiur.Library.U32.Goldilocks
import Aiur.Library.List
import Aiur.Library.Field
import Aiur.Library.Bytes
import Aiur.Library.Field.Goldilocks
import Aiur.Library.Field.GoldilocksExt5
import Aiur.Library.Blake2b512
import MultiStark.Modules.V7.Primitives

/-! # In-Kernel `2^28`-Row `hRoot` Circuit (`MultiStark.FixedRootCircuit`)

Compact sharded AIR (`4,096 × 2^16 = 2^28` rows) implementing Protocol `v7` / `v7-zk`
fixed-trace root verification:
1. Arbitrary-width 16-column slab chaining (`slab_absorb_chain`) and finalization under RFC 7693
   `BLAKE2b-512` (`128 B` blocks, initialized deterministically from `v7_merkle_leaf_init` /
   `v7_zk_merkle_leaf_init` with exact 128-bit byte-counter carry propagation `counter_add_u8`),
2. Protocol `v7-zk` **64-byte `Salt64` (`[U64; 8]`)** salted leaf finalization (`slab_finish_zk`,
   `verify_fixed_root_shard_zk` — matching `Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs`
   `payload || salt_64B` byte-stream packing for **ALL** matrix widths `width ≥ 0`, including
   partial trailing slabs `rem_cols = width % 16 ∈ {0..15}` where salt words pack into the
   remainder of the last payload block and spill cleanly into an overflow block for `rem_cols ≥ 9`,
   NEVER retired 16-byte RFC 7693 salt or 32-byte `v6` `Salt32`),
3. Single-block `128 B` `BLAKE2b-512` Merkle frontier folding (`frontier_fold_step` under
   `"ix/v7/merkle/nd\0"` and `frontier_fold_step_zk` under `"ix/v7zk/mrk/nd\0\0"`, `dir ∈ {0, 1}`),
4. $O(N)$ Schwartz–Zippel barycentric LDE evaluation check at $\zeta \in \mathbb{F}_p^5$,
5. Kernel-checked static AST binding (`fixedRootCircuitMatchesShape`) tying `fixedRootShape`
   directly to the constants, type alias widths, and entry functions of `circuitModule`
   (`FixedRootAir`), and `< 1s` `decide +kernel` bootstrap predicate `fixedRootVkOk`
   (zero `native_decide`).

### Honest Scope Boundary for `fixedRootVkOk`
`fixedRootVkOk` checks **static shape and circuit-AST compatibility ONLY**: that `fixedRootShape`
satisfies the locked `4,096 × 2^16 = 2^28`-row `BLAKE2b-512` + `Fp^5` + `64 B` `Salt64` +
`qpow = 28` geometry AND matches the constants, type widths, and function declarations of
`circuitModule` (`FixedRootAir`). It does **NOT** verify a STARK proof, authenticate a runtime
verifying-key commitment digest, or discharge `hRoot` by itself.
-/

namespace MultiStark.FixedRootCircuit

open Aiur

abbrev modulus := Library.U32.Goldilocks.modulus
abbrev F := Library.U32.Goldilocks.F

/-- Exact sharded geometry for the in-kernel `2^28`-row `hRoot` / `hRoot_zk` circuit,
including the Protocol `v7-zk` 64-byte leaf salt width (`zkSaltBytes = 64`). -/
structure FixedRootShape where
  logNumShards : Nat
  logShardRows : Nat
  slabCols : Nat
  extDegree : Nat
  digestBytes : Nat
  zkSaltBytes : Nat := 64
  queryPowBits : Nat
  deriving BEq, DecidableEq, Repr

/-- Canonical `4,096 × 2^16 = 2^28`-row, 16-column `BLAKE2b-512` + `Fp^5` + `64 B` `Salt64` shape. -/
def fixedRootShape : FixedRootShape :=
  { logNumShards := 12
    logShardRows := 16
    slabCols := 16
    extDegree := 5
    digestBytes := 64
    zkSaltBytes := 64
    queryPowBits := 28 }

def fixedRootNumShards : Nat := 2 ^ fixedRootShape.logNumShards
def fixedRootShardRows : Nat := 2 ^ fixedRootShape.logShardRows
def fixedRootTotalRows : Nat := fixedRootNumShards * fixedRootShardRows
def fixedRootSlabCols : Nat := fixedRootShape.slabCols
def fixedRootZkSaltBytes : Nat := fixedRootShape.zkSaltBytes

theorem fixedRootNumShards_eq : fixedRootNumShards = 4096 := by decide +kernel
theorem fixedRootShardRows_eq : fixedRootShardRows = 65536 := by decide +kernel
theorem fixedRootTotalRows_eq : fixedRootTotalRows = 2 ^ 28 := by decide +kernel
theorem fixedRootZkSaltBytes_eq : fixedRootZkSaltBytes = 64 := by decide +kernel

/-- Formal Aiur module implementing 16-column `BLAKE2b-512` slab hashing, Protocol `v7-zk`
64-byte `Salt64` leaf finalization, Merkle frontier folding, and $O(N)$ Schwartz–Zippel
barycentric LDE check at $\zeta \in \mathbb{F}_p^5$. -/
def circuitModule : Modules.Program Nat := aiur_library% (MultiStark.V7.dependencies.append MultiStark.V7.primitives) ⟦
module FixedRootAir {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Salt64 = [U64; 8];
  type Block128 = [U64; 16];
  type Ext5 = [Field; 5];

  const NUM_SHARDS: Field = 4096;
  const SHARD_ROWS: Field = 65536;
  const SLAB_COLS: Field = 16;
  const EXT_DEGREE: Field = 5;
  const DIGEST_BYTES: Field = 64;
  const ZK_SALT_BYTES: Field = 64;
  const QUERY_POW_BITS: Field = 28;

  -- Protocol `v7-zk` Merkle leaf initial chaining state (`personal = "ix/v7zk/mrk/lf\0\0"`),
  -- matching `Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkMerkleLeaf.initState` bit-for-bit.
  inline fn v7_zk_merkle_leaf_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
      [UInt8::BYTE_20, UInt8::BYTE_83, UInt8::BYTE_21, UInt8::BYTE_60, UInt8::BYTE_117, UInt8::BYTE_171, UInt8::BYTE_224, UInt8::BYTE_91]
    ]
  }

  -- Protocol `v7-zk` Merkle internal-node initial chaining state (`personal = "ix/v7zk/mrk/nd\0\0"`),
  -- matching `Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkMerkleCompress.initState` bit-for-bit.
  inline fn v7_zk_merkle_compress_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
      [UInt8::BYTE_20, UInt8::BYTE_83, UInt8::BYTE_21, UInt8::BYTE_60, UInt8::BYTE_119, UInt8::BYTE_169, UInt8::BYTE_224, UInt8::BYTE_91]
    ]
  }

  inline fn u64_of_u8(b: U8) -> U64 {
    [b, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]
  }

  -- Exact 128-bit BLAKE2b byte counter increment `(t_lo, t_hi) + delta` propagating the 64-bit
  -- carry into `t_hi` and failing closed on 128-bit overflow.
  fn counter_add_u8(t_lo: U64, t_hi: U64, delta: U8) -> (U64, U64) {
    let (next_lo, carry) = UInt64::add(t_lo, u64_of_u8(delta));
    let (next_hi, overflow) = UInt64::add(t_hi, u64_of_u8(carry));
    assert_eq!(UInt8::to_field(overflow), 0);
    (next_lo, next_hi)
  }

  -- Absorb one full 16-column (128-byte) slab into a row's running `BLAKE2b-512` state.
  fn slab_absorb(h: Digest64, cols: Block128, t_lo: U64, t_hi: U64) -> Digest64 {
    Blake2b512::compress(h, cols, t_lo, t_hi, 0)
  }

  -- Deterministically chain every full 16-column (128-byte) prefix slab from `(h, t_lo, t_hi)`
  -- via `slab_absorb`, advancing the 128-bit byte counter by 128 bytes per slab with carry.
  fn slab_absorb_chain(
    h: Digest64,
    t_lo: U64,
    t_hi: U64,
    prefix_slabs: Lists::List<Block128>
  ) -> (Digest64, U64, U64) {
    match *(prefix_slabs) {
      Lists::Node::Nil => { (h, t_lo, t_hi) },
      Lists::Node::Cons(blk, rest) => {
        let (next_t_lo, next_t_hi) = counter_add_u8(t_lo, t_hi, UInt8::BYTE_128);
        let next_h = slab_absorb(h, blk, next_t_lo, next_t_hi);
        slab_absorb_chain(next_h, next_t_lo, next_t_hi, rest)
      },
    }
  }

  -- Enforce canonical zero-padding on all trailing words `cols[active_cols..15]` for
  -- `active_cols ∈ {0..16}` (rejecting any out-of-range `active_cols` fail-closed).
  fn assert_tail_zero_padded(cols: Block128, active_cols: Field) -> Field {
    let z0 = UInt64::is_zero(cols[0]);
    let z1 = UInt64::is_zero(cols[1]);
    let z2 = UInt64::is_zero(cols[2]);
    let z3 = UInt64::is_zero(cols[3]);
    let z4 = UInt64::is_zero(cols[4]);
    let z5 = UInt64::is_zero(cols[5]);
    let z6 = UInt64::is_zero(cols[6]);
    let z7 = UInt64::is_zero(cols[7]);
    let z8 = UInt64::is_zero(cols[8]);
    let z9 = UInt64::is_zero(cols[9]);
    let z10 = UInt64::is_zero(cols[10]);
    let z11 = UInt64::is_zero(cols[11]);
    let z12 = UInt64::is_zero(cols[12]);
    let z13 = UInt64::is_zero(cols[13]);
    let z14 = UInt64::is_zero(cols[14]);
    let z15 = UInt64::is_zero(cols[15]);
    let ok = match active_cols {
      0 => { Fields::is_zero(16 - (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      1 => { Fields::is_zero(15 - (z1 + z2 + z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      2 => { Fields::is_zero(14 - (z2 + z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      3 => { Fields::is_zero(13 - (z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      4 => { Fields::is_zero(12 - (z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      5 => { Fields::is_zero(11 - (z5 + z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      6 => { Fields::is_zero(10 - (z6 + z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      7 => { Fields::is_zero(9 - (z7 + z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      8 => { Fields::is_zero(8 - (z8 + z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      9 => { Fields::is_zero(7 - (z9 + z10 + z11 + z12 + z13 + z14 + z15)) },
      10 => { Fields::is_zero(6 - (z10 + z11 + z12 + z13 + z14 + z15)) },
      11 => { Fields::is_zero(5 - (z11 + z12 + z13 + z14 + z15)) },
      12 => { Fields::is_zero(4 - (z12 + z13 + z14 + z15)) },
      13 => { Fields::is_zero(3 - (z13 + z14 + z15)) },
      14 => { Fields::is_zero(2 - (z14 + z15)) },
      15 => { z15 },
      16 => { 1 },
      _ => { 0 },
    };
    assert_eq!(ok, 1);
    1
  }

  -- Map transparent final-block column count `final_cols ∈ {0..16}` to exact byte length
  -- `8 * final_cols`, enforcing RFC 7693's rule that `final_cols == 0` is valid iff
  -- `num_full_slabs == 0` (i.e., `width == 0`, no trailing empty block after full blocks).
  fn transparent_final_bytes(final_cols: Field, num_full_slabs: Field) -> U8 {
    match final_cols {
      0 => { assert_eq!(num_full_slabs, 0); UInt8::BYTE_0 },
      1 => { UInt8::BYTE_8 },
      2 => { UInt8::BYTE_16 },
      3 => { UInt8::BYTE_24 },
      4 => { UInt8::BYTE_32 },
      5 => { UInt8::BYTE_40 },
      6 => { UInt8::BYTE_48 },
      7 => { UInt8::BYTE_56 },
      8 => { UInt8::BYTE_64 },
      9 => { UInt8::BYTE_72 },
      10 => { UInt8::BYTE_80 },
      11 => { UInt8::BYTE_88 },
      12 => { UInt8::BYTE_96 },
      13 => { UInt8::BYTE_104 },
      14 => { UInt8::BYTE_112 },
      15 => { UInt8::BYTE_120 },
      16 => { UInt8::BYTE_128 },
      _ => { assert_eq!(0, 1); UInt8::BYTE_0 },
    }
  }

  -- Finalize the last 16-column (<= 128-byte) transparent slab into a 64-byte leaf digest.
  fn slab_finish(h: Digest64, cols: Block128, t_lo: U64, t_hi: U64) -> Digest64 {
    Blake2b512::compress(h, cols, t_lo, t_hi, 1)
  }

  -- Pack `rem_cols = width % 16 ∈ {0..15}` trailing payload words followed immediately by
  -- 8 salt words (`Salt64 = 64 B`) into 128-byte BLAKE2b blocks matching
  -- `Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs` (`payload || salt_64B`) for ALL widths:
  -- - `rem_cols ∈ {0..8}`: `has_overflow = 0`, single final block `block1` of `8*rem_cols + 64` B;
  -- - `rem_cols ∈ {9..15}`: `has_overflow = 1`, full non-final `block1` (`128` B) + final
  --   overflow `block2` of `spill_bytes = 8*(rem_cols - 8)` B;
  -- - any `rem_cols ∉ {0..15}` fails closed (`assert_eq!(0, 1)`).
  fn pack_zk_tail_blocks(
    c: Block128,
    s: Salt64,
    rem_cols: Field
  ) -> (Block128, Block128, U8, Field, U8) {
    let z = UInt64::ZERO;
    let zblk: Block128 = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    match rem_cols {
      0 => {
        ([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z, z, z, z, z],
         zblk, UInt8::BYTE_0, 0, UInt8::BYTE_0)
      },
      1 => {
        ([c[0], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z, z, z, z],
         zblk, UInt8::BYTE_8, 0, UInt8::BYTE_0)
      },
      2 => {
        ([c[0], c[1], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z, z, z],
         zblk, UInt8::BYTE_16, 0, UInt8::BYTE_0)
      },
      3 => {
        ([c[0], c[1], c[2], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z, z],
         zblk, UInt8::BYTE_24, 0, UInt8::BYTE_0)
      },
      4 => {
        ([c[0], c[1], c[2], c[3], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z],
         zblk, UInt8::BYTE_32, 0, UInt8::BYTE_0)
      },
      5 => {
        ([c[0], c[1], c[2], c[3], c[4], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z],
         zblk, UInt8::BYTE_40, 0, UInt8::BYTE_0)
      },
      6 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z],
         zblk, UInt8::BYTE_48, 0, UInt8::BYTE_0)
      },
      7 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], z],
         zblk, UInt8::BYTE_56, 0, UInt8::BYTE_0)
      },
      8 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]],
         zblk, UInt8::BYTE_64, 0, UInt8::BYTE_0)
      },
      9 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], s[0], s[1], s[2], s[3], s[4], s[5], s[6]],
         [s[7], z, z, z, z, z, z, z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_72, 1, UInt8::BYTE_8)
      },
      10 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], s[0], s[1], s[2], s[3], s[4], s[5]],
         [s[6], s[7], z, z, z, z, z, z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_80, 1, UInt8::BYTE_16)
      },
      11 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], s[0], s[1], s[2], s[3], s[4]],
         [s[5], s[6], s[7], z, z, z, z, z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_88, 1, UInt8::BYTE_24)
      },
      12 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], s[0], s[1], s[2], s[3]],
         [s[4], s[5], s[6], s[7], z, z, z, z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_96, 1, UInt8::BYTE_32)
      },
      13 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12], s[0], s[1], s[2]],
         [s[3], s[4], s[5], s[6], s[7], z, z, z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_104, 1, UInt8::BYTE_40)
      },
      14 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12], c[13], s[0], s[1]],
         [s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_112, 1, UInt8::BYTE_48)
      },
      15 => {
        ([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12], c[13], c[14], s[0]],
         [s[1], s[2], s[3], s[4], s[5], s[6], s[7], z, z, z, z, z, z, z, z, z],
         UInt8::BYTE_120, 1, UInt8::BYTE_56)
      },
      _ => {
        assert_eq!(0, 1);
        (zblk, zblk, UInt8::BYTE_0, 0, UInt8::BYTE_0)
      },
    }
  }

  -- Finalize a Protocol `v7-zk` salted leaf (`payload || salt_64B`) for ANY trailing column count
  -- `rem_cols = width % 16 ∈ {0..15}` matching `Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs` bit-for-bit:
  -- - enforces zero-padding of `tail_cols[rem_cols..15]`,
  -- - enforces `t_slab == t_prefix + 8*rem_cols` and `t_final == t_slab + 64` with u64 carry,
  -- - packs `tail_cols[0..rem_cols-1] || salt[0..7]` into 1 block (`rem_cols ≤ 8`) or 2 blocks
  --   (`rem_cols ∈ 9..15`, non-final 128 B + final overflow `8*(rem_cols-8)` B).
  fn slab_finish_zk(
    h: Digest64,
    tail_cols: Block128,
    rem_cols: Field,
    salt: Salt64,
    t_lo_prefix: U64,
    t_hi_prefix: U64,
    t_lo_slab: U64,
    t_hi_slab: U64,
    t_lo_final: U64,
    t_hi_final: U64
  ) -> Digest64 {
    let _ = assert_tail_zero_padded(tail_cols, rem_cols);
    let (block1, block2, rem_bytes, has_overflow, spill_bytes) =
      pack_zk_tail_blocks(tail_cols, salt, rem_cols);
    let (exp_t_lo_slab, exp_t_hi_slab) = counter_add_u8(t_lo_prefix, t_hi_prefix, rem_bytes);
    assert_eq!(UInt64::eq(t_lo_slab, exp_t_lo_slab), 1);
    assert_eq!(UInt64::eq(t_hi_slab, exp_t_hi_slab), 1);
    let (exp_t_lo_final, exp_t_hi_final) = counter_add_u8(t_lo_slab, t_hi_slab, UInt8::BYTE_64);
    assert_eq!(UInt64::eq(t_lo_final, exp_t_lo_final), 1);
    assert_eq!(UInt64::eq(t_hi_final, exp_t_hi_final), 1);
    match has_overflow {
      0 => {
        Blake2b512::compress(h, block1, t_lo_final, t_hi_final, 1)
      },
      _ => {
        let (t_lo_mid, t_hi_mid) = counter_add_u8(t_lo_prefix, t_hi_prefix, UInt8::BYTE_128);
        let (chk_lo, chk_hi) = counter_add_u8(t_lo_mid, t_hi_mid, spill_bytes);
        assert_eq!(UInt64::eq(t_lo_final, chk_lo), 1);
        assert_eq!(UInt64::eq(t_hi_final, chk_hi), 1);
        let mid = Blake2b512::compress(h, block1, t_lo_mid, t_hi_mid, 0);
        Blake2b512::compress(mid, block2, t_lo_final, t_hi_final, 1)
      },
    }
  }

  -- Single-block 128-byte transparent `v7` `BLAKE2b-512` Merkle frontier fold step (`dir ∈ {0, 1}`).
  fn frontier_fold_step(curr: Digest64, sibling: Digest64, dir: Field) -> Digest64 {
    assert_eq!(dir * (dir - 1), 0);
    V7Primitives::v7_merkle_step(curr, sibling, dir)
  }

  -- Single-block 128-byte Protocol `v7-zk` `BLAKE2b-512` Merkle frontier fold step
  -- (`personal = "ix/v7zk/mrk/nd\0\0"`, `dir ∈ {0, 1}`).
  fn frontier_fold_step_zk(curr: Digest64, sibling: Digest64, dir: Field) -> Digest64 {
    assert_eq!(dir * (dir - 1), 0);
    match dir {
      0 => { Blake2b512::compress_pair(v7_zk_merkle_compress_init(), curr, sibling) },
      _ => { Blake2b512::compress_pair(v7_zk_merkle_compress_init(), sibling, curr) },
    }
  }

  -- One $O(N)$ Schwartz–Zippel barycentric LDE check step at $\zeta \in \mathbb{F}_p^5$:
  -- `acc' = acc + eval_i * (omega^i / (N * (zeta - omega^i)))`.
  inline fn barycentric_step(acc: Ext5, eval_i: Field, bary_weight: Ext5) -> Ext5 {
    GoldilocksExt5::eg5_add(acc, GoldilocksExt5::eg5_scale(eval_i, bary_weight))
  }

  -- Assert `bary_weight * (N * (zeta - domain_pt)) == [domain_pt, 0, 0, 0, 0]`,
  -- binding the prover-supplied barycentric weight without division inside the loop.
  fn assert_barycentric_weight(
    bary_weight: Ext5,
    n_inv: Field,
    zeta: Ext5,
    domain_pt: Field
  ) -> Field {
    let denom = GoldilocksExt5::eg5_sub(zeta, GoldilocksExt5::eg5_embed(domain_pt));
    let prod = GoldilocksExt5::eg5_mul(bary_weight, denom);
    let rhs = GoldilocksExt5::eg5_embed(domain_pt * n_inv);
    assert_eq!(GoldilocksExt5::eg5_eq(prod, rhs), 1);
    1
  }

  -- Verify one transparent Protocol `v7` shard transition of the `4,096 × 2^16 = 2^28`-row
  -- `hRoot` circuit for ANY matrix width `width = 16 * len(prefix_slabs) + final_cols`:
  -- chains `prefix_slabs` from `Blake2b512::v7_merkle_leaf_init()` at `(0, 0)`, constrains
  -- `(t_lo, t_hi)` to exact payload byte length `8 * width` with 64-bit carry, folds into
  -- the `v7` Merkle frontier, and checks the barycentric LDE weight & accumulator step.
  fn verify_fixed_root_shard(
    prefix_slabs: Lists::List<Block128>,
    tail_cols: Block128,
    final_cols: Field,
    width: Field,
    t_lo: U64,
    t_hi: U64,
    sibling: Digest64,
    dir: Field,
    expected_parent: Digest64,
    eval_acc: Ext5,
    eval_i: Field,
    bary_weight: Ext5,
    n_inv: Field,
    zeta: Ext5,
    domain_pt: Field,
    expected_acc: Ext5
  ) -> Field {
    let num_full_slabs = Lists::length(prefix_slabs);
    assert_eq!(width, 16 * num_full_slabs + final_cols);
    let _ = assert_tail_zero_padded(tail_cols, final_cols);
    let final_bytes = transparent_final_bytes(final_cols, num_full_slabs);
    let (slab_h, t_lo_prefix, t_hi_prefix) =
      slab_absorb_chain(Blake2b512::v7_merkle_leaf_init(), UInt64::ZERO, UInt64::ZERO, prefix_slabs);
    let (exp_t_lo, exp_t_hi) = counter_add_u8(t_lo_prefix, t_hi_prefix, final_bytes);
    assert_eq!(UInt64::eq(t_lo, exp_t_lo), 1);
    assert_eq!(UInt64::eq(t_hi, exp_t_hi), 1);
    let leaf = slab_finish(slab_h, tail_cols, t_lo, t_hi);
    let parent = frontier_fold_step(leaf, sibling, dir);
    assert_eq!(V7Primitives::digest64_eq(parent, expected_parent), 1);
    assert_eq!(assert_barycentric_weight(bary_weight, n_inv, zeta, domain_pt), 1);
    let next_acc = barycentric_step(eval_acc, eval_i, bary_weight);
    assert_eq!(GoldilocksExt5::eg5_eq(next_acc, expected_acc), 1);
    1
  }

  -- Verify one Protocol `v7-zk` salted shard transition of the `4,096 × 2^16 = 2^28`-row
  -- `hRoot_zk` circuit for ANY matrix width `width = 16 * len(prefix_slabs) + rem_cols`:
  -- chains `prefix_slabs` from `v7_zk_merkle_leaf_init()` at `(0, 0)`, enforces exact payload
  -- length `(t_lo_slab, t_hi_slab) == 8 * width` and salted length `(t_lo_final, t_hi_final) ==
  -- (t_lo_slab, t_hi_slab) + 64` with 64-bit carry, packs `payload || salt_64B` via
  -- `slab_finish_zk` (matching `v7ZkInputMmcs` for all widths, including partial blocks and
  -- overflow spill blocks), folds into the `v7-zk` Merkle frontier, and checks the barycentric step.
  fn verify_fixed_root_shard_zk(
    prefix_slabs: Lists::List<Block128>,
    tail_cols: Block128,
    rem_cols: Field,
    width: Field,
    t_lo_slab: U64,
    t_hi_slab: U64,
    salt: Salt64,
    t_lo_final: U64,
    t_hi_final: U64,
    sibling: Digest64,
    dir: Field,
    expected_parent: Digest64,
    eval_acc: Ext5,
    eval_i: Field,
    bary_weight: Ext5,
    n_inv: Field,
    zeta: Ext5,
    domain_pt: Field,
    expected_acc: Ext5
  ) -> Field {
    let num_full_slabs = Lists::length(prefix_slabs);
    assert_eq!(width, 16 * num_full_slabs + rem_cols);
    let (slab_h, t_lo_prefix, t_hi_prefix) =
      slab_absorb_chain(v7_zk_merkle_leaf_init(), UInt64::ZERO, UInt64::ZERO, prefix_slabs);
    let leaf = slab_finish_zk(
      slab_h, tail_cols, rem_cols, salt,
      t_lo_prefix, t_hi_prefix, t_lo_slab, t_hi_slab, t_lo_final, t_hi_final
    );
    let parent = frontier_fold_step_zk(leaf, sibling, dir);
    assert_eq!(V7Primitives::digest64_eq(parent, expected_parent), 1);
    assert_eq!(assert_barycentric_weight(bary_weight, n_inv, zeta, domain_pt), 1);
    let next_acc = barycentric_step(eval_acc, eval_i, bary_weight);
    assert_eq!(GoldilocksExt5::eg5_eq(next_acc, expected_acc), 1);
    1
  }

  -- Verify the final $O(N)$ Schwartz–Zippel barycentric identity:
  -- `bary_sum * (zeta^N - 1) == claimed_eval` at $\zeta \in \mathbb{F}_p^5$.
  fn verify_barycentric_final(
    bary_sum: Ext5,
    z_pow_n_minus_1: Ext5,
    claimed_eval: Ext5
  ) -> Field {
    let lhs = GoldilocksExt5::eg5_mul(bary_sum, z_pow_n_minus_1);
    assert_eq!(GoldilocksExt5::eg5_eq(lhs, claimed_eval), 1);
    1
  }
}
⟧

def fullTemplate : Modules.Program Nat :=
  MultiStark.V7.dependencies.append MultiStark.V7.primitives |>.append circuitModule

#aiur_check fullTemplate

/-! ## Static Circuit-AST Binding (`fixedRootCircuitMatchesShape`) & Bootstrap Predicate -/

private def u8ListEq (xs ys : List UInt8) : Bool :=
  List.rec
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun x _ ih ys => match ys with
      | [] => false
      | y :: ys' => Nat.beq x.toNat y.toNat && ih ys')
    xs ys

private def strEqPure (a b : String) : Bool :=
  u8ListEq a.toByteArray.data.toList b.toByteArray.data.toList

private def optNatEq (a : Option Nat) (b : Nat) : Bool :=
  match a with
  | none => false
  | some v => Nat.beq v b

private def optIsSome {α : Type} : Option α → Bool
  | none => false
  | some _ => true

private def constNat? (p : Generic.Program Nat) (name : String) : Option Nat :=
  match p.consts.find? (fun c => strEqPure c.name name) with
  | none => none
  | some c =>
    match c.value with
    | .literal v => some v
    | .wildcard => none
    | .bind _ => none
    | .global _ _ => none
    | .load _ => none
    | .orElse _ _ _ => none
    | .tuple _ => none
    | .array _ => none
    | .repeat _ _ => none
    | .record _ _ => none
    | .construct _ _ _ => none
    | .constructAs _ _ _ _ => none

private def aliasArrayLen? (p : Generic.Program Nat) (name : String) : Option Nat :=
  match p.aliases.find? (fun a => strEqPure a.name name) with
  | none => none
  | some a =>
    match a.typeParams with
    | _ :: _ => none
    | [] =>
      match a.target with
      | .array _ n => some n
      | .field => none
      | .tuple _ => none
      | .ptr _ => none
      | .param _ => none
      | .named _ _ => none

private def findFunctionPure (p : Generic.Program Nat) (name : String) :
    Option (Generic.Function Nat) :=
  p.functions.find? (fun f => strEqPure f.name name)

private def hasFnParamNamed (p : Generic.Program Nat) (fnName paramName : String) : Bool :=
  match findFunctionPure p fnName with
  | none => false
  | some f => f.params.any (fun (pn, _) => strEqPure pn paramName)

/-- Pure computable check binding a `FixedRootShape` record directly to the actual
`FixedRootAir` module AST in `prog` (`circuitModule`):
1. Every `const` (`NUM_SHARDS`, `SHARD_ROWS`, `SLAB_COLS`, `EXT_DEGREE`, `DIGEST_BYTES`,
   `ZK_SALT_BYTES`, `QUERY_POW_BITS`) equals the corresponding field of `s`.
2. Every fixed-width array type alias (`Digest64`, `Salt64`, `Block128`, `Ext5`) has exact
   word/field length matching `s` (`Digest64 = [U64; s.digestBytes / 8]`,
   `Salt64 = [U64; s.zkSaltBytes / 8]`, `Block128 = [U64; s.slabCols]`,
   `Ext5 = [Field; s.extDegree]`).
3. All transparent and Protocol `v7-zk` (`Salt64`) entry and helper functions (`v7_zk_merkle_leaf_init`,
   `v7_zk_merkle_compress_init`, `counter_add_u8`, `slab_absorb`, `slab_absorb_chain`,
   `assert_tail_zero_padded`, `transparent_final_bytes`, `slab_finish`, `pack_zk_tail_blocks`,
   `slab_finish_zk`, `frontier_fold_step`, `frontier_fold_step_zk`, `assert_barycentric_weight`,
   `verify_fixed_root_shard`, `verify_fixed_root_shard_zk`, `verify_barycentric_final`) are declared
   in `FixedRootAir` with exact arbitrary-width (`prefix_slabs`, `rem_cols`, `width`) and explicit
   128-bit counter (`t_lo_slab`, `t_hi_slab`, `t_lo_final`, `t_hi_final`) and `salt` parameters. -/
def fixedRootCircuitMatchesShape (prog : Modules.Program Nat) (s : FixedRootShape) : Bool :=
  match prog.modules.find? (fun m => strEqPure m.name "FixedRootAir") with
  | none => false
  | some m =>
    match m.body with
    | .alias _ => false
    | .definitions d =>
      let p := d.program
      Nat.beq (s.digestBytes % 8) 0 &&
      Nat.beq (s.zkSaltBytes % 8) 0 &&
      optNatEq (constNat? p "NUM_SHARDS") (2 ^ s.logNumShards) &&
      optNatEq (constNat? p "SHARD_ROWS") (2 ^ s.logShardRows) &&
      optNatEq (constNat? p "SLAB_COLS") s.slabCols &&
      optNatEq (constNat? p "EXT_DEGREE") s.extDegree &&
      optNatEq (constNat? p "DIGEST_BYTES") s.digestBytes &&
      optNatEq (constNat? p "ZK_SALT_BYTES") s.zkSaltBytes &&
      optNatEq (constNat? p "QUERY_POW_BITS") s.queryPowBits &&
      optNatEq (aliasArrayLen? p "Digest64") (s.digestBytes / 8) &&
      optNatEq (aliasArrayLen? p "Salt64") (s.zkSaltBytes / 8) &&
      optNatEq (aliasArrayLen? p "Block128") s.slabCols &&
      optNatEq (aliasArrayLen? p "Ext5") s.extDegree &&
      optIsSome (findFunctionPure p "v7_zk_merkle_leaf_init") &&
      optIsSome (findFunctionPure p "v7_zk_merkle_compress_init") &&
      optIsSome (findFunctionPure p "counter_add_u8") &&
      optIsSome (findFunctionPure p "slab_absorb") &&
      optIsSome (findFunctionPure p "slab_absorb_chain") &&
      optIsSome (findFunctionPure p "assert_tail_zero_padded") &&
      optIsSome (findFunctionPure p "transparent_final_bytes") &&
      optIsSome (findFunctionPure p "slab_finish") &&
      optIsSome (findFunctionPure p "pack_zk_tail_blocks") &&
      optIsSome (findFunctionPure p "slab_finish_zk") &&
      optIsSome (findFunctionPure p "frontier_fold_step") &&
      optIsSome (findFunctionPure p "frontier_fold_step_zk") &&
      optIsSome (findFunctionPure p "assert_barycentric_weight") &&
      optIsSome (findFunctionPure p "verify_fixed_root_shard") &&
      optIsSome (findFunctionPure p "verify_fixed_root_shard_zk") &&
      optIsSome (findFunctionPure p "verify_barycentric_final") &&
      hasFnParamNamed p "slab_finish_zk" "rem_cols" &&
      hasFnParamNamed p "slab_finish_zk" "salt" &&
      hasFnParamNamed p "slab_finish_zk" "t_lo_slab" &&
      hasFnParamNamed p "slab_finish_zk" "t_hi_slab" &&
      hasFnParamNamed p "slab_finish_zk" "t_lo_final" &&
      hasFnParamNamed p "slab_finish_zk" "t_hi_final" &&
      hasFnParamNamed p "verify_fixed_root_shard" "prefix_slabs" &&
      hasFnParamNamed p "verify_fixed_root_shard" "width" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "prefix_slabs" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "rem_cols" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "width" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "salt" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "t_lo_slab" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "t_hi_slab" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "t_lo_final" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "t_hi_final"

/-- Kernel-decidable **static** shape & circuit-AST compatibility predicate (`< 1s`, zero
`native_decide`). Enforces `4,096 × 2^16 = 2^28` rows, `16`-col slabs, `Fp^5`, `64 B` digests,
**`64 B` `Salt64` ZK leaf salts** (rejecting retired 16-byte RFC 7693 salt and 32-byte `v6` salt),
`qpow = 28`, AND exact agreement with `circuitModule` (`FixedRootAir`).

**Scope:** static shape & AST compatibility only — does NOT verify a STARK proof or runtime VK. -/
def fixedRootVkOkFor (s : FixedRootShape) : Bool :=
  s.logNumShards == 12 &&
  s.logShardRows == 16 &&
  (2 ^ s.logNumShards) * (2 ^ s.logShardRows) == 2 ^ 28 &&
  s.slabCols == 16 &&
  s.extDegree == 5 &&
  s.digestBytes == 64 &&
  s.zkSaltBytes == 64 &&
  s.queryPowBits == 28 &&
  fixedRootCircuitMatchesShape circuitModule s

/-- Canonical static shape + circuit-AST bootstrap check for `fixedRootShape` against
`circuitModule` (`FixedRootAir`). Checks static compatibility only, NOT STARK proof verification. -/
def fixedRootVkOk : Bool := fixedRootVkOkFor fixedRootShape

/-- Pure-kernel theorem tying `fixedRootShape` directly to `circuitModule` (`FixedRootAir`
constants, type alias widths including 64-byte `Salt64`, and entry functions). -/
theorem fixedRootShape_matches_circuitModule :
    fixedRootCircuitMatchesShape circuitModule fixedRootShape = true := by
  decide +kernel

theorem fixedRootVkOk_true : fixedRootVkOk = true := by decide +kernel

/-- Negative controls: `fixedRootVkOkFor` and `fixedRootCircuitMatchesShape circuitModule`
reject wrong shard count, shard height, slab width, extension degree (`Fp^3`), digest width
(`32 B`), retired 16-byte RFC 7693 salt (`zkSaltBytes := 16`), and retired `v6` 32-byte salt
(`zkSaltBytes := 32`). -/
theorem fixedRootVkOk_rejects_bad_shards :
    fixedRootVkOkFor { fixedRootShape with logNumShards := 13 } = false ∧
    fixedRootVkOkFor { fixedRootShape with logShardRows := 15 } = false ∧
    fixedRootVkOkFor { fixedRootShape with slabCols := 8 } = false ∧
    fixedRootVkOkFor { fixedRootShape with extDegree := 3 } = false ∧
    fixedRootVkOkFor { fixedRootShape with digestBytes := 32 } = false ∧
    fixedRootVkOkFor { fixedRootShape with zkSaltBytes := 16 } = false ∧
    fixedRootVkOkFor { fixedRootShape with zkSaltBytes := 32 } = false ∧
    fixedRootCircuitMatchesShape circuitModule { fixedRootShape with zkSaltBytes := 16 } = false ∧
    fixedRootCircuitMatchesShape circuitModule { fixedRootShape with slabCols := 8 } = false := by
  decide +kernel

/-! ## Strict Axiom Fences -/

/-- info: 'MultiStark.FixedRootCircuit.fixedRootShape_matches_circuitModule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootShape_matches_circuitModule

/-- info: 'MultiStark.FixedRootCircuit.fixedRootVkOk_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootVkOk_true

/-- info: 'MultiStark.FixedRootCircuit.fixedRootVkOk_rejects_bad_shards' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootVkOk_rejects_bad_shards

/-- info: 'MultiStark.FixedRootCircuit.fixedRootZkSaltBytes_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRootZkSaltBytes_eq

end MultiStark.FixedRootCircuit
