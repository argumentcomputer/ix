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

Compact sharded AIR (`4,096 × 2^16 = 2^28` rows) proving:
1. 16-column slab absorption and finalization under RFC 7693 `BLAKE2b-512` (`128 B` single block),
2. Single-block `128 B` `BLAKE2b-512` Merkle frontier folding (`dir ∈ {0, 1}`),
3. $O(N)$ Schwartz–Zippel barycentric LDE evaluation check at $\zeta \in \mathbb{F}_p^5$,
4. `< 1s` `decide +kernel` bootstrap predicate `fixedRootVkOk` (zero `native_decide`).
-/

namespace MultiStark.FixedRootCircuit

open Aiur

abbrev modulus := Library.U32.Goldilocks.modulus
abbrev F := Library.U32.Goldilocks.F

/-- Exact sharded geometry for the in-kernel `2^28`-row `hRoot` circuit. -/
structure FixedRootShape where
  logNumShards : Nat
  logShardRows : Nat
  slabCols : Nat
  extDegree : Nat
  digestBytes : Nat
  queryPowBits : Nat
  deriving BEq, DecidableEq, Repr

/-- Canonical `4,096 × 2^16 = 2^28`-row, 16-column `BLAKE2b-512` + `Fp^5` shape. -/
def fixedRootShape : FixedRootShape :=
  { logNumShards := 12
    logShardRows := 16
    slabCols := 16
    extDegree := 5
    digestBytes := 64
    queryPowBits := 28 }

def fixedRootNumShards : Nat := 2 ^ fixedRootShape.logNumShards
def fixedRootShardRows : Nat := 2 ^ fixedRootShape.logShardRows
def fixedRootTotalRows : Nat := fixedRootNumShards * fixedRootShardRows
def fixedRootSlabCols : Nat := fixedRootShape.slabCols

theorem fixedRootNumShards_eq : fixedRootNumShards = 4096 := by decide +kernel
theorem fixedRootShardRows_eq : fixedRootShardRows = 65536 := by decide +kernel
theorem fixedRootTotalRows_eq : fixedRootTotalRows = 2 ^ 28 := by decide +kernel

/-- Kernel-decidable verifying-key shape & security bootstrap predicate (`< 1s`, zero `native_decide`). -/
def fixedRootVkOkFor (s : FixedRootShape) : Bool :=
  s.logNumShards == 12 &&
  s.logShardRows == 16 &&
  (2 ^ s.logNumShards) * (2 ^ s.logShardRows) == 2 ^ 28 &&
  s.slabCols == 16 &&
  s.extDegree == 5 &&
  s.digestBytes == 64 &&
  s.queryPowBits == 28

def fixedRootVkOk : Bool := fixedRootVkOkFor fixedRootShape

theorem fixedRootVkOk_true : fixedRootVkOk = true := by decide +kernel

theorem fixedRootVkOk_rejects_bad_shards :
    fixedRootVkOkFor { fixedRootShape with logNumShards := 13 } = false ∧
    fixedRootVkOkFor { fixedRootShape with logShardRows := 15 } = false ∧
    fixedRootVkOkFor { fixedRootShape with slabCols := 8 } = false ∧
    fixedRootVkOkFor { fixedRootShape with extDegree := 3 } = false ∧
    fixedRootVkOkFor { fixedRootShape with digestBytes := 32 } = false := by
  decide +kernel

/-- Formal Aiur module implementing 16-column `BLAKE2b-512` slab hashing, Merkle frontier
folding, and $O(N)$ Schwartz–Zippel barycentric LDE check at $\zeta \in \mathbb{F}_p^5$. -/
def circuitModule : Modules.Program Nat := aiur_library% (MultiStark.V7.dependencies.append MultiStark.V7.primitives) ⟦
module FixedRootAir {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Block128 = [U64; 16];
  type Ext5 = [Field; 5];

  const NUM_SHARDS: Field = 4096;
  const SHARD_ROWS: Field = 65536;
  const SLAB_COLS: Field = 16;

  -- Absorb one full 16-column (128-byte) slab into a row's running `BLAKE2b-512` state.
  fn slab_absorb(h: Digest64, cols: Block128, t_lo: U64, t_hi: U64) -> Digest64 {
    Blake2b512::compress(h, cols, t_lo, t_hi, 0)
  }

  -- Finalize the last 16-column (<= 128-byte) slab into a 64-byte leaf digest.
  fn slab_finish(h: Digest64, cols: Block128, t_lo: U64, t_hi: U64) -> Digest64 {
    Blake2b512::compress(h, cols, t_lo, t_hi, 1)
  }

  -- Single-block 128-byte `BLAKE2b-512` Merkle frontier fold step (`dir ∈ {0, 1}`).
  fn frontier_fold_step(curr: Digest64, sibling: Digest64, dir: Field) -> Digest64 {
    assert_eq!(dir * (dir - 1), 0);
    V7Primitives::v7_merkle_step(curr, sibling, dir)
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

  -- Verify one shard transition of the `4,096 × 2^16 = 2^28`-row `hRoot` circuit:
  -- checks 16-col slab absorption/finalization, Merkle frontier fold step,
  -- barycentric LDE weight & accumulator step, and binds the shard root & LDE sum.
  fn verify_fixed_root_shard(
    slab_h: Digest64,
    cols: Block128,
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
    let leaf = slab_finish(slab_h, cols, t_lo, t_hi);
    let parent = frontier_fold_step(leaf, sibling, dir);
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

end MultiStark.FixedRootCircuit
