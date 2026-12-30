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
1. 16-column slab absorption and finalization under RFC 7693 `BLAKE2b-512` (`128 B` single block),
2. Protocol `v7-zk` **64-byte `Salt64` (`[U64; 8]`)** salted leaf finalization (`slab_finish_zk`,
   `verify_fixed_root_shard_zk` — matching `Cryptix.Merkle.Blake2b8Way.Salt64` `payload || salt_64B`,
   NEVER retired 16-byte RFC 7693 salt or 32-byte `v6` `Salt32`),
3. Single-block `128 B` `BLAKE2b-512` Merkle frontier folding (`dir ∈ {0, 1}`),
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

  -- Absorb one full 16-column (128-byte) slab into a row's running `BLAKE2b-512` state.
  fn slab_absorb(h: Digest64, cols: Block128, t_lo: U64, t_hi: U64) -> Digest64 {
    Blake2b512::compress(h, cols, t_lo, t_hi, 0)
  }

  -- Finalize the last 16-column (<= 128-byte) transparent slab into a 64-byte leaf digest.
  fn slab_finish(h: Digest64, cols: Block128, t_lo: U64, t_hi: U64) -> Digest64 {
    Blake2b512::compress(h, cols, t_lo, t_hi, 1)
  }

  -- Finalize a Protocol `v7-zk` salted leaf by compressing the trailing 64-byte `Salt64`
  -- (`payload || salt_64B`, zero-padded to 128 bytes with `is_last = 1`, matching
  -- `Cryptix.Merkle.Blake2b8Way.Salt64`, never retired 16-byte RFC 7693 salt).
  fn slab_finish_zk(h: Digest64, salt: Salt64, t_lo: U64, t_hi: U64) -> Digest64 {
    let salt_block: Block128 = [
      salt[0], salt[1], salt[2], salt[3], salt[4], salt[5], salt[6], salt[7],
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO
    ];
    Blake2b512::compress(h, salt_block, t_lo, t_hi, 1)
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

  -- Verify one transparent shard transition of the `4,096 × 2^16 = 2^28`-row `hRoot` circuit:
  -- checks 16-col slab finalization, Merkle frontier fold step,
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

  -- Verify one Protocol `v7-zk` salted shard transition of the `4,096 × 2^16 = 2^28`-row
  -- `hRoot_zk` circuit: absorbs the 16-col slab, finalizes the leaf with a 64-byte `Salt64`
  -- (`payload || salt_64B`), folds into the Merkle frontier, and checks the barycentric LDE step.
  fn verify_fixed_root_shard_zk(
    slab_h: Digest64,
    cols: Block128,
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
    let mid = slab_absorb(slab_h, cols, t_lo_slab, t_hi_slab);
    let leaf = slab_finish_zk(mid, salt, t_lo_final, t_hi_final);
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
3. All transparent and Protocol `v7-zk` (`Salt64`) entry functions (`slab_absorb`, `slab_finish`,
   `slab_finish_zk`, `frontier_fold_step`, `assert_barycentric_weight`, `verify_fixed_root_shard`,
   `verify_fixed_root_shard_zk`, `verify_barycentric_final`) are declared in `FixedRootAir`
   and the ZK functions take a `salt` parameter. -/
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
      optIsSome (findFunctionPure p "slab_absorb") &&
      optIsSome (findFunctionPure p "slab_finish") &&
      optIsSome (findFunctionPure p "slab_finish_zk") &&
      optIsSome (findFunctionPure p "frontier_fold_step") &&
      optIsSome (findFunctionPure p "assert_barycentric_weight") &&
      optIsSome (findFunctionPure p "verify_fixed_root_shard") &&
      optIsSome (findFunctionPure p "verify_fixed_root_shard_zk") &&
      optIsSome (findFunctionPure p "verify_barycentric_final") &&
      hasFnParamNamed p "slab_finish_zk" "salt" &&
      hasFnParamNamed p "verify_fixed_root_shard_zk" "salt"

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
