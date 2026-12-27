import IxOS.Gpu
import IxOS.GpuPoseidon2

/-!
# 100% Pure-Ix Stage 3 GPU Compute, Multi-Core LDS Reduction, MatMul & Poseidon2 Merkle Actor (`IxGpuStage3Apps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C, ZERO `NatLib`!**).

Imports `IxOS.Gpu` for runtime wire/codec/driver primitives and `IxOS.GpuPoseidon2` strictly for
compile-time bit-parity proofs (`poseidon2MerkleLayerBytecode_eq`, `poseidon2ConstBufU64_eq`,
`stage3_witnesses_match`; never referenced by `IxGpuS3Mod.ixGpuStage3Step` at runtime).

Exports `IxGpuS3Mod.ixGpuStage3Step` (`EntryKind.actor`, driven by `IxOS.Gpu.runGpuActor`),
verifying three live Stage 3 GPU compute workloads end-to-end across 4-core parallel SIMT:

1. **Stage 1 (`tag=850 v0=4 v1=32896`) — 4-Core Parallel SIMT LDS Tree Reduction (`reduceSumBytecode`)**:
   - Configures 4 parallel SIMT worker SIPs (`setWorkers 4 -> okUnit 4`).
   - Allocates `bufIn` (`1024B RO` = `[1..256]`) and `bufPart` (`16B RW` = 4 partial sums).
   - Dispatches `reduceSumBytecode` at `gridX = 256` (4 workgroups of 64 lanes executing in
     parallel across 4 isolated worker SIPs on 4 CPU cores with `push0 = 256`).
   - Asserts exact partial sums `[2080, 6176, 10272, 14368]` and total `32896`, frees resources.
2. **Stage 2 (`tag=851 v0=16 v1=928`) — Bounded-Loop 4×4 Matrix Multiplication (`matMulBytecode`)**:
   - Allocates `bufMatA` (`64B RO`), `bufMatB` (`64B RO`), `bufMatC` (`64B RW`).
   - Uploads `matMulWitnessA` (`[1..16]`) and `matMulWitnessB`, dispatches `matMulBytecode`
     at `gridX = 16`, waits on fence.
   - Asserts exact element-wise equality with `matMulWitnessC` (exact sum = `928`), frees resources.
3. **Stage 3 (`tag=852 v0=1512556351 v1=303208027`, `tag=853 v0=1 v1=0`) — Live BabyBear Poseidon2
   2-to-1 Merkle Tree Commitment on GPU**:
   - Builds the 3,812-byte `"IXGP"` v2 `poseidon2MerkleLayerBytecode` and 176-word (704B)
     `poseidon2ConstBufU64` in pure zero-`NatLib` tail-recursive Ix (machine-checked equal to
     `IxOS.GpuIR.encodeKernel IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel` and
     `IxOS.GpuPoseidon2.poseidon2ConstBuf`).
   - Converts plain 4-leaf input `[1..16]` into Montgomery form on GPU via `babyBearMontMulBytecode`
     with `fillBuf ... babyBearR2`.
   - Executes Layer 1 (`gridX = 2`, 4 leaves -> 2 inner nodes) and Layer 2 (`gridX = 1`, 2 inner
     nodes -> 1 root) using `poseidon2MerkleLayerBytecode`.
   - Converts the 4-word root out of Montgomery form on GPU (`fillBuf ... 1` + `babyBearMontMulBytecode`),
     asserts bit-exact root `[1512556351, 1586850226, 57594633, 303208027]`, frees all buffers &
     programs, sends `quit 0`, logs `tag=852` and `tag=853`, and exits `0`.
   - On any unexpected error, logs `tag=859 v0=stage v1=code` and exits `1`.
-/

set_option autoImplicit false

namespace IxGpuS3Mod

open IxOS.Fs (u64Eq u64Lt)
open IxOS.Gpu

/-! ## 1. Pure-Init Zero-`NatLib` Helpers & Witnesses -/

private def respErrCode : GpuClientEvent → UInt64
  | GpuClientEvent.start => 900
  | GpuClientEvent.err code => code
  | GpuClientEvent.reply (GpuResp.err code) _ => code
  | GpuClientEvent.reply (GpuResp.okInfo _ _ _ _ _) _ => 901
  | GpuClientEvent.reply (GpuResp.okHandle _) _ => 902
  | GpuClientEvent.reply (GpuResp.okBytes _) _ => 903
  | GpuClientEvent.reply (GpuResp.okSubCtx _ _) _ => 904
  | GpuClientEvent.reply (GpuResp.okUnit _) _ => 905

private theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

private def revList {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revList (x :: acc) xs

private def genSeqGo (cur : UInt64) (acc : List UInt64) : List UInt64 :=
  match _h : cur.toNat with
  | 0 => acc
  | _ + 1 => genSeqGo (cur - 1) (cur :: acc)
termination_by cur.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Generate `[1, 2, ..., n]` tail-recursively using a pure `UInt64` counter (zero `NatLib`). -/
private def genSeq (n : UInt64) : List UInt64 :=
  genSeqGo n []

-- Stage 1 expected partial sums for `[1..256]` across 4 workgroups of 64 lanes
private def expectReduceParts : List UInt64 :=
  [2080, 6176, 10272, 14368]

private def expectReduceTotal : UInt64 := 32896

-- Stage 2 4×4 matrix multiplication witnesses (matching `IxOS.GpuIR.matMulWitness*`)
private def matMulA : List UInt64 :=
  [ 1,  2,  3,  4
  , 5,  6,  7,  8
  , 9, 10, 11, 12
  , 13, 14, 15, 16 ]

private def matMulB : List UInt64 :=
  [ 2, 0, 1, 3
  , 1, 4, 0, 2
  , 3, 1, 2, 0
  , 0, 2, 1, 5 ]

private def expectMatC : List UInt64 :=
  [ 13,  19, 11,  27
  , 37,  47, 27,  67
  , 61,  75, 43, 107
  , 85, 103, 59, 147 ]

private def expectMatCSum : UInt64 := 928

-- Stage 3 expected 4-word BabyBear Poseidon2 Merkle root of `[(1..4), (5..8), (9..12), (13..16)]`
private def expectMerkleRoot : List UInt64 :=
  [1512556351, 1586850226, 57594633, 303208027]

/-! ## 2. Zero-`NatLib` Poseidon2 Constant Table (`poseidon2ConstBufU64`, 176 Words) -/

private def rcNextU64 (s : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let s1 := (s ^^^ ((s <<< (13 : UInt64)) &&& m)) &&& m
  let s2 := s1 ^^^ (s1 >>> (17 : UInt64))
  (s2 ^^^ ((s2 <<< (5 : UInt64)) &&& m)) &&& m

private def rcReduceU64 (s : UInt64) : UInt64 :=
  let v := s &&& 0x7FFFFFFF
  if u64Lt v babyBearPrime then v else v - babyBearPrime

private def bbMontMulU64 (a b : UInt64) : UInt64 :=
  let prod := a * b
  let lo := prod &&& 0xFFFFFFFF
  let hi := prod >>> (32 : UInt64)
  let q := (lo * babyBearMu) &&& 0xFFFFFFFF
  let qpHi := (q * babyBearPrime) >>> (32 : UInt64)
  let carry : UInt64 := if u64Eq lo 0 then 0 else 1
  let t := hi + qpHi + carry
  if u64Lt t babyBearPrime then t else t - babyBearPrime

private def rcWordMontU64 (s : UInt64) : UInt64 :=
  bbMontMulU64 (rcReduceU64 s) babyBearR2

private def pushFullRoundRev (s : UInt64) (acc : List UInt64) : UInt64 × List UInt64 :=
  let s0 := rcNextU64 s
  let s1 := rcNextU64 s0
  let s2 := rcNextU64 s1
  let s3 := rcNextU64 s2
  let s4 := rcNextU64 s3
  let s5 := rcNextU64 s4
  let s6 := rcNextU64 s5
  let s7 := rcNextU64 s6
  (s7, rcWordMontU64 s7 :: rcWordMontU64 s6 :: rcWordMontU64 s5 :: rcWordMontU64 s4 ::
       rcWordMontU64 s3 :: rcWordMontU64 s2 :: rcWordMontU64 s1 :: rcWordMontU64 s0 :: acc)

private def pushPartialRoundRev (s : UInt64) (acc : List UInt64) : UInt64 × List UInt64 :=
  let s0 := rcNextU64 s
  (s0, 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: rcWordMontU64 s0 :: acc)

private def pushFullRoundsRev (rem s : UInt64) (acc : List UInt64) : UInt64 × List UInt64 :=
  match _h : rem.toNat with
  | 0 => (s, acc)
  | _ + 1 =>
    let (s', acc') := pushFullRoundRev s acc
    pushFullRoundsRev (rem - 1) s' acc'
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def pushPartialRoundsRev (rem s : UInt64) (acc : List UInt64) : UInt64 × List UInt64 :=
  match _h : rem.toNat with
  | 0 => (s, acc)
  | _ + 1 =>
    let (s', acc') := pushPartialRoundRev s acc
    pushPartialRoundsRev (rem - 1) s' acc'
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Pure zero-`NatLib` 176-word (`21 * 8` round constants + `8` Montgomery internal diagonals)
BabyBear Poseidon2 constant buffer (all intermediate values strictly `< 2^63`). -/
def poseidon2ConstBufU64 : List UInt64 :=
  let (s1, acc1) := pushFullRoundsRev 4 0x49585032 []
  let (s2, acc2) := pushPartialRoundsRev 13 s1 acc1
  let (_,  acc3) := pushFullRoundsRev 4 s2 acc2
  let acc4 :=
    (0x07FFFEEF : UInt64) :: (0x3FFFFF78 : UInt64) :: (0x1FFFFFBC : UInt64) ::
    (0x0FFFFFDE : UInt64) :: (0x07FFFFEF : UInt64) :: (0x3FFFFFF8 : UInt64) ::
    (0x1FFFFFFC : UInt64) :: (0x0FFFFFFE : UInt64) :: acc3
  revList [] acc4

/-! ## 3. Zero-`NatLib` `"IXGP"` v2 Poseidon2 Merkle-Layer Bytecode Builder (3,812 Bytes) -/

private def pushHeaderV2 (numRegs numBindings numPush wgXLo wgXHi numInstrsLo numInstrsHi
    rwMask0 rwMask1 rwMask2 rwMask3 ldsLo ldsHi : UInt8) (acc : List UInt8) : List UInt8 :=
  0x00 :: 0x00 :: ldsHi :: ldsLo ::
  rwMask3 :: rwMask2 :: rwMask1 :: rwMask0 ::
  numInstrsHi :: numInstrsLo :: wgXHi :: wgXLo ::
  numPush :: numBindings :: numRegs :: 0x02 ::
  0x50 :: 0x47 :: 0x58 :: 0x49 :: acc

private def pushInstr (op dst a b i0 i1 i2 i3 : UInt8) (acc : List UInt8) : List UInt8 :=
  i3 :: i2 :: i1 :: i0 :: b :: a :: dst :: op :: acc

private def pushConst (dst i0 i1 i2 i3 : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x01 dst 0 0 i0 i1 i2 i3 acc

private def pushConstSmall (dst v : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x01 dst 0 0 v 0 0 0 acc

private def pushGetGid (dst : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x02 dst 0 0 0 0 0 0 acc

private def pushGetLid (dst : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x03 dst 0 0 0 0 0 0 acc

private def pushLoadPush (dst idx : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x06 dst idx 0 0 0 0 0 acc

private def pushAdd (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x10 dst a b 0 0 0 0 acc

private def pushSub (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x11 dst a b 0 0 0 0 acc

private def pushMulLo (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x12 dst a b 0 0 0 0 acc

private def pushMulHi (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x13 dst a b 0 0 0 0 acc

private def pushCmpLt (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x19 dst a b 0 0 0 0 acc

private def pushCmpEq (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x1A dst a b 0 0 0 0 acc

private def pushSelect (dst a b cond : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x1B dst a b cond 0 0 0 acc

private def pushLoad (dst bind idx : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x20 dst bind idx 0 0 0 0 acc

private def pushStore (bind idx val : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x21 bind idx val 0 0 0 0 acc

private def pushLdsLoad (dst idx : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x22 dst idx 0 0 0 0 0 acc

private def pushLdsStore (idx val : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x23 0 idx val 0 0 0 0 acc

private def pushGuardLt (a b : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x30 0 a b 0 0 0 0 acc

private def pushForBegin (idx tc : UInt8) (acc : List UInt8) : List UInt8 :=
  pushInstr 0x32 idx 0 0 tc 0 0 0 acc

private def pushForEnd (acc : List UInt8) : List UInt8 :=
  pushInstr 0x33 0 0 0 0 0 0 0 acc

private def pushBbAdd (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  let acc := pushAdd 24 a b acc
  let acc := pushSub 25 24 0 acc
  let acc := pushCmpLt 26 24 0 acc
  pushSelect dst 24 25 26 acc

private def pushBbMontMul (dst a b : UInt8) (acc : List UInt8) : List UInt8 :=
  let acc := pushMulLo 24 a b acc
  let acc := pushMulHi 25 a b acc
  let acc := pushMulLo 26 24 1 acc
  let acc := pushMulHi 26 26 0 acc
  let acc := pushCmpEq 27 24 2 acc
  let acc := pushSelect 24 2 3 27 acc
  let acc := pushAdd 25 25 26 acc
  let acc := pushAdd 25 25 24 acc
  let acc := pushSub 26 25 0 acc
  let acc := pushCmpLt 27 25 0 acc
  pushSelect dst 25 26 27 acc

private def pushBbSbox7 (reg : UInt8) (acc : List UInt8) : List UInt8 :=
  let acc := pushBbMontMul 21 reg reg acc
  let acc := pushBbMontMul 22 21 reg acc
  let acc := pushBbMontMul 23 21 21 acc
  pushBbMontMul reg 22 23 acc

private def pushMds4HalfBody (acc : List UInt8) : List UInt8 :=
  let acc := pushMulLo 12 11 4 acc
  let acc := pushAdd 12 6 12 acc
  let acc := pushLdsLoad 13 12 acc
  let acc := pushAdd 17 12 3 acc
  let acc := pushLdsLoad 14 17 acc
  let acc := pushAdd 17 17 3 acc
  let acc := pushLdsLoad 15 17 acc
  let acc := pushAdd 17 17 3 acc
  let acc := pushLdsLoad 16 17 acc
  let acc := pushBbAdd 17 13 14 acc
  let acc := pushBbAdd 18 15 16 acc
  let acc := pushBbAdd 19 17 18 acc
  let acc := pushBbAdd 20 19 14 acc
  let acc := pushBbAdd 21 19 16 acc
  let acc := pushBbAdd 22 20 17 acc
  let acc := pushBbAdd 23 15 15 acc
  let acc := pushBbAdd 14 23 20 acc
  let acc := pushBbAdd 15 21 18 acc
  let acc := pushBbAdd 23 13 13 acc
  let acc := pushBbAdd 16 23 21 acc
  let acc := pushLdsStore 12 22 acc
  let acc := pushAdd 12 12 3 acc
  let acc := pushLdsStore 12 14 acc
  let acc := pushAdd 12 12 3 acc
  let acc := pushLdsStore 12 15 acc
  let acc := pushAdd 12 12 3 acc
  pushLdsStore 12 16 acc

private def pushMdsExtCombineBody (acc : List UInt8) : List UInt8 :=
  let acc := pushAdd 12 6 11 acc
  let acc := pushAdd 13 12 4 acc
  let acc := pushLdsLoad 14 12 acc
  let acc := pushLdsLoad 15 13 acc
  let acc := pushBbAdd 16 14 15 acc
  let acc := pushBbAdd 17 14 16 acc
  let acc := pushBbAdd 18 15 16 acc
  let acc := pushLdsStore 12 17 acc
  pushLdsStore 13 18 acc

private def pushMdsExternal8 (acc : List UInt8) : List UInt8 :=
  let acc := pushForBegin 11 2 acc
  let acc := pushMds4HalfBody acc
  let acc := pushForEnd acc
  let acc := pushForBegin 11 4 acc
  let acc := pushMdsExtCombineBody acc
  pushForEnd acc

private def pushExtLaneBody (acc : List UInt8) : List UInt8 :=
  let acc := pushAdd 12 6 11 acc
  let acc := pushLdsLoad 13 12 acc
  let acc := pushAdd 14 7 11 acc
  let acc := pushLoad 15 1 14 acc
  let acc := pushBbAdd 13 13 15 acc
  let acc := pushBbSbox7 13 acc
  pushLdsStore 12 13 acc

private def pushExternalRounds4 (acc : List UInt8) : List UInt8 :=
  let acc := pushForBegin 10 4 acc
  let acc := pushForBegin 11 8 acc
  let acc := pushExtLaneBody acc
  let acc := pushForEnd acc
  let acc := pushMdsExternal8 acc
  let acc := pushAdd 7 7 5 acc
  pushForEnd acc

private def pushIntSboxPrefix (acc : List UInt8) : List UInt8 :=
  let acc := pushLdsLoad 13 6 acc
  let acc := pushLoad 14 1 7 acc
  let acc := pushBbAdd 13 13 14 acc
  let acc := pushBbSbox7 13 acc
  let acc := pushLdsStore 6 13 acc
  pushConstSmall 13 0 acc

private def pushIntSumBody (acc : List UInt8) : List UInt8 :=
  let acc := pushAdd 12 6 11 acc
  let acc := pushLdsLoad 14 12 acc
  pushBbAdd 13 13 14 acc

private def pushIntDiagBody (acc : List UInt8) : List UInt8 :=
  let acc := pushAdd 12 6 11 acc
  let acc := pushLdsLoad 14 12 acc
  let acc := pushAdd 15 9 11 acc
  let acc := pushLoad 16 1 15 acc
  let acc := pushBbMontMul 17 14 16 acc
  let acc := pushBbAdd 17 17 13 acc
  pushLdsStore 12 17 acc

private def pushInternalRounds13 (acc : List UInt8) : List UInt8 :=
  let acc := pushForBegin 10 13 acc
  let acc := pushIntSboxPrefix acc
  let acc := pushForBegin 11 8 acc
  let acc := pushIntSumBody acc
  let acc := pushForEnd acc
  let acc := pushForBegin 11 8 acc
  let acc := pushIntDiagBody acc
  let acc := pushForEnd acc
  let acc := pushAdd 7 7 5 acc
  pushForEnd acc

private def pushMerklePrologue (acc : List UInt8) : List UInt8 :=
  let acc := pushGetGid 12 acc
  let acc := pushLoadPush 13 0 acc
  let acc := pushGuardLt 12 13 acc
  let acc := pushConst 0 0x01 0x00 0x00 0x78 acc
  let acc := pushConst 1 0xFF 0xFF 0xFF 0x77 acc
  let acc := pushConstSmall 2 0 acc
  let acc := pushConstSmall 3 1 acc
  let acc := pushConstSmall 4 4 acc
  let acc := pushConstSmall 5 8 acc
  let acc := pushConstSmall 9 168 acc
  let acc := pushConstSmall 7 0 acc
  let acc := pushGetLid 6 acc
  let acc := pushMulLo 6 6 5 acc
  let acc := pushMulLo 13 12 5 acc
  let acc := pushMulLo 8 12 4 acc
  let acc := pushForBegin 10 8 acc
  let acc := pushAdd 14 13 10 acc
  let acc := pushLoad 15 0 14 acc
  let acc := pushAdd 16 6 10 acc
  let acc := pushLdsStore 16 15 acc
  pushForEnd acc

private def pushMerkleEpilogue (acc : List UInt8) : List UInt8 :=
  let acc := pushForBegin 10 4 acc
  let acc := pushAdd 12 6 10 acc
  let acc := pushLdsLoad 13 12 acc
  let acc := pushAdd 14 8 10 acc
  let acc := pushStore 2 14 13 acc
  pushForEnd acc

/-- Pure zero-`NatLib` `"IXGP"` v2 bytecode (3,812 bytes ≤ 4,093B single slab) for
`IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel` (`wgSizeX = 16`, `ldsWords = 128`,
`numRegs = 28`, `numBindings = 3`, `bindingRwMask = 0x4`, `numPushConsts = 1`). -/
def poseidon2MerkleLayerBytecode : ByteArray :=
  let acc := pushHeaderV2 28 3 1 0x10 0x00 0xDA 0x01 0x04 0x00 0x00 0x00 0x80 0x00 []
  let acc := pushMerklePrologue acc
  let acc := pushMdsExternal8 acc
  let acc := pushExternalRounds4 acc
  let acc := pushInternalRounds13 acc
  let acc := pushExternalRounds4 acc
  let acc := pushMerkleEpilogue acc
  mkBytecode (revList [] acc)

/-! ## 4. Compile-Time Bit-Parity Proofs (Zero Runtime Footprint) -/

private theorem revList_eq {α : Type} (acc xs : List α) :
    revList acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [revList, ih, List.reverse_cons, List.append_assoc]

private theorem encodeOpsAux_spec (revOps : List IxOS.GpuIR.GpuOp) (acc : List UInt8) :
    IxOS.GpuIR.encodeOpsAux revOps acc =
      revOps.reverse.flatMap IxOS.GpuIR.encodeOpBytes ++ acc := by
  induction revOps generalizing acc with
  | nil => simp [IxOS.GpuIR.encodeOpsAux]
  | cons op rest ih =>
    simp only [IxOS.GpuIR.encodeOpsAux, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem encodeOpsBytes_spec (ops : List IxOS.GpuIR.GpuOp) :
    IxOS.GpuIR.encodeOpsBytes ops = ops.flatMap IxOS.GpuIR.encodeOpBytes := by
  simp [IxOS.GpuIR.encodeOpsBytes, encodeOpsAux_spec]

private theorem pushConst_prime_eq (acc : List UInt8) :
    pushConst 0 0x01 0x00 0x00 0x78 acc =
      (IxOS.GpuIR.encodeOpBytes (.constU32 0 IxOS.GpuIR.babyBearPrime)).reverse ++ acc := rfl

private theorem pushConst_mu_eq (acc : List UInt8) :
    pushConst 1 0xFF 0xFF 0xFF 0x77 acc =
      (IxOS.GpuIR.encodeOpBytes (.constU32 1 IxOS.GpuIR.babyBearMu)).reverse ++ acc := rfl

private theorem pushConstSmall_eq (dst v : UInt8) (acc : List UInt8) :
    pushConstSmall dst v acc =
      (IxOS.GpuIR.encodeOpBytes (.constU32 dst v.toUInt32)).reverse ++ acc := by
  unfold pushConstSmall pushInstr IxOS.GpuIR.encodeOpBytes IxOS.GpuIR.putU32LE
  have hv : v.toNat < 256 := v.toBitVec.isLt
  have h1 : v.toNat % 256 = v.toNat := Nat.mod_eq_of_lt hv
  have h2 : v.toNat / 256 = 0 := Nat.div_eq_of_lt hv
  have h3 : v.toNat / 65536 = 0 := Nat.div_eq_of_lt (by omega)
  have h4 : v.toNat / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
  have hb0 : UInt8.ofNat (v.toUInt32.toNat % 256) = v := by
    apply UInt8.toNat_inj.mp
    simp [h1]
  have hb1 : UInt8.ofNat (v.toUInt32.toNat / 256 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h2]
  have hb2 : UInt8.ofNat (v.toUInt32.toNat / 65536 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h3]
  have hb3 : UInt8.ofNat (v.toUInt32.toNat / 16777216 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h4]
  simp only [hb0, hb1, hb2, hb3, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil]

private theorem pushGetGid_eq (dst : UInt8) (acc : List UInt8) :
    pushGetGid dst acc = (IxOS.GpuIR.encodeOpBytes (.getGlobalIdX dst)).reverse ++ acc := rfl

private theorem pushGetLid_eq (dst : UInt8) (acc : List UInt8) :
    pushGetLid dst acc = (IxOS.GpuIR.encodeOpBytes (.getLocalIdX dst)).reverse ++ acc := rfl

private theorem pushLoadPush_eq (dst idx : UInt8) (acc : List UInt8) :
    pushLoadPush dst idx acc = (IxOS.GpuIR.encodeOpBytes (.loadPushConst dst idx)).reverse ++ acc := rfl

private theorem pushAdd_eq (dst a b : UInt8) (acc : List UInt8) :
    pushAdd dst a b acc = (IxOS.GpuIR.encodeOpBytes (.addU32 dst a b)).reverse ++ acc := rfl

private theorem pushSub_eq (dst a b : UInt8) (acc : List UInt8) :
    pushSub dst a b acc = (IxOS.GpuIR.encodeOpBytes (.subU32 dst a b)).reverse ++ acc := rfl

private theorem pushMulLo_eq (dst a b : UInt8) (acc : List UInt8) :
    pushMulLo dst a b acc = (IxOS.GpuIR.encodeOpBytes (.mulLoU32 dst a b)).reverse ++ acc := rfl

private theorem pushMulHi_eq (dst a b : UInt8) (acc : List UInt8) :
    pushMulHi dst a b acc = (IxOS.GpuIR.encodeOpBytes (.mulHiU32 dst a b)).reverse ++ acc := rfl

private theorem pushCmpLt_eq (dst a b : UInt8) (acc : List UInt8) :
    pushCmpLt dst a b acc = (IxOS.GpuIR.encodeOpBytes (.cmpLtU32 dst a b)).reverse ++ acc := rfl

private theorem pushCmpEq_eq (dst a b : UInt8) (acc : List UInt8) :
    pushCmpEq dst a b acc = (IxOS.GpuIR.encodeOpBytes (.cmpEqU32 dst a b)).reverse ++ acc := rfl

private theorem pushSelect_eq (dst a b cond : UInt8) (acc : List UInt8) :
    pushSelect dst a b cond acc =
      (IxOS.GpuIR.encodeOpBytes (.selectU32 dst a b cond)).reverse ++ acc := by
  unfold pushSelect pushInstr IxOS.GpuIR.encodeOpBytes IxOS.GpuIR.putU32LE
  have hc : cond.toNat < 256 := cond.toBitVec.isLt
  have h1 : cond.toNat % 256 = cond.toNat := Nat.mod_eq_of_lt hc
  have h2 : cond.toNat / 256 = 0 := Nat.div_eq_of_lt hc
  have h3 : cond.toNat / 65536 = 0 := Nat.div_eq_of_lt (by omega)
  have h4 : cond.toNat / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
  have hb0 : UInt8.ofNat (cond.toUInt32.toNat % 256) = cond := by
    apply UInt8.toNat_inj.mp; simp [h1]
  have hb1 : UInt8.ofNat (cond.toUInt32.toNat / 256 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h2]
  have hb2 : UInt8.ofNat (cond.toUInt32.toNat / 65536 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h3]
  have hb3 : UInt8.ofNat (cond.toUInt32.toNat / 16777216 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h4]
  simp only [hb0, hb1, hb2, hb3, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil]

private theorem pushLoad_eq (dst bind idx : UInt8) (acc : List UInt8) :
    pushLoad dst bind idx acc = (IxOS.GpuIR.encodeOpBytes (.loadU32 dst bind idx)).reverse ++ acc := rfl

private theorem pushStore_eq (bind idx val : UInt8) (acc : List UInt8) :
    pushStore bind idx val acc = (IxOS.GpuIR.encodeOpBytes (.storeU32 bind idx val)).reverse ++ acc := rfl

private theorem pushLdsLoad_eq (dst idx : UInt8) (acc : List UInt8) :
    pushLdsLoad dst idx acc = (IxOS.GpuIR.encodeOpBytes (.ldsLoadU32 dst idx)).reverse ++ acc := rfl

private theorem pushLdsStore_eq (idx val : UInt8) (acc : List UInt8) :
    pushLdsStore idx val acc = (IxOS.GpuIR.encodeOpBytes (.ldsStoreU32 idx val)).reverse ++ acc := rfl

private theorem pushGuardLt_eq (a b : UInt8) (acc : List UInt8) :
    pushGuardLt a b acc = (IxOS.GpuIR.encodeOpBytes (.guardLt a b)).reverse ++ acc := rfl

private theorem pushForBegin_eq (idx tc : UInt8) (acc : List UInt8) :
    pushForBegin idx tc acc =
      (IxOS.GpuIR.encodeOpBytes (.forBegin idx tc.toUInt32)).reverse ++ acc := by
  unfold pushForBegin pushInstr IxOS.GpuIR.encodeOpBytes IxOS.GpuIR.putU32LE
  have hc : tc.toNat < 256 := tc.toBitVec.isLt
  have h1 : tc.toNat % 256 = tc.toNat := Nat.mod_eq_of_lt hc
  have h2 : tc.toNat / 256 = 0 := Nat.div_eq_of_lt hc
  have h3 : tc.toNat / 65536 = 0 := Nat.div_eq_of_lt (by omega)
  have h4 : tc.toNat / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
  have hb0 : UInt8.ofNat (tc.toUInt32.toNat % 256) = tc := by
    apply UInt8.toNat_inj.mp; simp [h1]
  have hb1 : UInt8.ofNat (tc.toUInt32.toNat / 256 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h2]
  have hb2 : UInt8.ofNat (tc.toUInt32.toNat / 65536 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h3]
  have hb3 : UInt8.ofNat (tc.toUInt32.toNat / 16777216 % 256) = 0 := by
    apply UInt8.toNat_inj.mp; simp [h4]
  simp only [hb0, hb1, hb2, hb3, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil]

private theorem pushForEnd_eq (acc : List UInt8) :
    pushForEnd acc = (IxOS.GpuIR.encodeOpBytes .forEnd).reverse ++ acc := rfl

private theorem pushBbAdd_eq (dst a b : UInt8) (acc : List UInt8) :
    pushBbAdd dst a b acc =
      ((IxOS.GpuPoseidon2.emitBbAdd dst a b).flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushBbAdd IxOS.GpuPoseidon2.emitBbAdd
  simp only [pushAdd_eq, pushSub_eq, pushCmpLt_eq, pushSelect_eq,
    List.flatMap_cons, List.flatMap_nil, List.reverse_append, List.reverse_nil,
    List.nil_append, List.append_assoc]

private theorem pushBbMontMul_eq (dst a b : UInt8) (acc : List UInt8) :
    pushBbMontMul dst a b acc =
      ((IxOS.GpuPoseidon2.emitBbMontMul dst a b).flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushBbMontMul IxOS.GpuPoseidon2.emitBbMontMul
  simp only [pushMulLo_eq, pushMulHi_eq, pushCmpEq_eq, pushSelect_eq, pushAdd_eq,
    pushSub_eq, pushCmpLt_eq,
    List.flatMap_cons, List.flatMap_nil, List.reverse_append, List.reverse_nil,
    List.nil_append, List.append_assoc]

private theorem pushBbSbox7_eq (reg : UInt8) (acc : List UInt8) :
    pushBbSbox7 reg acc =
      ((IxOS.GpuPoseidon2.emitBbSbox7 reg).flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushBbSbox7 IxOS.GpuPoseidon2.emitBbSbox7
  simp only [pushBbMontMul_eq, List.flatMap_append, List.reverse_append, List.append_assoc]

private theorem pushMds4HalfBody_eq (acc : List UInt8) :
    pushMds4HalfBody acc =
      (IxOS.GpuPoseidon2.emitMds4HalfBody.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushMds4HalfBody IxOS.GpuPoseidon2.emitMds4HalfBody
  simp only [pushMulLo_eq, pushAdd_eq, pushLdsLoad_eq, pushLdsStore_eq, pushBbAdd_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
    List.reverse_nil, List.nil_append, List.append_assoc]

private theorem pushMdsExtCombineBody_eq (acc : List UInt8) :
    pushMdsExtCombineBody acc =
      (IxOS.GpuPoseidon2.emitMdsExtCombineBody.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushMdsExtCombineBody IxOS.GpuPoseidon2.emitMdsExtCombineBody
  simp only [pushAdd_eq, pushLdsLoad_eq, pushLdsStore_eq, pushBbAdd_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
    List.reverse_nil, List.nil_append, List.append_assoc]

private theorem pushMdsExternal8_eq (acc : List UInt8) :
    pushMdsExternal8 acc =
      (IxOS.GpuPoseidon2.emitMdsExternal8.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushMdsExternal8 IxOS.GpuPoseidon2.emitMdsExternal8
  simp only [pushForBegin_eq, pushMds4HalfBody_eq, pushForEnd_eq, pushMdsExtCombineBody_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
    List.reverse_nil, List.nil_append, List.append_assoc]
  rfl

private theorem pushExtLaneBody_eq (acc : List UInt8) :
    pushExtLaneBody acc =
      (IxOS.GpuPoseidon2.emitExtLaneBody.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushExtLaneBody IxOS.GpuPoseidon2.emitExtLaneBody
  simp only [pushAdd_eq, pushLdsLoad_eq, pushLoad_eq, pushBbAdd_eq, pushBbSbox7_eq,
    pushLdsStore_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.reverse_append, List.reverse_nil, List.nil_append, List.append_assoc]

private theorem pushExternalRounds4_eq (acc : List UInt8) :
    pushExternalRounds4 acc =
      (IxOS.GpuPoseidon2.emitExternalRounds4.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushExternalRounds4 IxOS.GpuPoseidon2.emitExternalRounds4
  simp only [pushForBegin_eq, pushExtLaneBody_eq, pushForEnd_eq, pushMdsExternal8_eq,
    pushAdd_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.reverse_append, List.reverse_nil, List.nil_append, List.append_assoc]
  rfl

private theorem pushIntSboxPrefix_eq (acc : List UInt8) :
    pushIntSboxPrefix acc =
      (IxOS.GpuPoseidon2.emitIntSboxPrefix.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushIntSboxPrefix IxOS.GpuPoseidon2.emitIntSboxPrefix
  simp only [pushLdsLoad_eq, pushLoad_eq, pushBbAdd_eq, pushBbSbox7_eq, pushLdsStore_eq,
    pushConstSmall_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.reverse_append, List.reverse_nil, List.nil_append, List.append_assoc]
  rfl

private theorem pushIntSumBody_eq (acc : List UInt8) :
    pushIntSumBody acc =
      (IxOS.GpuPoseidon2.emitIntSumBody.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushIntSumBody IxOS.GpuPoseidon2.emitIntSumBody
  simp only [pushAdd_eq, pushLdsLoad_eq, pushBbAdd_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
    List.nil_append, List.append_assoc]

private theorem pushIntDiagBody_eq (acc : List UInt8) :
    pushIntDiagBody acc =
      (IxOS.GpuPoseidon2.emitIntDiagBody.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushIntDiagBody IxOS.GpuPoseidon2.emitIntDiagBody
  simp only [pushAdd_eq, pushLdsLoad_eq, pushLoad_eq, pushBbMontMul_eq, pushBbAdd_eq,
    pushLdsStore_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.reverse_append, List.reverse_nil, List.nil_append, List.append_assoc]

private theorem pushInternalRounds13_eq (acc : List UInt8) :
    pushInternalRounds13 acc =
      (IxOS.GpuPoseidon2.emitInternalRounds13.flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushInternalRounds13 IxOS.GpuPoseidon2.emitInternalRounds13
  simp only [pushForBegin_eq, pushIntSboxPrefix_eq, pushIntSumBody_eq, pushForEnd_eq,
    pushIntDiagBody_eq, pushAdd_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.reverse_append, List.reverse_nil, List.nil_append, List.append_assoc]
  rfl

private theorem pushMerklePrologue_eq (acc : List UInt8) :
    pushMerklePrologue acc =
      ((IxOS.GpuPoseidon2.poseidon2PrologueInstrs 4).flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushMerklePrologue IxOS.GpuPoseidon2.poseidon2PrologueInstrs
    IxOS.GpuPoseidon2.poseidon2ProloguePrefix IxOS.GpuPoseidon2.poseidon2PrologueLoadBody
  simp only [pushGetGid_eq, pushLoadPush_eq, pushGuardLt_eq, pushConst_prime_eq,
    pushConst_mu_eq, pushConstSmall_eq, pushGetLid_eq, pushMulLo_eq, pushForBegin_eq,
    pushAdd_eq, pushLoad_eq, pushLdsStore_eq, pushForEnd_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
    List.reverse_nil, List.nil_append, List.append_assoc]
  rfl

private theorem pushMerkleEpilogue_eq (acc : List UInt8) :
    pushMerkleEpilogue acc =
      ((IxOS.GpuPoseidon2.poseidon2EpilogueInstrs 4).flatMap IxOS.GpuIR.encodeOpBytes).reverse ++ acc := by
  unfold pushMerkleEpilogue IxOS.GpuPoseidon2.poseidon2EpilogueInstrs
    IxOS.GpuPoseidon2.poseidon2EpilogueStoreBody
  simp only [pushForBegin_eq, pushAdd_eq, pushLdsLoad_eq, pushStore_eq, pushForEnd_eq,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
    List.reverse_nil, List.nil_append, List.append_assoc]
  rfl

/-- Exact machine-checked bit-for-bit parity between the zero-`NatLib` runtime bytecode
`poseidon2MerkleLayerBytecode` and `IxOS.GpuIR.encodeKernel IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel`. -/
theorem poseidon2MerkleLayerBytecode_eq :
    poseidon2MerkleLayerBytecode =
      IxOS.GpuIR.encodeKernel IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel := by
  unfold poseidon2MerkleLayerBytecode IxOS.Gpu.mkBytecode
    IxOS.GpuIR.encodeKernel IxOS.GpuIR.encodeKernelBytes
  apply congrArg ByteArray.mk
  apply congrArg List.toArray
  rw [revList_eq, List.append_nil]
  rw [pushMerkleEpilogue_eq, pushExternalRounds4_eq, pushInternalRounds13_eq,
      pushExternalRounds4_eq, pushMdsExternal8_eq, pushMerklePrologue_eq]
  have hlen : IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.instrs.length = 474 := by
    have hs := IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_encoded_size
    rw [IxOS.GpuIR.encodeKernel_size,
      show IxOS.GpuIR.headerSize IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel = 20 from rfl] at hs
    omega
  rw [show (IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.ldsWords == 0) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hlen, encodeOpsBytes_spec]
  let hdr : List UInt8 :=
    [ IxOS.GpuIR.magicByte0, IxOS.GpuIR.magicByte1, IxOS.GpuIR.magicByte2, IxOS.GpuIR.magicByte3
    , IxOS.GpuIR.formatVersionV2
    , IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.numRegs
    , IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.numBindings
    , IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.numPushConsts ] ++
    IxOS.GpuIR.putU16LE IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.wgSizeX ++
    IxOS.GpuIR.putU16LE (UInt16.ofNat 474) ++
    IxOS.GpuIR.putU32LE IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.bindingRwMask ++
    IxOS.GpuIR.putU16LE IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.ldsWords ++
    [0, 0]
  have hhdr : pushHeaderV2 28 3 1 0x10 0x00 0xDA 0x01 0x04 0x00 0x00 0x00 0x80 0x00 [] = hdr.reverse := rfl
  have hrev : ∀ (a b c d e f g : List UInt8),
      (g.reverse ++ (f.reverse ++ (e.reverse ++ (d.reverse ++ (c.reverse ++ (b.reverse ++ a.reverse)))))).reverse =
        a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) := by
    intro a b c d e f g
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [hhdr, hrev]
  have hins :
      IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel.instrs.flatMap IxOS.GpuIR.encodeOpBytes =
      (IxOS.GpuPoseidon2.poseidon2PrologueInstrs 4).flatMap IxOS.GpuIR.encodeOpBytes ++
      (IxOS.GpuPoseidon2.emitMdsExternal8.flatMap IxOS.GpuIR.encodeOpBytes ++
      (IxOS.GpuPoseidon2.emitExternalRounds4.flatMap IxOS.GpuIR.encodeOpBytes ++
      (IxOS.GpuPoseidon2.emitInternalRounds13.flatMap IxOS.GpuIR.encodeOpBytes ++
      (IxOS.GpuPoseidon2.emitExternalRounds4.flatMap IxOS.GpuIR.encodeOpBytes ++
       (IxOS.GpuPoseidon2.poseidon2EpilogueInstrs 4).flatMap IxOS.GpuIR.encodeOpBytes)))) := by
    change (IxOS.GpuPoseidon2.poseidon2PrologueInstrs 4 ++
      (IxOS.GpuPoseidon2.emitMdsExternal8 ++ IxOS.GpuPoseidon2.emitExternalRounds4 ++
        IxOS.GpuPoseidon2.emitInternalRounds13 ++ IxOS.GpuPoseidon2.emitExternalRounds4) ++
      IxOS.GpuPoseidon2.poseidon2EpilogueInstrs 4).flatMap IxOS.GpuIR.encodeOpBytes = _
    simp only [List.flatMap_append, List.append_assoc]
  rw [hins]

private theorem u64Eq_iff_eq (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (a ^^^ b).toNat.testBit i = false := by
        rw [hx]
        exact Nat.zero_testBit i
      rw [UInt64.toNat_xor, Nat.testBit_xor] at hi
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    | succ k =>
      rw [hx] at h; cases h
  · intro h; subst h
    have hx : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor, Nat.xor_self]
    rw [hx]

private theorem u64Lt_iff_lt {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = true ↔ a.toNat < b.toNat := by
  unfold u64Lt
  simp only [Bool.and_eq_true, Bool.not_eq_true', u64Eq_iff_eq]
  have hne : u64Eq a b = false ↔ a ≠ b := by
    cases h : u64Eq a b with
    | false =>
      refine ⟨fun _ heq => ?_, fun _ => rfl⟩
      rw [(u64Eq_iff_eq a b).mpr heq] at h
      cases h
    | true =>
      refine ⟨fun hc => (by cases hc), fun hne => False.elim (hne ((u64Eq_iff_eq a b).mp h))⟩
  rw [hne]
  constructor
  · rintro ⟨hshift, hneab⟩
    by_cases hlt : a.toNat < b.toNat
    · exact hlt
    · exfalso
      have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt hlt
      have hgt : b.toNat < a.toNat := by
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact False.elim (hneab (UInt64.toNat_inj.mp heq.symm))
        | inr hgt => exact hgt
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub]
        exact Nat.mod_eq_of_lt (by omega)
      have htop : ((b - a) >>> (63 : UInt64)).toNat = 1 := by
        rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
          Nat.shiftRight_eq_div_pow, hsub]
        omega
      have h0 : ((b - a) >>> (63 : UInt64)).toNat = 0 := by rw [hshift]; rfl
      omega
  · intro hlt
    have hneab : a ≠ b := fun heq => by rw [heq] at hlt; omega
    refine ⟨?_, hneab⟩
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow, UInt64.toNat_sub_of_le b a (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))]
    have : b.toNat - a.toNat < 2 ^ 63 := by omega
    exact Nat.div_eq_of_lt this

private theorem u32_xor_u64 (x y : UInt32) :
    (x.toUInt64 ^^^ y.toUInt64) = (x ^^^ y).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_xor]

private theorem u32_and_mask32 (x : UInt32) :
    (x.toUInt64 &&& 0xFFFFFFFF) = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64,
    show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem u32_shl_u64 (x : UInt32) (k : Nat) (hk : k < 32) :
    ((x.toUInt64 <<< UInt64.ofNat k) &&& 0xFFFFFFFF) = (x <<< UInt32.ofNat k).toUInt64 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
    simp only [UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    simp only [UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_shiftLeft, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one,
    hk64, hk32]
  by_cases hi : i < 32
  · simp [hi, (by omega : i < 64)]
  · simp [hi]

private theorem u32_shr_u64 (x : UInt32) (k : Nat) (hk : k < 32) :
    (x.toUInt64 >>> UInt64.ofNat k) = (x >>> UInt32.ofNat k).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
    simp only [UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    simp only [UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight,
    hk64, hk32]

private theorem rcNextU64_eq (s : UInt32) :
    rcNextU64 s.toUInt64 = (IxOS.GpuPoseidon2.rcNextState s).toUInt64 := by
  unfold rcNextU64 IxOS.GpuPoseidon2.rcNextState
  have h13 : (s.toUInt64 <<< (13 : UInt64)) &&& 0xFFFFFFFF = (s <<< (13 : UInt32)).toUInt64 :=
    u32_shl_u64 s 13 (by omega)
  have h17 : (s ^^^ (s <<< 13)).toUInt64 >>> (17 : UInt64) =
      ((s ^^^ (s <<< 13)) >>> (17 : UInt32)).toUInt64 :=
    u32_shr_u64 (s ^^^ (s <<< 13)) 17 (by omega)
  have h5 : (((s ^^^ (s <<< 13)) ^^^ ((s ^^^ (s <<< 13)) >>> 17)).toUInt64 <<< (5 : UInt64)) &&&
        (0xFFFFFFFF : UInt64) =
      (((s ^^^ (s <<< 13)) ^^^ ((s ^^^ (s <<< 13)) >>> 17)) <<< (5 : UInt32)).toUInt64 :=
    u32_shl_u64 ((s ^^^ (s <<< 13)) ^^^ ((s ^^^ (s <<< 13)) >>> 17)) 5 (by omega)
  dsimp only
  rw [h13, u32_xor_u64, u32_and_mask32, h17, u32_xor_u64, h5, u32_xor_u64, u32_and_mask32]

private theorem rcReduceU64_eq (s : UInt32) :
    rcReduceU64 s.toUInt64 = (IxOS.GpuPoseidon2.rcReduceBB s).toUInt64 := by
  unfold rcReduceU64 IxOS.GpuPoseidon2.rcReduceBB
  have hvEq : (s.toUInt64 &&& 0x7FFFFFFF).toNat = (s &&& 0x7FFFFFFF).toNat := by
    simp [UInt64.toNat_and, UInt32.toNat_and]
  have hvLt63 : (s.toUInt64 &&& 0x7FFFFFFF).toNat < 2 ^ 63 := by
    rw [hvEq]; exact Nat.lt_trans (s &&& 0x7FFFFFFF).toBitVec.isLt (by omega)
  have hpLt63 : babyBearPrime.toNat < 2 ^ 63 := by decide
  have hpEq : babyBearPrime.toNat = IxOS.GpuIR.babyBearPrime.toNat := by decide
  by_cases hlt : (s &&& 0x7FFFFFFF) < IxOS.GpuIR.babyBearPrime
  · have hltNat : (s.toUInt64 &&& 0x7FFFFFFF).toNat < babyBearPrime.toNat := by
      rw [hvEq, hpEq]; exact hlt
    have hcond : u64Lt (s.toUInt64 &&& 0x7FFFFFFF) babyBearPrime = true :=
      (u64Lt_iff_lt hvLt63 hpLt63).mpr hltNat
    simp only [hlt, hcond, ↓reduceIte]
    exact UInt64.toNat_inj.mp hvEq
  · have hgeNat : babyBearPrime.toNat ≤ (s.toUInt64 &&& 0x7FFFFFFF).toNat := by
      rw [hvEq, hpEq]; exact Nat.le_of_not_lt hlt
    have hcond : u64Lt (s.toUInt64 &&& 0x7FFFFFFF) babyBearPrime = false := by
      cases hc : u64Lt (s.toUInt64 &&& 0x7FFFFFFF) babyBearPrime
      · rfl
      · exfalso; have := (u64Lt_iff_lt hvLt63 hpLt63).mp hc; omega
    simp only [hlt, hcond, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hgeNat), UInt32.toNat_toUInt64,
      UInt32.toNat_sub_of_le _ _ (Nat.le_of_not_lt hlt), hvEq, hpEq]

private theorem bbRedcTail_eq
    (hi64 qpHi64 car64 : UInt64) (hi32 qpHi32 car32 : UInt32)
    (hhi : hi64.toNat = hi32.toNat) (hqp : qpHi64.toNat = qpHi32.toNat)
    (hcar : car64.toNat = car32.toNat)
    (hhiLt : hi32.toNat < IxOS.GpuIR.babyBearPrime.toNat)
    (hqpLt : qpHi32.toNat < IxOS.GpuIR.babyBearPrime.toNat)
    (hcarLe : car32.toNat ≤ 1) :
    let t64 := hi64 + qpHi64 + car64
    let t32 := hi32 + qpHi32 + car32
    (if u64Lt t64 babyBearPrime then t64 else t64 - babyBearPrime) =
      (if t32 < IxOS.GpuIR.babyBearPrime then t32 else t32 - IxOS.GpuIR.babyBearPrime).toUInt64 := by
  have hpVal : IxOS.GpuIR.babyBearPrime.toNat = 2013265921 := by decide
  have hpEq : babyBearPrime.toNat = IxOS.GpuIR.babyBearPrime.toNat := by decide
  have hpLt63 : babyBearPrime.toNat < 2 ^ 63 := by decide
  have htEq : (hi64 + qpHi64 + car64).toNat = (hi32 + qpHi32 + car32).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_add, UInt32.toNat_add, hhi, hqp, hcar]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have htLt63 : (hi64 + qpHi64 + car64).toNat < 2 ^ 63 := by
    rw [htEq]; exact Nat.lt_trans (hi32 + qpHi32 + car32).toBitVec.isLt (by omega)
  dsimp only
  by_cases hlt : hi32 + qpHi32 + car32 < IxOS.GpuIR.babyBearPrime
  · have hcond : u64Lt (hi64 + qpHi64 + car64) babyBearPrime = true :=
      (u64Lt_iff_lt htLt63 hpLt63).mpr (by rw [htEq, hpEq]; exact hlt)
    simp only [hlt, hcond, ↓reduceIte]
    exact UInt64.toNat_inj.mp htEq
  · have hge : babyBearPrime.toNat ≤ (hi64 + qpHi64 + car64).toNat := by
      rw [htEq, hpEq]; exact Nat.le_of_not_lt hlt
    have hcond : u64Lt (hi64 + qpHi64 + car64) babyBearPrime = false := by
      cases hc : u64Lt (hi64 + qpHi64 + car64) babyBearPrime
      · rfl
      · exfalso; have := (u64Lt_iff_lt htLt63 hpLt63).mp hc; omega
    simp only [hlt, hcond, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ babyBearPrime (UInt64.le_iff_toNat_le.mpr hge),
      UInt32.toNat_toUInt64,
      UInt32.toNat_sub_of_le _ IxOS.GpuIR.babyBearPrime (Nat.le_of_not_lt hlt),
      htEq, hpEq]

private theorem bbMontMulU64_eq (a b : UInt32)
    (ha : a.toNat < IxOS.GpuIR.babyBearPrime.toNat)
    (hb : b.toNat < IxOS.GpuIR.babyBearPrime.toNat) :
    bbMontMulU64 a.toUInt64 b.toUInt64 = (IxOS.GpuIR.bbMontMul a b).toUInt64 := by
  unfold bbMontMulU64 IxOS.GpuIR.bbMontMul IxOS.GpuIR.bbMontRedc
  have hpVal : IxOS.GpuIR.babyBearPrime.toNat = 2013265921 := by decide
  have hpEq : babyBearPrime.toNat = IxOS.GpuIR.babyBearPrime.toNat := by decide
  have hmuEq : babyBearMu.toNat = IxOS.GpuIR.babyBearMu.toNat := by decide
  have hmuVal : IxOS.GpuIR.babyBearMu.toNat = 2013265919 := by decide
  have habLe : a.toNat * b.toNat ≤ 2013265920 * 2013265920 :=
    Nat.mul_le_mul (by omega) (by omega)
  have habLt64 : a.toNat * b.toNat < 2 ^ 64 := by omega
  have habDivLtP : a.toNat * b.toNat / 2 ^ 32 < IxOS.GpuIR.babyBearPrime.toNat := by
    rw [hpVal]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hloEq : (a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF).toNat = (a * b).toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt32.toNat_mul, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt habLt64]
  have hhiLtP : ((a.toUInt64 * b.toUInt64) >>> (32 : UInt64)).toNat < IxOS.GpuIR.babyBearPrime.toNat := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt habLt64]
    exact habDivLtP
  have hhiEq : ((a.toUInt64 * b.toUInt64) >>> (32 : UInt64)).toNat =
      (((a.toUInt64 * b.toUInt64) >>> 32).toUInt32).toNat := by
    rw [UInt64.toNat_toUInt32]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hloMuLe : (a * b).toNat * IxOS.GpuIR.babyBearMu.toNat ≤ (2 ^ 32 - 1) * 2013265919 := by
    have h1 : (a * b).toNat < 2 ^ 32 := (a * b).toBitVec.isLt
    exact Nat.mul_le_mul (by omega) (by omega)
  have hloMuLt64 : (a * b).toNat * IxOS.GpuIR.babyBearMu.toNat < 2 ^ 64 := by omega
  have hqEq : (((a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF) * babyBearMu) &&& 0xFFFFFFFF).toNat =
      ((a * b) * IxOS.GpuIR.babyBearMu).toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_mul, hloEq, hmuEq,
      show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hloMuLt64, ← UInt32.toNat_mul]
  have hqpLe : (a * b * IxOS.GpuIR.babyBearMu).toNat * IxOS.GpuIR.babyBearPrime.toNat ≤
      (2 ^ 32 - 1) * 2013265921 := by
    have h1 : (a * b * IxOS.GpuIR.babyBearMu).toNat < 2 ^ 32 :=
      (a * b * IxOS.GpuIR.babyBearMu).toBitVec.isLt
    exact Nat.mul_le_mul (by omega) (by omega)
  have hqpLt64 : (a * b * IxOS.GpuIR.babyBearMu).toNat * IxOS.GpuIR.babyBearPrime.toNat < 2 ^ 64 := by
    omega
  have hqpDivLtP :
      (a * b * IxOS.GpuIR.babyBearMu).toNat * IxOS.GpuIR.babyBearPrime.toNat / 2 ^ 32 <
        IxOS.GpuIR.babyBearPrime.toNat := by
    have hlt : (a * b * IxOS.GpuIR.babyBearMu).toNat * IxOS.GpuIR.babyBearPrime.toNat <
        2 ^ 32 * 2013265921 := by omega
    rw [hpVal]
    exact Nat.div_lt_of_lt_mul hlt
  have hqpHiEq :
      ((((a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF) * babyBearMu &&& 0xFFFFFFFF) *
        babyBearPrime) >>> (32 : UInt64)).toNat =
      ((((a * b * IxOS.GpuIR.babyBearMu).toUInt64 * IxOS.GpuIR.babyBearPrime.toUInt64) >>> 32).toUInt32).toNat := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, hqEq, hpEq,
      UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul,
      UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hqpLt64]
    exact (Nat.mod_eq_of_lt (Nat.lt_trans hqpDivLtP (by omega))).symm
  have hqpBound :
      ((((a * b * IxOS.GpuIR.babyBearMu).toUInt64 * IxOS.GpuIR.babyBearPrime.toUInt64) >>> 32).toUInt32).toNat <
        IxOS.GpuIR.babyBearPrime.toNat := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul,
      UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hqpLt64, Nat.mod_eq_of_lt (Nat.lt_trans hqpDivLtP (by omega))]
    exact hqpDivLtP
  have hcarryEq :
      (if u64Eq (a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF) 0 then (0 : UInt64) else 1).toNat =
      (if a * b == 0 then (0 : UInt32) else 1).toNat := by
    by_cases h0 : a * b = 0
    · have h0u : a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF = 0 :=
        UInt64.toNat_inj.mp (by rw [hloEq, h0]; rfl)
      simp [(u64Eq_iff_eq _ _).mpr h0u, h0]
    · have h0u : u64Eq (a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF) 0 = false := by
        cases hc : u64Eq (a.toUInt64 * b.toUInt64 &&& 0xFFFFFFFF) 0
        · rfl
        · exfalso
          have h1 := (u64Eq_iff_eq _ _).mp hc
          have h2 : (a * b).toNat = 0 := by rw [← hloEq, h1]; rfl
          exact h0 (UInt32.toNat_inj.mp h2)
      have hbeq : (a * b == 0) = false := beq_false_of_ne h0
      simp [h0u, hbeq]
  have hcarBound : (if a * b == 0 then (0 : UInt32) else 1).toNat ≤ 1 := by
    split <;> decide
  exact bbRedcTail_eq _ _ _ _ _ _ hhiEq hqpHiEq hcarryEq (by rw [← hhiEq]; exact hhiLtP) hqpBound hcarBound

private theorem rcWordMontU64_eq (s : UInt32) :
    rcWordMontU64 s.toUInt64 = (IxOS.GpuPoseidon2.rcWordMont s).toUInt64 := by
  unfold rcWordMontU64 IxOS.GpuPoseidon2.rcWordMont IxOS.GpuIR.bbToMont
  rw [rcReduceU64_eq]
  have hr2 : babyBearR2 = IxOS.GpuIR.babyBearR2.toUInt64 := rfl
  rw [hr2]
  exact bbMontMulU64_eq (IxOS.GpuPoseidon2.rcReduceBB s) IxOS.GpuIR.babyBearR2
    (IxOS.GpuPoseidon2.rcReduceBB_lt_prime s) IxOS.GpuPoseidon2.babyBearR2_lt_prime

private theorem pushFullRoundRev_eq (s : UInt32) (acc : List UInt64) :
    pushFullRoundRev s.toUInt64 acc =
      ((IxOS.GpuPoseidon2.genFullRoundRow s).2.toUInt64,
       ((IxOS.GpuPoseidon2.genFullRoundRow s).1.map UInt32.toUInt64).reverse ++ acc) := by
  unfold pushFullRoundRev IxOS.GpuPoseidon2.genFullRoundRow
  simp only [rcNextU64_eq, rcWordMontU64_eq, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

private theorem pushPartialRoundRev_eq (s : UInt32) (acc : List UInt64) :
    pushPartialRoundRev s.toUInt64 acc =
      ((IxOS.GpuPoseidon2.genPartialRoundRow s).2.toUInt64,
       ((IxOS.GpuPoseidon2.genPartialRoundRow s).1.map UInt32.toUInt64).reverse ++ acc) := by
  unfold pushPartialRoundRev IxOS.GpuPoseidon2.genPartialRoundRow
  simp only [rcNextU64_eq, rcWordMontU64_eq, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rfl

private theorem pushFullRoundsRev_succ (n : UInt64) (h : 0 < n.toNat) (s : UInt64) (acc : List UInt64) :
    pushFullRoundsRev n s acc =
      let (s', acc') := pushFullRoundRev s acc
      pushFullRoundsRev (n - 1) s' acc' := by
  conv => lhs; unfold pushFullRoundsRev
  cases hn : n.toNat with
  | zero => omega
  | succ k => rfl

private theorem pushPartialRoundsRev_succ (n : UInt64) (h : 0 < n.toNat) (s : UInt64) (acc : List UInt64) :
    pushPartialRoundsRev n s acc =
      let (s', acc') := pushPartialRoundRev s acc
      pushPartialRoundsRev (n - 1) s' acc' := by
  conv => lhs; unfold pushPartialRoundsRev
  cases hn : n.toNat with
  | zero => omega
  | succ k => rfl

private theorem pushFullRoundsRev_step (n n' : UInt64) (s : UInt32) (acc : List UInt64)
    (hn : 0 < n.toNat) (hsub : n - 1 = n') :
    pushFullRoundsRev n s.toUInt64 acc =
      pushFullRoundsRev n' (IxOS.GpuPoseidon2.genFullRoundRow s).2.toUInt64
        (((IxOS.GpuPoseidon2.genFullRoundRow s).1.map UInt32.toUInt64).reverse ++ acc) := by
  rw [pushFullRoundsRev_succ n hn, pushFullRoundRev_eq]
  dsimp only
  rw [hsub]

private theorem pushPartialRoundsRev_step (n n' : UInt64) (s : UInt32) (acc : List UInt64)
    (hn : 0 < n.toNat) (hsub : n - 1 = n') :
    pushPartialRoundsRev n s.toUInt64 acc =
      pushPartialRoundsRev n' (IxOS.GpuPoseidon2.genPartialRoundRow s).2.toUInt64
        (((IxOS.GpuPoseidon2.genPartialRoundRow s).1.map UInt32.toUInt64).reverse ++ acc) := by
  rw [pushPartialRoundsRev_succ n hn, pushPartialRoundRev_eq]
  dsimp only
  rw [hsub]

private theorem pushFullRoundsRev_0 (s : UInt64) (acc : List UInt64) :
    pushFullRoundsRev 0 s acc = (s, acc) := by
  unfold pushFullRoundsRev; rfl

private theorem pushPartialRoundsRev_0 (s : UInt64) (acc : List UInt64) :
    pushPartialRoundsRev 0 s acc = (s, acc) := by
  unfold pushPartialRoundsRev; rfl

private theorem genRoundConstsAux_full (rem round : Nat) (s : UInt32) (acc : List (List UInt32))
    (h : (IxOS.GpuPoseidon2.halfFullRounds ≤ round &&
          round < IxOS.GpuPoseidon2.halfFullRounds + IxOS.GpuPoseidon2.partialRounds) = false) :
    IxOS.GpuPoseidon2.genRoundConstsAux (rem + 1) round s acc =
      IxOS.GpuPoseidon2.genRoundConstsAux rem (round + 1)
        (IxOS.GpuPoseidon2.genFullRoundRow s).2
        ((IxOS.GpuPoseidon2.genFullRoundRow s).1 :: acc) := by
  dsimp only [IxOS.GpuPoseidon2.genRoundConstsAux]
  simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem genRoundConstsAux_partial (rem round : Nat) (s : UInt32) (acc : List (List UInt32))
    (h : (IxOS.GpuPoseidon2.halfFullRounds ≤ round &&
          round < IxOS.GpuPoseidon2.halfFullRounds + IxOS.GpuPoseidon2.partialRounds) = true) :
    IxOS.GpuPoseidon2.genRoundConstsAux (rem + 1) round s acc =
      IxOS.GpuPoseidon2.genRoundConstsAux rem (round + 1)
        (IxOS.GpuPoseidon2.genPartialRoundRow s).2
        ((IxOS.GpuPoseidon2.genPartialRoundRow s).1 :: acc) := by
  dsimp only [IxOS.GpuPoseidon2.genRoundConstsAux]
  simp only [h, ↓reduceIte]

private theorem genRoundConstsAux_zero (round : Nat) (s : UInt32) (acc : List (List UInt32)) :
    IxOS.GpuPoseidon2.genRoundConstsAux 0 round s acc = acc.reverse.flatten := rfl

/-- Exact machine-checked bit-for-bit parity between the zero-`NatLib` runtime constant table
`poseidon2ConstBufU64` and `IxOS.GpuPoseidon2.poseidon2ConstBuf.map UInt32.toUInt64`. -/
theorem poseidon2ConstBufU64_eq :
    poseidon2ConstBufU64 = IxOS.GpuPoseidon2.poseidon2ConstBuf.map UInt32.toUInt64 := by
  unfold poseidon2ConstBufU64 IxOS.GpuPoseidon2.poseidon2ConstBuf IxOS.GpuPoseidon2.poseidon2RoundConsts
  rw [IxOS.GpuPoseidon2.montDiag8_eq]
  have hseed : (0x49585032 : UInt64) = IxOS.GpuPoseidon2.rcSeed.toUInt64 := rfl
  rw [hseed]
  rw [pushFullRoundsRev_step 4 3 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_step 3 2 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_step 2 1 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_step 1 0 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_0]
  dsimp only
  rw [pushPartialRoundsRev_step 13 12 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 12 11 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 11 10 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 10 9 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 9 8 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 8 7 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 7 6 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 6 5 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 5 4 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 4 3 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 3 2 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 2 1 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_step 1 0 _ _ (by decide) rfl]
  rw [pushPartialRoundsRev_0]
  dsimp only
  rw [pushFullRoundsRev_step 4 3 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_step 3 2 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_step 2 1 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_step 1 0 _ _ (by decide) rfl]
  rw [pushFullRoundsRev_0]
  dsimp only
  rw [revList_eq, List.append_nil]
  rw [show IxOS.GpuPoseidon2.totalRounds = 21 from rfl]
  rw [genRoundConstsAux_full 20 0 _ _ (by decide)]
  rw [genRoundConstsAux_full 19 1 _ _ (by decide)]
  rw [genRoundConstsAux_full 18 2 _ _ (by decide)]
  rw [genRoundConstsAux_full 17 3 _ _ (by decide)]
  rw [genRoundConstsAux_partial 16 4 _ _ (by decide)]
  rw [genRoundConstsAux_partial 15 5 _ _ (by decide)]
  rw [genRoundConstsAux_partial 14 6 _ _ (by decide)]
  rw [genRoundConstsAux_partial 13 7 _ _ (by decide)]
  rw [genRoundConstsAux_partial 12 8 _ _ (by decide)]
  rw [genRoundConstsAux_partial 11 9 _ _ (by decide)]
  rw [genRoundConstsAux_partial 10 10 _ _ (by decide)]
  rw [genRoundConstsAux_partial 9 11 _ _ (by decide)]
  rw [genRoundConstsAux_partial 8 12 _ _ (by decide)]
  rw [genRoundConstsAux_partial 7 13 _ _ (by decide)]
  rw [genRoundConstsAux_partial 6 14 _ _ (by decide)]
  rw [genRoundConstsAux_partial 5 15 _ _ (by decide)]
  rw [genRoundConstsAux_partial 4 16 _ _ (by decide)]
  rw [genRoundConstsAux_full 3 17 _ _ (by decide)]
  rw [genRoundConstsAux_full 2 18 _ _ (by decide)]
  rw [genRoundConstsAux_full 1 19 _ _ (by decide)]
  rw [genRoundConstsAux_full 0 20 _ _ (by decide)]
  rw [genRoundConstsAux_zero]
  simp only [List.reverse_cons, List.reverse_nil, List.reverse_append, List.reverse_reverse,
    List.flatten_cons, List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
    List.append_nil, List.nil_append, List.cons_append, List.append_assoc]
  rfl

/-- Compile-time verification that all Stage 1/2/3 concrete witness lists and checksums match
`IxOS.GpuIR` and `IxOS.GpuPoseidon2` exactly. -/
theorem stage3_witnesses_match :
    sumU32List expectReduceParts = expectReduceTotal ∧
    matMulA = IxOS.GpuIR.matMulWitnessA.map UInt32.toUInt64 ∧
    matMulB = IxOS.GpuIR.matMulWitnessB.map UInt32.toUInt64 ∧
    expectMatC = IxOS.GpuIR.matMulWitnessC.map UInt32.toUInt64 ∧
    sumU32List expectMatC = expectMatCSum ∧
    expectMerkleRoot =
      let r := IxOS.GpuPoseidon2.merkleRoot
        [(1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16)]
      [r.1.toUInt64, r.2.1.toUInt64, r.2.2.1.toUInt64, r.2.2.2.toUInt64] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [IxOS.GpuPoseidon2.poseidon2_avalanche_witness.2.2.2.2.2.2]
  rfl

/-! ## 5. Factored Per-Stage State Machine (`ixGpuStage3Step`) -/

/-- Stage 1 phases: 4-core parallel SIMT LDS tree reduction (`reduceSumBytecode`). -/
inductive S1Phase where
  | start
  | afterSetWorkers
  | afterAllocIn
  | afterAllocPart
  | afterWriteIn
  | afterProgRed
  | afterDispRed
  | afterFenceRed
  | afterReadPart
  | afterFreeIn
  | afterFreePart
  | afterDestroyRed

/-- Stage 2 phases: bounded-loop 4×4 matrix multiplication (`matMulBytecode`). -/
inductive S2Phase where
  | allocA
  | afterAllocA
  | afterAllocB
  | afterAllocC
  | afterWriteA
  | afterWriteB
  | afterProgMat
  | afterDispMat
  | afterFenceMat
  | afterReadC
  | afterFreeA
  | afterFreeB
  | afterFreeC
  | afterDestroyMat

/-- Stage 3 GPU resource handles for the live BabyBear Poseidon2 Merkle tree commitment. -/
structure S3Handles where
  bufConst   : UInt64
  bufL0Plain : UInt64
  bufL0Mont  : UInt64
  bufL1      : UInt64
  bufL2      : UInt64
  bufScale   : UInt64
  bufRoot    : UInt64
  progMont   : UInt64
  progP2     : UInt64

private def initS3Handles : S3Handles :=
  { bufConst := 0, bufL0Plain := 0, bufL0Mont := 0, bufL1 := 0, bufL2 := 0
  , bufScale := 0, bufRoot := 0, progMont := 0, progP2 := 0 }

/-- Stage 3 phases: live 2-layer BabyBear Poseidon2 Merkle tree commitment + clean teardown. -/
inductive S3Phase where
  | allocConst
  | afterAllocConst
  | afterAllocL0Plain
  | afterAllocL0Mont
  | afterAllocL1
  | afterAllocL2
  | afterAllocScale
  | afterAllocRoot
  | afterWriteConst
  | afterWriteL0Plain
  | afterFillR2
  | afterProgMont
  | afterProgP2
  | afterDispToMont
  | afterFenceToMont
  | afterDispL1
  | afterFenceL1
  | afterDispL2
  | afterFenceL2
  | afterFillOne
  | afterDispFromMont
  | afterFenceFromMont
  | afterReadRoot
  | afterFreeConst
  | afterFreeL0Plain
  | afterFreeL0Mont
  | afterFreeL1
  | afterFreeL2
  | afterFreeScale
  | afterFreeRoot
  | afterDestroyMont
  | afterDestroyP2
  | afterQuit
  | logDone
  | doneOk

/-- Factored user state for `ixGpuStage3Step`: each stage carries only its own live handles. -/
inductive Stage3State where
  | s1 (p : S1Phase) (bufIn bufPart progRed : UInt64)
  | s2 (p : S2Phase) (bufA bufB bufC progMat : UInt64)
  | s3 (p : S3Phase) (h : S3Handles)
  | doneFail

private def initStage3State : Stage3State :=
  Stage3State.s1 S1Phase.start 0 0 0

private def failStage3 (stage code : UInt64) : GpuAction Stage3State :=
  GpuAction.log 859 stage code Stage3State.doneFail

/-! ### Stage 1 Handler (4-Core Parallel SIMT LDS Tree Reduction) -/

private def handleS1 (p : S1Phase) (bufIn bufPart progRed : UInt64)
    (ev : GpuClientEvent) : GpuAction Stage3State :=
  match p with
  | S1Phase.start =>
    GpuAction.rpc GpuCap.root (GpuCap.setWorkersReq 4)
      (Stage3State.s1 S1Phase.afterSetWorkers bufIn bufPart progRed)
  | S1Phase.afterSetWorkers =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 4 then
        GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 1024 bufRO)
          (Stage3State.s1 S1Phase.afterAllocIn bufIn bufPart progRed)
      else
        failStage3 10 n
    | _ => failStage3 11 (respErrCode ev)
  | S1Phase.afterAllocIn =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 16 bufRW)
        (Stage3State.s1 S1Phase.afterAllocPart id bufPart progRed)
    | _ => failStage3 12 (respErrCode ev)
  | S1Phase.afterAllocPart =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.writeBufReq bufIn 0 (encodeU32LeList (genSeq 256)))
        (Stage3State.s1 S1Phase.afterWriteIn bufIn id progRed)
    | _ => failStage3 13 (respErrCode ev)
  | S1Phase.afterWriteIn =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 1024 then
        GpuAction.rpc GpuCap.root (GpuCap.createProgramReq reduceSumBytecode)
          (Stage3State.s1 S1Phase.afterProgRed bufIn bufPart progRed)
      else
        failStage3 14 n
    | _ => failStage3 15 (respErrCode ev)
  | S1Phase.afterProgRed =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.dispatchReq pid 256 bufIn bufPart 0 0 256 0)
        (Stage3State.s1 S1Phase.afterDispRed bufIn bufPart pid)
    | _ => failStage3 16 (respErrCode ev)
  | S1Phase.afterDispRed =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage3State.s1 S1Phase.afterFenceRed bufIn bufPart progRed)
    | _ => failStage3 17 (respErrCode ev)
  | S1Phase.afterFenceRed =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq bufPart 0 16)
        (Stage3State.s1 S1Phase.afterReadPart bufIn bufPart progRed)
    | _ => failStage3 18 (respErrCode ev)
  | S1Phase.afterReadPart =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let parts := decodeU32LeList bs
      let total := sumU32List parts
      if u32ListEq parts expectReduceParts && u64Eq total expectReduceTotal then
        GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bufIn)
          (Stage3State.s1 S1Phase.afterFreeIn bufIn bufPart progRed)
      else
        failStage3 19 total
    | _ => failStage3 20 (respErrCode ev)
  | S1Phase.afterFreeIn =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bufPart)
        (Stage3State.s1 S1Phase.afterFreePart 0 bufPart progRed)
    | _ => failStage3 21 (respErrCode ev)
  | S1Phase.afterFreePart =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq progRed)
        (Stage3State.s1 S1Phase.afterDestroyRed 0 0 progRed)
    | _ => failStage3 22 (respErrCode ev)
  | S1Phase.afterDestroyRed =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.log 850 4 expectReduceTotal
        (Stage3State.s2 S2Phase.allocA 0 0 0 0)
    | _ => failStage3 23 (respErrCode ev)

/-! ### Stage 2 Handler (Bounded-Loop 4×4 Matrix Multiplication) -/

private def handleS2 (p : S2Phase) (bufA bufB bufC progMat : UInt64)
    (ev : GpuClientEvent) : GpuAction Stage3State :=
  match p with
  | S2Phase.allocA =>
    GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRO)
      (Stage3State.s2 S2Phase.afterAllocA bufA bufB bufC progMat)
  | S2Phase.afterAllocA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRO)
        (Stage3State.s2 S2Phase.afterAllocB id bufB bufC progMat)
    | _ => failStage3 30 (respErrCode ev)
  | S2Phase.afterAllocB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRW)
        (Stage3State.s2 S2Phase.afterAllocC bufA id bufC progMat)
    | _ => failStage3 31 (respErrCode ev)
  | S2Phase.afterAllocC =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.writeBufReq bufA 0 (encodeU32LeList matMulA))
        (Stage3State.s2 S2Phase.afterWriteA bufA bufB id progMat)
    | _ => failStage3 32 (respErrCode ev)
  | S2Phase.afterWriteA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.writeBufReq bufB 0 (encodeU32LeList matMulB))
          (Stage3State.s2 S2Phase.afterWriteB bufA bufB bufC progMat)
      else
        failStage3 33 n
    | _ => failStage3 34 (respErrCode ev)
  | S2Phase.afterWriteB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.createProgramReq matMulBytecode)
          (Stage3State.s2 S2Phase.afterProgMat bufA bufB bufC progMat)
      else
        failStage3 35 n
    | _ => failStage3 36 (respErrCode ev)
  | S2Phase.afterProgMat =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.dispatchReq pid 16 bufA bufB bufC 0 0 0)
        (Stage3State.s2 S2Phase.afterDispMat bufA bufB bufC pid)
    | _ => failStage3 37 (respErrCode ev)
  | S2Phase.afterDispMat =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage3State.s2 S2Phase.afterFenceMat bufA bufB bufC progMat)
    | _ => failStage3 38 (respErrCode ev)
  | S2Phase.afterFenceMat =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq bufC 0 64)
        (Stage3State.s2 S2Phase.afterReadC bufA bufB bufC progMat)
    | _ => failStage3 39 (respErrCode ev)
  | S2Phase.afterReadC =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let matC := decodeU32LeList bs
      let total := sumU32List matC
      if u32ListEq matC expectMatC && u64Eq total expectMatCSum then
        GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bufA)
          (Stage3State.s2 S2Phase.afterFreeA bufA bufB bufC progMat)
      else
        failStage3 40 total
    | _ => failStage3 41 (respErrCode ev)
  | S2Phase.afterFreeA =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bufB)
        (Stage3State.s2 S2Phase.afterFreeB 0 bufB bufC progMat)
    | _ => failStage3 42 (respErrCode ev)
  | S2Phase.afterFreeB =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq bufC)
        (Stage3State.s2 S2Phase.afterFreeC 0 0 bufC progMat)
    | _ => failStage3 43 (respErrCode ev)
  | S2Phase.afterFreeC =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq progMat)
        (Stage3State.s2 S2Phase.afterDestroyMat 0 0 0 progMat)
    | _ => failStage3 44 (respErrCode ev)
  | S2Phase.afterDestroyMat =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.log 851 16 expectMatCSum
        (Stage3State.s3 S3Phase.allocConst initS3Handles)
    | _ => failStage3 45 (respErrCode ev)

/-! ### Stage 3 Handler (Live BabyBear Poseidon2 2-to-1 Merkle Tree Commitment & Teardown) -/

private def handleS3 (p : S3Phase) (h : S3Handles)
    (ev : GpuClientEvent) : GpuAction Stage3State :=
  match p with
  | S3Phase.allocConst =>
    GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 704 bufRO)
      (Stage3State.s3 S3Phase.afterAllocConst h)
  | S3Phase.afterAllocConst =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRO)
        (Stage3State.s3 S3Phase.afterAllocL0Plain { h with bufConst := id })
    | _ => failStage3 50 (respErrCode ev)
  | S3Phase.afterAllocL0Plain =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRW)
        (Stage3State.s3 S3Phase.afterAllocL0Mont { h with bufL0Plain := id })
    | _ => failStage3 51 (respErrCode ev)
  | S3Phase.afterAllocL0Mont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 32 bufRW)
        (Stage3State.s3 S3Phase.afterAllocL1 { h with bufL0Mont := id })
    | _ => failStage3 52 (respErrCode ev)
  | S3Phase.afterAllocL1 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 16 bufRW)
        (Stage3State.s3 S3Phase.afterAllocL2 { h with bufL1 := id })
    | _ => failStage3 53 (respErrCode ev)
  | S3Phase.afterAllocL2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 64 bufRW)
        (Stage3State.s3 S3Phase.afterAllocScale { h with bufL2 := id })
    | _ => failStage3 54 (respErrCode ev)
  | S3Phase.afterAllocScale =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.allocBufReq 16 bufRW)
        (Stage3State.s3 S3Phase.afterAllocRoot { h with bufScale := id })
    | _ => failStage3 55 (respErrCode ev)
  | S3Phase.afterAllocRoot =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle id) _ =>
      let h1 := { h with bufRoot := id }
      GpuAction.rpc GpuCap.root
        (GpuCap.writeBufReq h1.bufConst 0 (encodeU32LeList poseidon2ConstBufU64))
        (Stage3State.s3 S3Phase.afterWriteConst h1)
    | _ => failStage3 56 (respErrCode ev)
  | S3Phase.afterWriteConst =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 704 then
        GpuAction.rpc GpuCap.root
          (GpuCap.writeBufReq h.bufL0Plain 0 (encodeU32LeList (genSeq 16)))
          (Stage3State.s3 S3Phase.afterWriteL0Plain h)
      else
        failStage3 57 n
    | _ => failStage3 58 (respErrCode ev)
  | S3Phase.afterWriteL0Plain =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.fillBufReq h.bufScale 0 64 babyBearR2)
          (Stage3State.s3 S3Phase.afterFillR2 h)
      else
        failStage3 59 n
    | _ => failStage3 60 (respErrCode ev)
  | S3Phase.afterFillR2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 64 then
        GpuAction.rpc GpuCap.root (GpuCap.createProgramReq babyBearMontMulBytecode)
          (Stage3State.s3 S3Phase.afterProgMont h)
      else
        failStage3 61 n
    | _ => failStage3 62 (respErrCode ev)
  | S3Phase.afterProgMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.createProgramReq poseidon2MerkleLayerBytecode)
        (Stage3State.s3 S3Phase.afterProgP2 { h with progMont := pid })
    | _ => failStage3 63 (respErrCode ev)
  | S3Phase.afterProgP2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle pid) _ =>
      let h1 := { h with progP2 := pid }
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq h1.progMont 16 h1.bufL0Plain h1.bufScale h1.bufL0Mont 0 16 0)
        (Stage3State.s3 S3Phase.afterDispToMont h1)
    | _ => failStage3 64 (respErrCode ev)
  | S3Phase.afterDispToMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage3State.s3 S3Phase.afterFenceToMont h)
    | _ => failStage3 65 (respErrCode ev)
  | S3Phase.afterFenceToMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq h.progP2 2 h.bufL0Mont h.bufConst h.bufL1 0 2 0)
        (Stage3State.s3 S3Phase.afterDispL1 h)
    | _ => failStage3 66 (respErrCode ev)
  | S3Phase.afterDispL1 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage3State.s3 S3Phase.afterFenceL1 h)
    | _ => failStage3 67 (respErrCode ev)
  | S3Phase.afterFenceL1 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root
        (GpuCap.dispatchReq h.progP2 1 h.bufL1 h.bufConst h.bufL2 0 1 0)
        (Stage3State.s3 S3Phase.afterDispL2 h)
    | _ => failStage3 68 (respErrCode ev)
  | S3Phase.afterDispL2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage3State.s3 S3Phase.afterFenceL2 h)
    | _ => failStage3 69 (respErrCode ev)
  | S3Phase.afterFenceL2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.fillBufReq h.bufScale 0 16 1)
        (Stage3State.s3 S3Phase.afterFillOne h)
    | _ => failStage3 70 (respErrCode ev)
  | S3Phase.afterFillOne =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit n) _ =>
      if u64Eq n 16 then
        GpuAction.rpc GpuCap.root
          (GpuCap.dispatchReq h.progMont 4 h.bufL2 h.bufScale h.bufRoot 0 4 0)
          (Stage3State.s3 S3Phase.afterDispFromMont h)
      else
        failStage3 71 n
    | _ => failStage3 72 (respErrCode ev)
  | S3Phase.afterDispFromMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okHandle fid) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.waitFenceReq fid)
        (Stage3State.s3 S3Phase.afterFenceFromMont h)
    | _ => failStage3 73 (respErrCode ev)
  | S3Phase.afterFenceFromMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.readBufReq h.bufRoot 0 16)
        (Stage3State.s3 S3Phase.afterReadRoot h)
    | _ => failStage3 74 (respErrCode ev)
  | S3Phase.afterReadRoot =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okBytes bs) _ =>
      let rootWords := decodeU32LeList bs
      if u32ListEq rootWords expectMerkleRoot then
        GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufConst)
          (Stage3State.s3 S3Phase.afterFreeConst h)
      else
        failStage3 75 (sumU32List rootWords)
    | _ => failStage3 76 (respErrCode ev)
  | S3Phase.afterFreeConst =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufL0Plain)
        (Stage3State.s3 S3Phase.afterFreeL0Plain { h with bufConst := 0 })
    | _ => failStage3 77 (respErrCode ev)
  | S3Phase.afterFreeL0Plain =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufL0Mont)
        (Stage3State.s3 S3Phase.afterFreeL0Mont { h with bufL0Plain := 0 })
    | _ => failStage3 78 (respErrCode ev)
  | S3Phase.afterFreeL0Mont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufL1)
        (Stage3State.s3 S3Phase.afterFreeL1 { h with bufL0Mont := 0 })
    | _ => failStage3 79 (respErrCode ev)
  | S3Phase.afterFreeL1 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufL2)
        (Stage3State.s3 S3Phase.afterFreeL2 { h with bufL1 := 0 })
    | _ => failStage3 80 (respErrCode ev)
  | S3Phase.afterFreeL2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufScale)
        (Stage3State.s3 S3Phase.afterFreeScale { h with bufL2 := 0 })
    | _ => failStage3 81 (respErrCode ev)
  | S3Phase.afterFreeScale =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.freeBufReq h.bufRoot)
        (Stage3State.s3 S3Phase.afterFreeRoot { h with bufScale := 0 })
    | _ => failStage3 82 (respErrCode ev)
  | S3Phase.afterFreeRoot =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq h.progMont)
        (Stage3State.s3 S3Phase.afterDestroyMont { h with bufRoot := 0 })
    | _ => failStage3 83 (respErrCode ev)
  | S3Phase.afterDestroyMont =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.destroyProgramReq h.progP2)
        (Stage3State.s3 S3Phase.afterDestroyP2 { h with progMont := 0 })
    | _ => failStage3 84 (respErrCode ev)
  | S3Phase.afterDestroyP2 =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.rpc GpuCap.root (GpuCap.quitReq 0)
        (Stage3State.s3 S3Phase.afterQuit { h with progP2 := 0 })
    | _ => failStage3 85 (respErrCode ev)
  | S3Phase.afterQuit =>
    match ev with
    | GpuClientEvent.reply (GpuResp.okUnit _) _ =>
      GpuAction.log 852 1512556351 303208027
        (Stage3State.s3 S3Phase.logDone h)
    | _ => failStage3 86 (respErrCode ev)
  | S3Phase.logDone =>
    GpuAction.log 853 1 0 (Stage3State.s3 S3Phase.doneOk h)
  | S3Phase.doneOk =>
    GpuAction.exit 0

/-! ### Top-Level Dispatcher & Exported `:actor` Entrypoint -/

private def stage3Handler (st : Stage3State) (ev : GpuClientEvent) : GpuAction Stage3State :=
  match st with
  | Stage3State.s1 p bufIn bufPart progRed =>
    handleS1 p bufIn bufPart progRed ev
  | Stage3State.s2 p bufA bufB bufC progMat =>
    handleS2 p bufA bufB bufC progMat ev
  | Stage3State.s3 p h =>
    handleS3 p h ev
  | Stage3State.doneFail =>
    GpuAction.exit 1

/-- 100% pure-Ix Stage 3 GPU 4-core parallel SIMT LDS tree reduction, 4×4 matrix multiply,
and live BabyBear Poseidon2 2-to-1 Merkle tree commitment `:actor` entrypoint. -/
def ixGpuStage3Step (st : GpuDriverState Stage3State) (ev : GpuActorEvent) :
    GpuActorStep (GpuDriverState Stage3State) :=
  runGpuActor initStage3State stage3Handler st ev

end IxGpuS3Mod
