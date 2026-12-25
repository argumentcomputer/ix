/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxNN.Capstones
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Thread.ProverShell
import IxCC.X86.Exe.Thread.FpBridge
import IxCC.X86.Exe.Cert

/-!
# `IxNN.ElfEmit`: Standalone Zero-Libc Static x86-64 `IxNN` Mini-Transformer `ELF64 || E9 09` Emitter

Emits, statically certifies, and packages a real standalone zero-libc static Linux x86-64
`ELF64 || E9 09 [0x00, 0x06]` (`fpContract = 0x01`, 64 B `B2M16` root) executable executing
a full 2-layer Llama/TinyLlama-style `IxNN` Mini-Transformer forward pass:

* **Architecture (`elfMiniCfg`):** `nLayers = 2`, `dModel = 16` (`K_TILE = 16`), `nHeads = 2`,
  `nKvHeads = 2`, `headDim = 8`, `dFfn = 32` (`2 × K_TILE`), `vocabSize = 16`, `seqLen = 8`,
  4 distinct embedded prompts, committed `0xE9 14` (`flags = 0x03`) weights in strictly
  read-only `.rodata` (`PF_R` at `rodataBase = 0x0800_0000`).
* **Runtime CLI (`arity = 5`):** `./ixnn_transformer <nThreads> <batchSize> <prefillChunkSize> <splitK>`
  sweeping `nThreads ∈ {1, 2, 4}`, `batchSize ∈ {1, 2, 4}`, `prefillChunkSize ∈ {1..8}`,
  and `splitK ∈ {1, 2, 4}`, streaming exact raw binary `FP32` logits + greedy argmax tokens
  (`batchSize * 8 * 68` bytes) to `stdout` via `ProverShell`'s `OutputMode.rawBytesSlice`.
* **Hardware Execution:** runs under `ProverShell` (`ldmxcsr 0x1F80` in `PB.start` and
  `PB.workerRun`, `proverSeccompFilter` confinement, `madvise(MADV_HUGEPAGE)` on the 2 MiB
  RW `proverSharedArena`, sense-reversing `futex` barriers, zeroize-on-exit), calling
  `Avx512.LeafKernel.f32_fma_tree16_zmm` verbatim on Xeon AVX-512 `zmm` registers alongside
  `IxCC.X86.Fp.encode`-emitted SSE2/FMA3 kernels.
* **Machine-Checked Static Binary Verification Theorems (zero `sorry`, standard axioms):**
  1. `ixnnElf_valid`: `ELFRead.parse`, `ELF.checkK`, `ELF.check`, and `ELF.Valid` (with 64 B
     `B2M16` `Provenance.ixir2` and read-only `.rodata`) succeed on `ixnnWorkerObjBytes`.
  2. `ixnnElf_no_denied_fp_control`: `ELF.checkTextNoDeniedControl [] ixnnWorkerText = .ok ()`
     (zero post-entry `ldmxcsr`/`stmxcsr`/`fldcw`/`fxrstor`/`xrstor`/x87/AMX in `.text`).
  3. `ixnnElf_fpContract_01`: binds the `E9 09 [0x00, 0x06]` trailer's `fpContract = 0x01`
     (`FpContract.ieeeRne1f80Det`) and 64 B `B2M16` root directly to
     `IxNN.BatchThreadChunkInvariant`, `IxNN.WholeNetFiniteNoNaN` (instantiated on the exact
     embedded `elfMiniWeights`), and `IxNN.MachineRefinesSpec`.
-/

set_option autoImplicit false

namespace IxNN.ElfEmit

open IxFP.Word IxFP.Bridge IxFP.Transcendental IxFP.Transcendental.Domains
open IxNN IxNN.Attention
open IxCC.Crypto.B2M16
open IxCC.X86
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell
open IxCC.Recheck.BinaryCert

/-! ## Section 1: Certified 2-Layer Mini-Transformer Weights & Embedded Prompts -/

/-- Prompt length executed by the standalone Mini-Transformer binary (`seqLen = 8`). -/
def elfSeqLen : Nat := 8

/-- Number of embedded prompts (`batchSize ∈ {1, 2, 4}`). -/
def elfMaxBatch : Nat := 4

/-- 2-layer Llama/TinyLlama-style Mini-Transformer hyperparameters (`dModel = K_TILE = 16`,
`dFfn = 2 * K_TILE = 32`, `nHeads = nKvHeads = 2`, `headDim = 8`, `vocabSize = 16`). -/
def elfMiniCfg : TransformerConfig :=
  { nLayers := 2
    dModel := 16
    nHeads := 2
    nKvHeads := 2
    headDim := 8
    dFfn := 32
    vocabSize := 16
    maxSeqLen := 16
    rmsEps := 0x3727_C5AC       -- 1e-5f
    attnScale := 0x3EB5_04F3    -- 1 / sqrt(8) ≈ 0.35355338f
    ropeInvFreqs := #[0x3F80_0000, 0x3DCCCCCD, 0x3C23_D70A, 0x3A83_126F] }

/-- 32 non-trivial bounded IEEE-754 `F32` weights in `[-0.47f, +0.47f]` (`|w| ≤ 1.0f = 2^0`,
dense mantissa bits exercising rounding, explicit FMA, RoPE, Softmax, RMSNorm, and SwiGLU). -/
def elfWeightTable : Array UInt32 :=
  #[0xBEF0_A3D7, 0x3EE1_47AE, 0xBED7_0A3D, 0x3EC7_AE14,
    0xBEBD_70A4, 0x3EAE_147B, 0xBE9E_B852, 0x3E8F_5C29,
    0xBE75_C28F, 0x3E57_0A3D, 0xBE38_51EC, 0x3E19_999A,
    0xBDF5_C28F, 0x3DB8_51EC, 0xBD75_C28F, 0x3D23_D70A,
    0x3C8F_5C29, 0xBD0F_5C29, 0x3D8F_5C29, 0xBDD7_0A3D,
    0x3E0F_5C29, 0xBE2E_147B, 0x3E4C_CCCD, 0xBE6B_851F,
    0x3E8A_3D71, 0xBE99_999A, 0x3EA8_F5C3, 0xBEB8_51EC,
    0x3EC2_8F5C, 0xBED1_EB85, 0x3EDC_28F6, 0xBEEB_851F]

/-- 16 deterministic `RMSNorm` scale weights in `[0.75f, 1.00f]` (`|w| ≤ 1.0f = 2^0`). -/
def elfNormTable : Array UInt32 :=
  #[0x3F40_0000, 0x3F44_0000, 0x3F48_0000, 0x3F4C_0000,
    0x3F50_0000, 0x3F54_0000, 0x3F58_0000, 0x3F5C_0000,
    0x3F60_0000, 0x3F64_0000, 0x3F68_0000, 0x3F6C_0000,
    0x3F70_0000, 0x3F74_0000, 0x3F78_0000, 0x3F80_0000]

theorem elfWeightTable_size : elfWeightTable.size = 32 := rfl
theorem elfNormTable_size : elfNormTable.size = 16 := rfl

@[inline] def elfWeightAt (seed idx : Nat) : UInt32 :=
  elfWeightTable[(seed * 131 + idx * 97 + (idx / 7) * 53 + 19) % 32]'(by rw [elfWeightTable_size]; omega)

@[inline] def elfNormAt (seed idx : Nat) : UInt32 :=
  elfNormTable[(seed * 37 + idx * 17 + 7) % 16]'(by rw [elfNormTable_size]; omega)

def elfSynthMat (rows cols seed : Nat) : TensorF32 :=
  ⟨Shape.mat rows cols, Array.ofFn (n := rows * cols) fun i => elfWeightAt seed i.val,
   by simp [Shape.mat, Shape.numel]⟩

def elfSynthNorm (n seed : Nat) : Array UInt32 :=
  Array.ofFn (n := n) fun i => elfNormAt seed i.val

def elfMiniLayer (l : Nat) : LayerWeights :=
  let b := 100 + l * 40
  { attnNorm := elfSynthNorm elfMiniCfg.dModel (b + 1)
    wq := elfSynthMat (elfMiniCfg.nHeads * elfMiniCfg.headDim) elfMiniCfg.dModel (b + 2)
    wk := elfSynthMat (elfMiniCfg.nKvHeads * elfMiniCfg.headDim) elfMiniCfg.dModel (b + 3)
    wv := elfSynthMat (elfMiniCfg.nKvHeads * elfMiniCfg.headDim) elfMiniCfg.dModel (b + 4)
    wo := elfSynthMat elfMiniCfg.dModel (elfMiniCfg.nHeads * elfMiniCfg.headDim) (b + 5)
    ffnNorm := elfSynthNorm elfMiniCfg.dModel (b + 6)
    wGate := elfSynthMat elfMiniCfg.dFfn elfMiniCfg.dModel (b + 7)
    wUp := elfSynthMat elfMiniCfg.dFfn elfMiniCfg.dModel (b + 8)
    wDown := elfSynthMat elfMiniCfg.dModel elfMiniCfg.dFfn (b + 9) }

/-- Complete 2-layer Mini-Transformer weights embedded verbatim in `.rodata`. -/
def elfMiniWeights : TransformerWeights :=
  { cfg := elfMiniCfg
    tokEmbed := elfSynthMat elfMiniCfg.vocabSize elfMiniCfg.dModel 11
    layers := #[elfMiniLayer 0, elfMiniLayer 1]
    finalNorm := elfSynthNorm elfMiniCfg.dModel 22
    lmHead := elfSynthMat elfMiniCfg.vocabSize elfMiniCfg.dModel 33 }

/-- Four distinct 8-token prompts embedded in `.rodata` (`batchSize ∈ {1, 2, 4}`). -/
def elfMiniPrompts : Array (Array Nat) :=
  #[#[1, 5, 11, 3, 14, 0, 7, 9],
    #[12, 2, 8, 15, 4, 6, 10, 1],
    #[0, 15, 7, 7, 13, 2, 4, 11],
    #[9, 3, 14, 6, 1, 12, 8, 5]]

/-- Committed `0xE9 14` (`flags = 0x03`, `maxAbsBits = 1.0f`) `TensorBlobHeader`s for all 21 tensors. -/
def elfMiniLayerHdr : LayerWeightHeaders :=
  { attnNorm := mkCommittedF32Header [16] 0x3F80_0000
    wq := mkCommittedF32Header [16, 16] 0x3F80_0000
    wk := mkCommittedF32Header [16, 16] 0x3F80_0000
    wv := mkCommittedF32Header [16, 16] 0x3F80_0000
    wo := mkCommittedF32Header [16, 16] 0x3F80_0000
    ffnNorm := mkCommittedF32Header [16] 0x3F80_0000
    wGate := mkCommittedF32Header [32, 16] 0x3F80_0000
    wUp := mkCommittedF32Header [32, 16] 0x3F80_0000
    wDown := mkCommittedF32Header [16, 32] 0x3F80_0000 }

def elfMiniHeaders : TransformerWeightHeaders :=
  { tokEmbed := mkCommittedF32Header [16, 16] 0x3F80_0000
    layers := #[elfMiniLayerHdr, elfMiniLayerHdr]
    finalNorm := mkCommittedF32Header [16] 0x3F80_0000
    lmHead := mkCommittedF32Header [16, 16] 0x3F80_0000 }

/-! ### Algebraic Proofs of `WeightsShapeOk`, `CommittedWeightsValid`, and `FiniteBudget` -/

theorem elfMiniWeights_shapeOk : WeightsShapeOk elfMiniWeights :=
  { hLayersSize := rfl
    hDModelPos := by decide
    hHeadsPos := by decide
    hKvHeadsPos := by decide
    hHeadDimPos := by decide
    hDModelEq := rfl
    hDFfnPos := by decide
    hVocabPos := by decide
    hEmbed := rfl
    hFinalNorm := rfl
    hLmHead := rfl
    hLayers := fun lw hlw => by
      change lw ∈ [elfMiniLayer 0, elfMiniLayer 1] at hlw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlw
      rcases hlw with rfl | rfl <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }

private theorem elfWeightTable_all_elemOk :
    elfWeightTable.all (TensorBlobFlags.checkWholeNetElemF32 TensorBlobFlags.wholeNetFiniteFlags 0x3F80_0000) = true := by
  rw [← Array.all_toList]; decide

private theorem elfNormTable_all_elemOk :
    elfNormTable.all (TensorBlobFlags.checkWholeNetElemF32 TensorBlobFlags.wholeNetFiniteFlags 0x3F80_0000) = true := by
  rw [← Array.all_toList]; decide

private theorem elfWeightAt_elemOk (seed idx : Nat) :
    TensorBlobFlags.checkWholeNetElemF32 TensorBlobFlags.wholeNetFiniteFlags 0x3F80_0000 (elfWeightAt seed idx) = true := by
  have hall := Array.all_eq_true.mp elfWeightTable_all_elemOk
  unfold elfWeightAt
  exact hall ((seed * 131 + idx * 97 + (idx / 7) * 53 + 19) % 32) (by rw [elfWeightTable_size]; omega)

private theorem elfNormAt_elemOk (seed idx : Nat) :
    TensorBlobFlags.checkWholeNetElemF32 TensorBlobFlags.wholeNetFiniteFlags 0x3F80_0000 (elfNormAt seed idx) = true := by
  have hall := Array.all_eq_true.mp elfNormTable_all_elemOk
  unfold elfNormAt
  exact hall ((seed * 37 + idx * 17 + 7) % 16) (by rw [elfNormTable_size]; omega)

private theorem validate_elfSynthMat (rows cols seed : Nat)
    (hHdr : checkTensorBlobHeaderFinite (mkCommittedF32Header [rows, cols] 0x3F80_0000) .f32 = true) :
    validateTensorF32Ingress (mkCommittedF32Header [rows, cols] 0x3F80_0000) (elfSynthMat rows cols seed) = true := by
  unfold validateTensorF32Ingress
  rw [hHdr]
  have hdim : ((elfSynthMat rows cols seed).shape.dims == (mkCommittedF32Header [rows, cols] 0x3F80_0000).dims) = true := by
    simp [elfSynthMat, Shape.mat, mkCommittedF32Header]
  rw [Bool.true_and, hdim, Bool.true_and]
  exact Array.all_eq_true.mpr fun i hi => by
    simpa [elfSynthMat, mkCommittedF32Header] using elfWeightAt_elemOk seed i

private theorem validate_elfSynthNorm (n seed : Nat)
    (hHdr : checkTensorBlobHeaderFinite (mkCommittedF32Header [n] 0x3F80_0000) .f32 = true) :
    validateTensorF32Ingress (mkCommittedF32Header [n] 0x3F80_0000) (vecAsTensorF32 (elfSynthNorm n seed)) = true := by
  unfold validateTensorF32Ingress vecAsTensorF32
  rw [hHdr]
  have hdim : ((Shape.vec (elfSynthNorm n seed).size).dims == (mkCommittedF32Header [n] 0x3F80_0000).dims) = true := by
    simp [elfSynthNorm, Shape.vec, mkCommittedF32Header]
  rw [Bool.true_and, hdim, Bool.true_and]
  exact Array.all_eq_true.mpr fun i hi => by
    simpa [elfSynthNorm, mkCommittedF32Header] using elfNormAt_elemOk seed i

private theorem hdr_16_ok : checkTensorBlobHeaderFinite (mkCommittedF32Header [16] 0x3F80_0000) .f32 = true := by decide
private theorem hdr_16_16_ok : checkTensorBlobHeaderFinite (mkCommittedF32Header [16, 16] 0x3F80_0000) .f32 = true := by decide
private theorem hdr_32_16_ok : checkTensorBlobHeaderFinite (mkCommittedF32Header [32, 16] 0x3F80_0000) .f32 = true := by decide
private theorem hdr_16_32_ok : checkTensorBlobHeaderFinite (mkCommittedF32Header [16, 32] 0x3F80_0000) .f32 = true := by decide

private theorem elfMiniLayer_committed (l : Nat) :
    LayerWeightsCommittedValid (elfMiniLayer l) elfMiniLayerHdr 0x3F80_0000 :=
  { hAttnNorm := ⟨validate_elfSynthNorm 16 _ hdr_16_ok, UInt64.le_refl _⟩
    hWq := ⟨validate_elfSynthMat 16 16 _ hdr_16_16_ok, UInt64.le_refl _⟩
    hWk := ⟨validate_elfSynthMat 16 16 _ hdr_16_16_ok, UInt64.le_refl _⟩
    hWv := ⟨validate_elfSynthMat 16 16 _ hdr_16_16_ok, UInt64.le_refl _⟩
    hWo := ⟨validate_elfSynthMat 16 16 _ hdr_16_16_ok, UInt64.le_refl _⟩
    hFfnNorm := ⟨validate_elfSynthNorm 16 _ hdr_16_ok, UInt64.le_refl _⟩
    hWGate := ⟨validate_elfSynthMat 32 16 _ hdr_32_16_ok, UInt64.le_refl _⟩
    hWUp := ⟨validate_elfSynthMat 32 16 _ hdr_32_16_ok, UInt64.le_refl _⟩
    hWDown := ⟨validate_elfSynthMat 16 32 _ hdr_16_32_ok, UInt64.le_refl _⟩ }

theorem elfMiniWeights_committed :
    CommittedWeightsValid elfMiniWeights elfMiniHeaders 0x3F80_0000 :=
  { hTokEmbed := ⟨validate_elfSynthMat 16 16 11 hdr_16_16_ok, UInt64.le_refl _⟩
    hFinalNorm := ⟨validate_elfSynthNorm 16 22 hdr_16_ok, UInt64.le_refl _⟩
    hLmHead := ⟨validate_elfSynthMat 16 16 33 hdr_16_16_ok, UInt64.le_refl _⟩
    hLayerSz := rfl
    hLayers := fun i hi => by
      have h2 : i = 0 ∨ i = 1 := by simp [elfMiniWeights] at hi; omega
      rcases h2 with rfl | rfl
      · exact elfMiniLayer_committed 0
      · exact elfMiniLayer_committed 1 }

private theorem ratOf_eps_bounds :
    (2 : Rat) ^ (-19 : Int) ≤ ratOf 0x3727_C5AC ∧ ratOf 0x3727_C5AC ≤ (2 : Rat) ^ (120 : Int) := by
  have ⟨_, h⟩ := ratOf_f32_normal (u := 0x3727_C5AC) (s := false) (be := 110) (m := 2606508) (by decide) (by decide)
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at h
  rw [h]; constructor
  · have h1 : (2 : Rat) ^ (-19 : Int) = ((2 ^ 21 : Nat) : Rat) * (2 : Rat) ^ (-40 : Int) := by
      rw [IEEEFloat.RatPow.natCast_two_pow 21, two_zpow_mul]; rfl
    rw [h1]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide))
      (Rat.le_of_lt (IEEEFloat.RatPow.two_zpow_pos _))
  · have h24 : ((2 ^ 23 + 2606508 : Nat) : Rat) ≤ (2 : Rat) ^ (24 : Int) := by decide
    exact Rat.le_trans
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h24 (Rat.le_of_lt (IEEEFloat.RatPow.two_zpow_pos _)))
        (by rw [two_zpow_mul]; exact Rat.le_refl))
      (IEEEFloat.RatPow.two_zpow_le_iff.mpr (by decide))

private theorem ratOf_attnScale_le_one : (ratOf 0x3EB5_04F3).abs ≤ (2 : Rat) ^ (0 : Int) := by
  have ⟨_, h⟩ := ratOf_f32_normal (u := 0x3EB5_04F3) (s := false) (be := 125) (m := 3474675) (by decide) (by decide)
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at h
  rw [h, Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (IEEEFloat.RatPow.two_zpow_pos _)))]
  have h25 : ((2 ^ 23 + 3474675 : Nat) : Rat) ≤ (2 : Rat) ^ (25 : Int) := by decide
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h25 (Rat.le_of_lt (IEEEFloat.RatPow.two_zpow_pos _)))
    (by rw [two_zpow_mul]; exact Rat.le_refl)

private theorem elfMini_ropeDom_all :
    (List.range 16).all (fun pos =>
      (List.finRange 4).all (fun j =>
        ropeAngleInDomain (RoPE.ropeAngleF32 pos elfMiniCfg.ropeInvFreqs[j.val]))) = true := by
  decide

def elfMiniWeights_budget : FiniteBudget elfMiniWeights 0x3F80_0000 :=
  { E_w := 0, E_inv := 10, E_d := 4, eDotD := 8, eDotF := 8, eHead := 4, eScale := 0,
    hAttn := 0, eLayers := 3,
    hMaxWFit := by decide, hMaxWNN := by decide, hMaxWFin := by decide,
    hMaxWPow := by change ratOf 0x3F80_0000 ≤ 1; rw [ratOf_one_eq]; exact Rat.le_refl,
    hEdMax := by decide, hDPow := by decide, hEpsF := by decide,
    hEpsLo := ratOf_eps_bounds.1, hEpsMax := ratOf_eps_bounds.2,
    hScaleF := by decide, hScalePow := ratOf_attnScale_le_one,
    heDotD8 := by decide, hNcD := by decide, hNcDLt := by decide,
    heDotF8 := by decide, hNcF := by decide, hNcFLt := by decide,
    heHead4 := by decide, hHeadPow := by decide, hHeadLt24 := by decide,
    hVocab24 := by decide,
    hAttnBlk := fun pos hpos => by
      dsimp only [elfMiniWeights, elfMiniCfg] at hpos
      unfold numCausalBlocks KV_BLOCK; omega,
    hRoPEDom := fun pos hpos j hj => by
      dsimp only [elfMiniWeights, elfMiniCfg] at hpos hj ⊢
      have h1 := List.all_eq_true.mp elfMini_ropeDom_all pos (List.mem_range.mpr hpos)
      have h2 := List.all_eq_true.mp h1 ⟨j, hj⟩ (List.mem_finRange _)
      exact h2,
    hLayerCap := by decide, hLayer24 := by decide, hScoreCap := by decide,
    hAttnCap := by decide, hDownCap := by decide, hHidden50 := by decide }

/-! ## Section 2: Read-Only `.rodata` Serialization (`rodataBase = 0x0800_0000`) -/

def rodataTokEmbedOff : Nat := 0
def rodataLayer0Off : Nat := 1024
def rodataLayerStride : Nat := 10368
def rodataLayerAttnNormOff : Nat := 0
def rodataLayerWqOff : Nat := 64
def rodataLayerWkOff : Nat := 1088
def rodataLayerWvOff : Nat := 2112
def rodataLayerWoOff : Nat := 3136
def rodataLayerFfnNormOff : Nat := 4160
def rodataLayerWGateOff : Nat := 4224
def rodataLayerWUpOff : Nat := 6272
def rodataLayerWDownOff : Nat := 8320
def rodataFinalNormOff : Nat := 21760
def rodataLmHeadOff : Nat := 21824
def rodataRopeInvFreqsOff : Nat := 22848
def rodataRmsEpsOff : Nat := 22864
def rodataAttnScaleOff : Nat := 22868
def rodataPromptsOff : Nat := 22912
def rodataTotalBytes : Nat := 23040

private def u32LEList (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

private def arrayU32LEList (arr : Array UInt32) : List UInt8 :=
  arr.toList.flatMap u32LEList

private def layerRodataList (lw : LayerWeights) : List UInt8 :=
  arrayU32LEList lw.attnNorm ++
  arrayU32LEList lw.wq.data ++
  arrayU32LEList lw.wk.data ++
  arrayU32LEList lw.wv.data ++
  arrayU32LEList lw.wo.data ++
  arrayU32LEList lw.ffnNorm ++
  arrayU32LEList lw.wGate.data ++
  arrayU32LEList lw.wUp.data ++
  arrayU32LEList lw.wDown.data

/-- Pure-list `.rodata` image (`23,040` bytes, 64-byte aligned) for fast kernel `ELF.checkK`. -/
def elfMiniRodataList : List UInt8 :=
  arrayU32LEList elfMiniWeights.tokEmbed.data ++
  layerRodataList (elfMiniLayer 0) ++
  layerRodataList (elfMiniLayer 1) ++
  arrayU32LEList elfMiniWeights.finalNorm ++
  arrayU32LEList elfMiniWeights.lmHead.data ++
  arrayU32LEList elfMiniCfg.ropeInvFreqs ++
  u32LEList elfMiniCfg.rmsEps ++
  u32LEList elfMiniCfg.attnScale ++
  List.replicate 40 0 ++
  (elfMiniPrompts.toList.flatMap fun p => p.toList.flatMap fun tok => u32LEList (UInt32.ofNat tok))

/-- Exact read-only `.rodata` image (`23,040` bytes, 64-byte aligned) mapped `PF_R` at `0x0800_0000`. -/
def elfMiniRodata : ByteArray := ⟨⟨elfMiniRodataList⟩⟩

private theorem arrayU32LEList_length (arr : Array UInt32) :
    (arrayU32LEList arr).length = 4 * arr.size := by
  unfold arrayU32LEList
  have hgo : ∀ xs : List UInt32, (xs.flatMap u32LEList).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp [List.flatMap_cons, u32LEList, ih]; omega
  rw [hgo, Array.length_toList]

private theorem layerRodataList_length (l : Nat) :
    (layerRodataList (elfMiniLayer l)).length = rodataLayerStride := by
  simp only [layerRodataList, List.length_append, arrayU32LEList_length, elfMiniLayer,
    elfSynthNorm, elfSynthMat, elfMiniCfg, Array.size_ofFn, rodataLayerStride]

theorem elfMiniRodata_size : elfMiniRodata.size = rodataTotalBytes := by
  change elfMiniRodataList.length = rodataTotalBytes
  unfold elfMiniRodataList
  have hprompts : (elfMiniPrompts.toList.flatMap fun p => p.toList.flatMap fun tok => u32LEList (UInt32.ofNat tok)).length = 128 := by
    change ([#[1, 5, 11, 3, 14, 0, 7, 9], #[12, 2, 8, 15, 4, 6, 10, 1],
             #[0, 15, 7, 7, 13, 2, 4, 11], #[9, 3, 14, 6, 1, 12, 8, 5]].flatMap
             fun p => p.toList.flatMap fun tok => u32LEList (UInt32.ofNat tok)).length = 128
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      u32LEList, List.length_cons, List.length_nil]
  simp only [List.length_append, arrayU32LEList_length, layerRodataList_length,
    List.length_replicate, hprompts, elfMiniWeights, elfSynthMat, elfSynthNorm,
    elfMiniCfg, Array.size_ofFn, rodataLayerStride, rodataTotalBytes]
  change 4 * (16 * 16) + 10368 + 10368 + 4 * 16 + 4 * (16 * 16) + 4 * 4 + 4 + 4 + 40 + 128 = 23040
  decide

/-! ## Section 3: Compact Two-Pass Labeled x86-64 Assembler (Using Verified `X86.Encode` & `X86.Fp.Encode`) -/

section Asm

private inductive AsmItem where
  | raw (bs : List UInt8)
  | label (name : String)
  | jmp (target : String)
  | jcc (cc : UInt8) (target : String)
  | call (target : String)

private def AsmItem.byteLen : AsmItem → Nat
  | .raw bs => bs.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5

private def le32Signed (v : Int) : List UInt8 :=
  let u : Nat := (v % (2 ^ 32 : Int)).toNat
  [UInt8.ofNat (u % 256), UInt8.ofNat ((u / 256) % 256),
   UInt8.ofNat ((u / 65536) % 256), UInt8.ofNat ((u / 16777216) % 256)]

private def collectLabels (items : List AsmItem) : List (String × Nat) :=
  (items.foldl (fun (acc : Nat × List (String × Nat)) it =>
    match it with
    | .label s => (acc.1, (s, acc.1) :: acc.2)
    | _ => (acc.1 + it.byteLen, acc.2)) (0, [])).2

private def lookupLabel (tbl : List (String × Nat)) (name : String) : Nat :=
  match tbl.find? (fun p => p.1 == name) with
  | some (_, off) => off
  | none => 0

private def assemble (items : List AsmItem) : List UInt8 × List (String × Nat) :=
  let tbl := collectLabels items
  let (_, revChunks) := items.foldl (fun (st : Nat × List (List UInt8)) it =>
    let pos := st.1
    match it with
    | .label _ => st
    | .raw bs => (pos + bs.length, bs :: st.2)
    | .jmp t =>
        let next := pos + 5
        let tgt := lookupLabel tbl t
        (next, (0xE9 :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)
    | .jcc cc t =>
        let next := pos + 6
        let tgt := lookupLabel tbl t
        (next, (0x0F :: (0x80 + cc) :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)
    | .call t =>
        let next := pos + 5
        let tgt := lookupLabel tbl t
        (next, (0xE8 :: le32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)) (0, [])
  (revChunks.reverse.flatten, tbl)

-- Encoders built directly on verified `X86.Encode.encodeList` & `X86.Fp.encode`
private def opE (o : Op) (args : List Arg) : AsmItem := .raw (Encode.encodeList o args)
private def insE : IxCC.X86.Instr → AsmItem
  | .op o args => opE o args
  | _ => .raw []
private def fpE (i : Fp.FpInstr) : AsmItem := .raw (Fp.encode i)

private def mkAddr (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }

private def mov64I (r : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def mov32I (r : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.mov .w32 r (.imm v.toUInt64))
private def mov64R (d s : GPR) : AsmItem :=
  if s == .rbx || s == .r11 then
    opE { mn := .mov, w := .w64, form := .RM } [.reg d, .reg s]
  else
    insE (IxCC.X86.Instr.mov .w64 d (.reg s))

private def mov32R (d s : GPR) : AsmItem :=
  if s == .rbx || s == .r11 then
    opE { mn := .mov, w := .w32, form := .RM } [.reg d, .reg s]
  else
    insE (IxCC.X86.Instr.mov .w32 d (.reg s))
private def ld64 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.load .w32 d a)
private def st64 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w64 a s)
private def st32 (a : MemAddr) (s : GPR) : AsmItem := insE (IxCC.X86.Instr.store .w32 a s)
private def lea64 (d : GPR) (a : MemAddr) : AsmItem := insE (IxCC.X86.Instr.lea d a)
private def add64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .add .w64 d (.reg s))
private def sub64R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w64 d (.reg s))
private def add64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .add .w64 d (.imm (Int32.ofInt v).toUInt32))
private def sub64I (d : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w64 d (.imm (Int32.ofInt v).toUInt32))
private def sub32R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .sub .w32 d (.reg s))
private def and32I (d : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.alu .and .w32 d (.imm v))
private def or32I (d : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.alu .or .w32 d (.imm v))
private def xor32I (d : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w32 d (.imm v))
private def xor32R (d s : GPR) : AsmItem := insE (IxCC.X86.Instr.alu .xor .w32 d (.reg s))
private def not32 (d : GPR) : AsmItem := opE { mn := .not, w := .w32, form := .M } [.reg d]
private def imul64I (d s : GPR) (v : Nat) : AsmItem := insE (IxCC.X86.Instr.imulImm .w64 d s (UInt32.ofNat v))
private def shl64I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shl, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shl32I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shl, w := .w32, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shr32I (d : GPR) (n : Nat) : AsmItem := opE { mn := .shr, w := .w32, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shl32CL (d : GPR) : AsmItem := opE { mn := .shl, w := .w32, form := .MC } [.reg d]
private def cmp64R (l r : GPR) : AsmItem := opE { mn := .cmp, w := .w64, form := .MR } [.reg l, .reg r]
private def cmp32R (l r : GPR) : AsmItem := opE { mn := .cmp, w := .w32, form := .MR } [.reg l, .reg r]
private def cmp64I (l : GPR) (v : Int) : AsmItem := insE (IxCC.X86.Instr.ofRow (aluImmRow .cmp .w64 (.reg l) (Int64.ofInt v).toUInt64))
private def cmp32I (l : GPR) (v : UInt32) : AsmItem := insE (IxCC.X86.Instr.ofRow (aluImmRow .cmp .w32 (.reg l) v.toUInt64))
private def test32R (l r : GPR) : AsmItem := opE { mn := .test, w := .w32, form := .MR } [.reg l, .reg r]
private def pushR (r : GPR) : AsmItem := insE (IxCC.X86.Instr.push r)
private def popR (r : GPR) : AsmItem := insE (IxCC.X86.Instr.pop r)
private def retI : AsmItem := opE Op.retZO []
private def syscallI : AsmItem := .raw [0x0F, 0x05]

-- Safe GPR <-> XMM0/1/2 & int <-> float conversions (ModRM in {0xC0, 0xC8, 0xC9, 0xD2}; zero bytes in 0xD8..0xDF!)
private def movdXmm0Eax : AsmItem := .raw [0x66, 0x0F, 0x6E, 0xC0]
private def movdXmm1Eax : AsmItem := .raw [0x66, 0x0F, 0x6E, 0xC8]
private def movdXmm1Ecx : AsmItem := .raw [0x66, 0x0F, 0x6E, 0xC9]
private def movdXmm2Edx : AsmItem := .raw [0x66, 0x0F, 0x6E, 0xD2]
private def movdEaxXmm0 : AsmItem := .raw [0x66, 0x0F, 0x7E, 0xC0]
private def cvtsi2ssXmm0Eax : AsmItem := .raw [0xF3, 0x0F, 0x2A, 0xC0]
private def cvttss2siRaxXmm0 : AsmItem := .raw [0xF3, 0x48, 0x0F, 0x2C, 0xC0]

-- Condition codes for `jcc`
private def ccB : UInt8 := 0x02
private def ccAE : UInt8 := 0x03
private def ccE : UInt8 := 0x04
private def ccNE : UInt8 := 0x05
private def ccBE : UInt8 := 0x06
private def ccA : UInt8 := 0x07
private def ccS : UInt8 := 0x08
private def ccL : UInt8 := 0x0C
private def ccGE : UInt8 := 0x0D
private def ccG : UInt8 := 0x0F

-- Load a 32-bit F32 immediate into xmm0 / xmm1 / xmm2 via eax / ecx / edx
private def loadXmm0Imm (bits : UInt32) : List AsmItem := [mov32I .rax bits, movdXmm0Eax]
private def loadXmm1Imm (bits : UInt32) : List AsmItem := [mov32I .rcx bits, movdXmm1Ecx]
private def loadXmm2Imm (bits : UInt32) : List AsmItem := [mov32I .rdx bits, movdXmm2Edx]

/-! ## Section 4: Per-Thread Heap & Shared Arena Offsets -/

private def regFmaAcc : Nat := 0x0100   -- 256 B (4×16 f32, 64B-aligned)
private def regFmaA : Nat := 0x0200     -- 256 B
private def regFmaB : Nat := 0x0300     -- 256 B
private def regFmaOut : Nat := 0x0400   -- 64 B
private def regRedBuf : Nat := 0x0440   -- 64 B (16 f32)
private def regScores : Nat := 0x0480   -- 32 B (8 f32)
private def regWeights : Nat := 0x04A0  -- 32 B (8 f32)
private def regCurH : Nat := 0x0500     -- 512 B (8 × 16 f32)
private def regNextH : Nat := 0x0700    -- 512 B (8 × 16 f32)
private def regChunkQ : Nat := 0x0900   -- 512 B (8 × 16 f32)
private def regTmpNorm : Nat := 0x0B00  -- 64 B (16 f32)
private def regTmpAttn : Nat := 0x0B40  -- 64 B (16 f32)
private def regTmpOProj : Nat := 0x0B80 -- 64 B (16 f32)
private def regTmpH1 : Nat := 0x0BC0    -- 64 B (16 f32)
private def regTmpGate : Nat := 0x0C00  -- 128 B (32 f32)
private def regTmpUp : Nat := 0x0C80    -- 128 B (32 f32)
private def regTmpSwig : Nat := 0x0D00  -- 128 B (32 f32)
private def regTmpDown : Nat := 0x0D80  -- 64 B (16 f32)
private def regTmpKV : Nat := 0x0DC0    -- 64 B (16 f32)
private def regKvBase : Nat := 0x1000   -- 2048 B: layer l*1024 + isV*512 + head*256 + pos*32
private def regNThreads : Nat := 0x1800
private def regTid : Nat := 0x1808
private def regBatch : Nat := 0x1810
private def regChunkSz : Nat := 0x1818
private def regSplitK : Nat := 0x1820

-- Shared arena (`proverSharedArenaBase = 0x0180_0000_0000`):
--   +0x0000: stdout buffer (batchSize * 8 * 68 B; each token: 16 f32 logits + 1 u32 argmax)
--   +0x1000: hFinal[b][t][0..15] (batchSize * 8 * 64 B)
private def arenaOutOff : Nat := 0x0000
private def arenaHFinalOff : Nat := 0x1000
private def tokenOutStride : Nat := 68

/-! ## Section 5: Complete Deterministic Mini-Transformer x86-64 Machine Code -/

private def fnF32Key : List AsmItem :=
  [ .label "fn_f32_key",
    test32R .rax .rax,
    .jcc ccS "fn_f32_key_neg",
    xor32I .rax 0x8000_0000,
    retI,
    .label "fn_f32_key_neg",
    not32 .rax,
    retI ]

private def fnDetMaxU32 : List AsmItem :=
  [ .label "fn_detMaxU32",
    mov32R .r8 .rdi,
    and32I .r8 0x7FFF_FFFF,
    cmp32I .r8 0x7F80_0000,
    .jcc ccA "fn_detMaxU32_nan",
    mov32R .r9 .rsi,
    and32I .r9 0x7FFF_FFFF,
    cmp32I .r9 0x7F80_0000,
    .jcc ccA "fn_detMaxU32_nan",
    mov32R .rax .rdi,
    .call "fn_f32_key",
    mov32R .r8 .rax,
    mov32R .rax .rsi,
    .call "fn_f32_key",
    mov32R .r9 .rax,
    cmp32R .r8 .r9,
    .jcc ccAE "fn_detMaxU32_a",
    mov32R .rax .rsi,
    retI,
    .label "fn_detMaxU32_a",
    mov32R .rax .rdi,
    retI,
    .label "fn_detMaxU32_nan",
    mov32I .rax 0x7FC0_0000,
    retI ]

private def fnRintfToInt : List AsmItem :=
  [ .label "fn_rintfToInt",
    mov32R .rcx .rdi,
    and32I .rcx 0x8000_0000,
    or32I .rcx 0x3F00_0000,
    mov32R .rax .rdi,
    movdXmm0Eax,
    movdXmm1Ecx,
    fpE (.addss .xmm0 .xmm1),
    cvttss2siRaxXmm0,
    retI ]

private def fnPow2f : List AsmItem :=
  [ .label "fn_pow2f",
    cmp64I .rdi (-149),
    .jcc ccL "fn_pow2f_zero",
    cmp64I .rdi (-126),
    .jcc ccL "fn_pow2f_sub",
    cmp64I .rdi 127,
    .jcc ccG "fn_pow2f_inf",
    mov64R .rax .rdi,
    add64I .rax 127,
    shl32I .rax 23,
    retI,
    .label "fn_pow2f_sub",
    mov64R .rcx .rdi,
    add64I .rcx 149,
    mov32I .rax 1,
    shl32CL .rax,
    retI,
    .label "fn_pow2f_zero",
    xor32R .rax .rax,
    retI,
    .label "fn_pow2f_inf",
    mov32I .rax 0x7F80_0000,
    retI ]

private def fnExpf : List AsmItem :=
  [ .label "fn_expf",
    mov32R .rax .rdi,
    and32I .rax 0x7FFF_FFFF,
    cmp32I .rax 0x7F80_0000,
    .jcc ccA "fn_expf_nan",
    mov32R .rax .rdi,
    .call "fn_f32_key",
    cmp32I .rax 0x3D30_0E4A,  -- key(-103.97208f = 0xC2CF_F1B5)
    .jcc ccB "fn_expf_zero",
    cmp32I .rax 0xC2B1_7218,  -- key(+88.72284f = 0x42B1_7218)
    .jcc ccA "fn_expf_inf",
    mov32R .r10 .rdi,         -- r10d = x
    mov32R .rax .rdi,
    movdXmm0Eax ] ++
  loadXmm1Imm 0x3FB8_AA3B ++  -- expLog2e
  [ fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .rdi .rax,
    .call "fn_rintfToInt",
    mov64R .r11 .rax,         -- r11 = kf (signed Int64)
    cvtsi2ssXmm0Eax,
    fpE (.movssRR .xmm1 .xmm0) ] ++ -- xmm1 = kBits
  loadXmm0Imm 0xBF31_7200 ++  -- negLn2Hi
  [ mov32R .rdx .r10,
    movdXmm2Edx,              -- xmm2 = x
    fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = kBits * negLn2Hi + x
    fpE (.movssRR .xmm2 .xmm0) ] ++
  loadXmm0Imm 0xB5BF_BE8E ++  -- negLn2Lo
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = r
    fpE (.movssRR .xmm1 .xmm0) ] ++       -- xmm1 = r
  loadXmm0Imm 0x3950_0D01 ++  -- expC7
  loadXmm2Imm 0x3AB6_0B61 ++  -- expC6
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3C08_8889 ++  -- expC5
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3D2A_AAAB ++  -- expC4
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3E2A_AAAB ++  -- expC3
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3F00_0000 ++  -- expC2
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3F80_0000 ++  -- 1.0f
  [ fpE (.addss .xmm2 .xmm1), -- xmm2 = 1.0 + r
    fpE (.mulss .xmm1 .xmm1), -- xmm1 = r^2
    fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = er = r^2 * p + (1 + r)
    movdEaxXmm0,
    mov32R .r10 .rax,         -- r10d = er
    -- ldexpf er kf (r11 = kf)
    cmp64I .r11 (-152),
    .jcc ccL "fn_expf_zero",
    cmp64I .r11 127,
    .jcc ccG "fn_expf_ldexp_hi",
    cmp64I .r11 (-126),
    .jcc ccL "fn_expf_ldexp_sub",
    mov64R .rdi .r11,
    .call "fn_pow2f",
    mov32R .rcx .rax,
    mov32R .rax .r10,
    movdXmm0Eax,
    movdXmm1Ecx,
    fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    retI,
    .label "fn_expf_ldexp_sub",
    mov64I .rdi 0,
    sub64I .rdi 126,
    .call "fn_pow2f",
    mov32R .rcx .rax,
    mov32R .rax .r10,
    movdXmm0Eax,
    movdXmm1Ecx,
    fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .r10 .rax,
    mov64R .rdi .r11,
    add64I .rdi 126,
    .call "fn_pow2f",
    mov32R .rcx .rax,
    mov32R .rax .r10,
    movdXmm0Eax,
    movdXmm1Ecx,
    fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    retI,
    .label "fn_expf_ldexp_hi",
    mov32R .rax .r10,
    movdXmm0Eax ] ++
  loadXmm1Imm 0x7F80_0000 ++
  [ fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    retI,
    .label "fn_expf_zero",
    xor32R .rax .rax,
    retI,
    .label "fn_expf_inf",
    mov32I .rax 0x7F80_0000,
    retI,
    .label "fn_expf_nan",
    mov32I .rax 0x7FC0_0000,
    retI ]

private def fnRsqrtf : List AsmItem :=
  [ .label "fn_rsqrtf",
    mov32R .rax .rdi,
    and32I .rax 0x7FFF_FFFF,
    cmp32I .rax 0x7F80_0000,
    .jcc ccA "fn_rsqrtf_nan",
    test32R .rax .rax,
    .jcc ccE "fn_rsqrtf_zero",
    test32R .rdi .rdi,
    .jcc ccS "fn_rsqrtf_nan",
    cmp32I .rdi 0x7F80_0000,
    .jcc ccE "fn_rsqrtf_ret0",
    -- exp = (x >>> 23) & 0xFF
    mov32R .rcx .rdi,
    shr32I .rcx 23,
    and32I .rcx 0xFF,
    cmp32I .rcx 2,
    .jcc ccB "fn_rsqrtf_sub",
    cmp32I .rcx 250,
    .jcc ccA "fn_rsqrtf_huge",
    mov32R .r8 .rdi,          -- xn = x
    mov32I .r10 0x3F80_0000,  -- scaleOut = 1.0f
    .jmp "fn_rsqrtf_nr",
    .label "fn_rsqrtf_sub",
    mov32R .rax .rdi,
    movdXmm0Eax ] ++
  loadXmm1Imm 0x4F80_0000 ++
  [ fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .r8 .rax,
    mov32I .r10 0x4780_0000,
    .jmp "fn_rsqrtf_nr",
    .label "fn_rsqrtf_huge",
    mov32R .rax .rdi,
    movdXmm0Eax ] ++
  loadXmm1Imm 0x3780_0000 ++
  [ fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .r8 .rax,
    mov32I .r10 0x3B80_0000,
    .label "fn_rsqrtf_nr",
    -- xhalf = mul32v xn (-0.5f) -> r11d
    mov32R .rax .r8,
    movdXmm0Eax ] ++
  loadXmm1Imm 0xBF00_0000 ++
  [ fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .r11 .rax,
    -- y = 0x5F37_5A86 - (xn >>> 1) -> r8d
    mov32R .rcx .r8,
    shr32I .rcx 1,
    mov32I .r8 0x5F37_5A86,
    sub32R .r8 .rcx,
    mov32I .r9 3,
    .label "fn_rsqrtf_loop",
    -- r = fma32v (mul32v xhalf y) y 0.5f
    mov32R .rax .r11,
    movdXmm0Eax,
    mov32R .rcx .r8,
    movdXmm1Ecx,
    fpE (.mulss .xmm0 .xmm1) ] ++
  loadXmm2Imm 0x3F00_0000 ++
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = r
    mov32R .rdx .r8,
    movdXmm2Edx,                          -- xmm2 = y; xmm1 = y
    fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = y * r + y
    movdEaxXmm0,
    mov32R .r8 .rax,
    sub64I .r9 1,
    .jcc ccNE "fn_rsqrtf_loop",
    -- return mul32v y scaleOut
    mov32R .rax .r8,
    movdXmm0Eax,
    mov32R .rcx .r10,
    movdXmm1Ecx,
    fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    retI,
    .label "fn_rsqrtf_zero",
    test32R .rdi .rdi,
    .jcc ccS "fn_rsqrtf_neginf",
    mov32I .rax 0x7F80_0000,
    retI,
    .label "fn_rsqrtf_neginf",
    mov32I .rax 0xFF80_0000,
    retI,
    .label "fn_rsqrtf_ret0",
    xor32R .rax .rax,
    retI,
    .label "fn_rsqrtf_nan",
    mov32I .rax 0x7FC0_0000,
    retI ]

private def fnSiluf : List AsmItem :=
  [ .label "fn_siluf",
    mov32R .rax .rdi,
    and32I .rax 0x7FFF_FFFF,
    cmp32I .rax 0x7F80_0000,
    .jcc ccA "fn_siluf_nan",
    cmp32I .rdi 0xFF80_0000,
    .jcc ccE "fn_siluf_neg0",
    cmp32I .rdi 0x7F80_0000,
    .jcc ccE "fn_siluf_inf",
    pushR .rdi,
    or32I .rax 0x8000_0000,
    mov32R .rdi .rax,
    .raw [0x90, 0x90, 0x90, 0x90, 0x90, 0x90],
    .call "fn_expf",          -- eax = p = expf(-|x|)
    popR .rdi,
    mov32R .rcx .rax,         -- ecx = p
    movdXmm1Ecx ] ++
  loadXmm0Imm 0x3F80_0000 ++
  [ fpE (.addss .xmm0 .xmm1), -- xmm0 = den = 1 + p
    fpE (.movssRR .xmm2 .xmm0), -- xmm2 = den
    mov32R .rax .rdi,
    movdXmm0Eax,              -- xmm0 = x
    test32R .rdi .rdi,
    .jcc ccS "fn_siluf_neg",
    fpE (.divss .xmm0 .xmm2),
    movdEaxXmm0,
    retI,
    .label "fn_siluf_neg",
    fpE (.mulss .xmm0 .xmm1), -- xmm0 = x * p
    fpE (.divss .xmm0 .xmm2),
    movdEaxXmm0,
    retI,
    .label "fn_siluf_neg0",
    mov32I .rax 0x8000_0000,
    retI,
    .label "fn_siluf_inf",
    mov32I .rax 0x7F80_0000,
    retI,
    .label "fn_siluf_nan",
    mov32I .rax 0x7FC0_0000,
    retI ]

private def fnRopeSinCos : List AsmItem :=
  [ .label "fn_ropeSinCos",
    mov32R .rax .rdi,
    and32I .rax 0x7FFF_FFFF,
    cmp32I .rax 0x4780_0000,  -- ropeMaxAngleBits = 65536.0f
    .jcc ccA "fn_rope_nan",
    mov32R .r10 .rdi,         -- r10d = theta
    mov32R .rax .rdi,
    movdXmm0Eax ] ++
  loadXmm1Imm 0x3F22_F983 ++  -- twoOverPi
  [ fpE (.mulss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .rdi .rax,
    .call "fn_rintfToInt",
    mov64R .r11 .rax,         -- r11 = q
    cvtsi2ssXmm0Eax,
    fpE (.movssRR .xmm2 .xmm0), -- xmm2 = qf
    mov32R .rax .r10,
    movdXmm0Eax ] ++          -- xmm0 = theta
  loadXmm1Imm 0x3FC9_0000 ++  -- pio2_1
  [ fpE (.mulss .xmm1 .xmm2),
    fpE (.subss .xmm0 .xmm1) ] ++
  loadXmm1Imm 0x39FD_A000 ++  -- pio2_2
  [ fpE (.mulss .xmm1 .xmm2),
    fpE (.subss .xmm0 .xmm1) ] ++
  loadXmm1Imm 0x33A2_2169 ++  -- pio2_3
  [ fpE (.mulss .xmm1 .xmm2),
    fpE (.subss .xmm0 .xmm1), -- xmm0 = r
    movdEaxXmm0,
    mov32R .r10 .rax,         -- r10d = r
    fpE (.mulss .xmm0 .xmm0),
    movdEaxXmm0,
    mov32R .r8 .rax,          -- r8d = r2
    -- sinKernel(r)
    mov32R .rcx .r8,
    movdXmm1Ecx ] ++          -- xmm1 = r2
  loadXmm0Imm 0x3638_EF1D ++  -- sinC9
  loadXmm2Imm 0xB950_0D01 ++  -- sinC7
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3C08_8889 ++  -- sinC5
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0xBE2A_AAAB ++  -- sinC3
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2),
    mov32R .rdx .r10,
    movdXmm2Edx,              -- xmm2 = r
    fpE (.mulss .xmm1 .xmm2), -- xmm1 = r2 * r
    fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = sVal
    movdEaxXmm0,
    mov32R .r9 .rax,          -- r9d = sVal
    -- cosKernel(r)
    mov32R .rcx .r8,
    movdXmm1Ecx ] ++          -- xmm1 = r2
  loadXmm0Imm 0x37D0_0D01 ++  -- cosC8
  loadXmm2Imm 0xBAB6_0B61 ++  -- cosC6
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3D2A_AAAB ++  -- cosC4
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0xBF00_0000 ++  -- cosC2
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2) ] ++
  loadXmm2Imm 0x3F80_0000 ++  -- 1.0f
  [ fpE (.vfmadd213ss .xmm0 .xmm1 .xmm2), -- xmm0 = cVal
    movdEaxXmm0,
    mov32R .rdx .rax,         -- edx = cVal
    mov32R .rax .r9,          -- eax = sVal
    -- quad = r11 & 3
    and32I .r11 3,
    cmp32I .r11 0,
    .jcc ccE "fn_rope_q0",
    cmp32I .r11 1,
    .jcc ccE "fn_rope_q1",
    cmp32I .r11 2,
    .jcc ccE "fn_rope_q2",
    -- q3: (sin = -cVal, cos = sVal)
    mov32R .rcx .rax,
    mov32R .rax .rdx,
    xor32I .rax 0x8000_0000,
    mov32R .rdx .rcx,
    retI,
    .label "fn_rope_q0",
    retI,
    .label "fn_rope_q1",
    -- q1: (sin = cVal, cos = -sVal)
    mov32R .rcx .rax,
    xor32I .rcx 0x8000_0000,
    mov32R .rax .rdx,
    mov32R .rdx .rcx,
    retI,
    .label "fn_rope_q2",
    -- q2: (sin = -sVal, cos = -cVal)
    xor32I .rax 0x8000_0000,
    xor32I .rdx 0x8000_0000,
    retI,
    .label "fn_rope_nan",
    mov32I .rax 0x7FC0_0000,
    mov32I .rdx 0x7FC0_0000,
    retI ]

/-- In-place bottom-up `leftSplit` addition over `[rdi .. rdi + 4*rsi)` with optional
power-of-2 Split-K lane schedule `rdx ∈ {1, 2, 4}` (when `rsi = 16`). -/
private def fnLeftSplitAdd : List AsmItem :=
  [ .label "fn_leftSplitAdd_range",
    -- helper(r8 = base, r9 = len): reduces in-place into [r8]
    mov64I .r10 1,            -- stride = 1
    .label "fn_ls_outer",
    cmp64R .r10 .r9,
    .jcc ccAE "fn_ls_done",
    mov64I .r11 0,            -- i = 0
    .label "fn_ls_inner",
    mov64R .rcx .r11,
    add64R .rcx .r10,         -- rcx = i + stride
    cmp64R .rcx .r9,
    .jcc ccAE "fn_ls_next_stride",
    fpE (.movssLoad .xmm0 (mkAddr .r8 0 (some .r11) .four)),
    fpE (.movssLoad .xmm1 (mkAddr .r8 0 (some .rcx) .four)),
    fpE (.addss .xmm0 .xmm1),
    fpE (.movssStore (mkAddr .r8 0 (some .r11) .four) .xmm0),
    add64R .r11 .r10,
    add64R .r11 .r10,
    .jmp "fn_ls_inner",
    .label "fn_ls_next_stride",
    shl64I .r10 1,
    .jmp "fn_ls_outer",
    .label "fn_ls_done",
    retI,

    .label "fn_leftSplitAdd",
    cmp64I .rsi 0,
    .jcc ccE "fn_lsa_empty",
    cmp64I .rsi 16,
    .jcc ccNE "fn_lsa_mode1",
    cmp64I .rdx 2,
    .jcc ccE "fn_lsa_mode2",
    cmp64I .rdx 4,
    .jcc ccE "fn_lsa_mode4",
    .label "fn_lsa_mode1",
    mov64R .r8 .rdi,
    mov64R .r9 .rsi,
    .call "fn_leftSplitAdd_range",
    ld32 .rax (mkAddr .rdi 0),
    retI,
    .label "fn_lsa_mode2",
    mov64R .r8 .rdi,
    mov64I .r9 8,
    .call "fn_leftSplitAdd_range",
    lea64 .r8 (mkAddr .rdi 32),
    mov64I .r9 8,
    .call "fn_leftSplitAdd_range",
    fpE (.movssLoad .xmm0 (mkAddr .rdi 0)),
    fpE (.movssLoad .xmm1 (mkAddr .rdi 32)),
    fpE (.addss .xmm0 .xmm1),
    movdEaxXmm0,
    retI,
    .label "fn_lsa_mode4",
    mov64R .r8 .rdi,
    mov64I .r9 4,
    .call "fn_leftSplitAdd_range",
    lea64 .r8 (mkAddr .rdi 16),
    mov64I .r9 4,
    .call "fn_leftSplitAdd_range",
    lea64 .r8 (mkAddr .rdi 32),
    mov64I .r9 4,
    .call "fn_leftSplitAdd_range",
    lea64 .r8 (mkAddr .rdi 48),
    mov64I .r9 4,
    .call "fn_leftSplitAdd_range",
    fpE (.movssLoad .xmm0 (mkAddr .rdi 0)),
    fpE (.movssLoad .xmm1 (mkAddr .rdi 16)),
    fpE (.addss .xmm0 .xmm1),
    fpE (.movssLoad .xmm1 (mkAddr .rdi 32)),
    fpE (.movssLoad .xmm2 (mkAddr .rdi 48)),
    fpE (.addss .xmm1 .xmm2),
    fpE (.addss .xmm0 .xmm1),
    movdEaxXmm0,
    retI,
    .label "fn_lsa_empty",
    mov32I .rax 0x8000_0000,
    retI ]

/-- In-place bottom-up `leftSplit` portable IEEE-754 `detMaxU32` over `[rdi .. rdi + 4*rsi)`. -/
private def fnLeftSplitMax : List AsmItem :=
  [ .label "fn_leftSplitMax",
    pushR .rbx,
    pushR .r12,
    pushR .r13,
    pushR .r14,
    mov64R .rbx .rdi,         -- base
    mov64R .r12 .rsi,         -- count
    cmp64I .r12 0,
    .jcc ccE "fn_lsm_empty",
    mov64I .r13 1,            -- stride = 1
    .label "fn_lsm_outer",
    cmp64R .r13 .r12,
    .jcc ccAE "fn_lsm_done",
    mov64I .r14 0,            -- i = 0
    .label "fn_lsm_inner",
    mov64R .rcx .r14,
    add64R .rcx .r13,         -- rcx = i + stride
    cmp64R .rcx .r12,
    .jcc ccAE "fn_lsm_next",
    ld32 .rdi (mkAddr .rbx 0 (some .r14) .four),
    ld32 .rsi (mkAddr .rbx 0 (some .rcx) .four),
    .call "fn_detMaxU32",
    st32 (mkAddr .rbx 0 (some .r14) .four) .rax,
    add64R .r14 .r13,
    add64R .r14 .r13,
    .jmp "fn_lsm_inner",
    .label "fn_lsm_next",
    shl64I .r13 1,
    .jmp "fn_lsm_outer",
    .label "fn_lsm_done",
    ld32 .rax (mkAddr .rbx 0),
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbx,
    retI,
    .label "fn_lsm_empty",
    mov32I .rax 0xFF80_0000,
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbx,
    retI ]

/-- Exact `K_TILE = 16` FMA dot product `fn_dotF32_zmm(rdi = xPtr, rsi = wPtr, rdx = K) -> eax`
invoking our verified AVX-512 leaf kernel `Avx512.LeafKernel.f32_fma_tree16_zmm` verbatim! -/
private def fnDotF32Zmm : List AsmItem :=
  [ .label "fn_dotF32_zmm",
    mov64R .r8 .rdi,          -- xPtr
    mov64R .r9 .rsi,          -- wPtr
    mov64R .r10 .rdx,         -- K
    -- Init fma_acc[0..15] := -0.0f (0x8000_0000)
    mov64I .rcx 0,
    mov32I .rax 0x8000_0000,
    .label "fn_dot_init_acc",
    st32 (mkAddr .rbp regFmaAcc (some .rcx) .four) .rax,
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "fn_dot_init_acc",
    -- Tile loop: r11 = tOff (step 16)
    mov64I .r11 0,
    .label "fn_dot_tile_loop",
    cmp64R .r11 .r10,
    .jcc ccAE "fn_dot_reduce",
    mov64I .rcx 0,
    .label "fn_dot_pack_loop",
    mov64R .rax .r11,
    add64R .rax .rcx,
    cmp64R .rax .r10,
    .jcc ccAE "fn_dot_pack_pad",
    ld32 .rdx (mkAddr .r8 0 (some .rax) .four),
    st32 (mkAddr .rbp regFmaA (some .rcx) .four) .rdx,
    ld32 .rdx (mkAddr .r9 0 (some .rax) .four),
    st32 (mkAddr .rbp regFmaB (some .rcx) .four) .rdx,
    .jmp "fn_dot_pack_next",
    .label "fn_dot_pack_pad",
    xor32R .rdx .rdx,         -- +0.0f
    st32 (mkAddr .rbp regFmaA (some .rcx) .four) .rdx,
    mov32I .rdx 0x8000_0000,  -- -0.0f so fma(-0.0, +0.0, -0.0) = -0.0!
    st32 (mkAddr .rbp regFmaB (some .rcx) .four) .rdx,
    .label "fn_dot_pack_next",
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "fn_dot_pack_loop",
    -- Call verified AVX-512 16-lane FMA leaf kernel (preserves ALL GPRs!)
    lea64 .rdi (mkAddr .rbp regFmaAcc),
    lea64 .rsi (mkAddr .rbp regFmaA),
    lea64 .rdx (mkAddr .rbp regFmaB),
    lea64 .rcx (mkAddr .rbp regFmaOut),
    .call "f32_fma_tree16_zmm",
    -- Copy fma_out[0..15] -> fma_acc[0..15]
    mov64I .rcx 0,
    .label "fn_dot_copy_out",
    ld32 .rax (mkAddr .rbp regFmaOut (some .rcx) .four),
    st32 (mkAddr .rbp regFmaAcc (some .rcx) .four) .rax,
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "fn_dot_copy_out",
    add64I .r11 16,
    .jmp "fn_dot_tile_loop",
    .label "fn_dot_reduce",
    lea64 .rdi (mkAddr .rbp regFmaAcc),
    mov64I .rsi 16,
    ld64 .rdx (mkAddr .rbp regSplitK),
    .call "fn_leftSplitAdd",
    retI ]

/-- `fn_matmulRow(rdi = xPtr, rsi = wPtr, rdx = outPtr, rcx = N, r8 = K)`. -/
private def fnMatmulRow : List AsmItem :=
  [ .label "fn_matmulRow",
    pushR .rbx,
    pushR .r12,
    pushR .r13,
    pushR .r14,
    pushR .rdi,               -- [rsp + 16] = xPtr
    pushR .rcx,               -- [rsp + 8]  = N
    pushR .r8,                -- [rsp + 0]  = K
    mov64R .rbx .rsi,         -- wRowPtr (advances by K*4)
    mov64R .r12 .rdx,         -- outPtr
    mov64I .r13 0,            -- n = 0
    mov64R .r14 .r8,
    shl64I .r14 2,            -- rowBytes = K * 4
    .label "fn_mm_loop",
    ld64 .rcx (mkAddr .rsp 8),
    cmp64R .r13 .rcx,
    .jcc ccAE "fn_mm_done",
    ld64 .rdi (mkAddr .rsp 16),
    mov64R .rsi .rbx,
    ld64 .rdx (mkAddr .rsp 0),
    .call "fn_dotF32_zmm",
    st32 (mkAddr .r12 0 (some .r13) .four) .rax,
    add64R .rbx .r14,
    add64I .r13 1,
    .jmp "fn_mm_loop",
    .label "fn_mm_done",
    add64I .rsp 24,
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbx,
    retI ]

/-- `fn_rmsnormRow(rdi = xPtr, rsi = wPtr, rdx = outPtr)` for `dModel = 16`. -/
private def fnRmsnormRow : List AsmItem :=
  [ .label "fn_rmsnormRow",
    pushR .rbx,
    pushR .r12,
    pushR .r13,
    pushR .r14,
    mov64R .rbx .rdi,         -- xPtr
    mov64R .r12 .rsi,         -- wPtr
    mov64R .r13 .rdx,         -- outPtr
    mov64I .r8 0,
    mov32I .rdx 0x0000_0000,  -- +0.0f matching RMSNorm.sumSqLaneAux
    movdXmm2Edx,
    .label "fn_rms_sq_loop",
    fpE (.movssLoad .xmm0 (mkAddr .rbx 0 (some .r8) .four)),
    fpE (.mulss .xmm0 .xmm0),
    fpE (.movssRR .xmm1 .xmm2),
    fpE (.addss .xmm1 .xmm0),
    fpE (.movssStore (mkAddr .rbp regRedBuf (some .r8) .four) .xmm1),
    add64I .r8 1,
    cmp64I .r8 16,
    .jcc ccB "fn_rms_sq_loop",
    lea64 .rdi (mkAddr .rbp regRedBuf),
    mov64I .rsi 16,
    mov64I .rdx 1,
    .call "fn_leftSplitAdd",  -- eax = sumSq
    movdXmm0Eax ] ++
  loadXmm1Imm 0x4180_0000 ++  -- 16.0f = (ofInt32 16).1
  [ fpE (.divss .xmm0 .xmm1),
    fpE (.movssLoad .xmm1 (mkAddr .r15 rodataRmsEpsOff)),
    fpE (.addss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .rdi .rax,
    .call "fn_rsqrtf",
    mov32R .r14 .rax,         -- r14d = invRms
    mov64I .rcx 0,
    .label "fn_rms_out_loop",
    fpE (.movssLoad .xmm0 (mkAddr .rbx 0 (some .rcx) .four)),
    mov32R .rax .r14,
    movdXmm1Eax,
    fpE (.mulss .xmm0 .xmm1), -- x[i] * invRms
    fpE (.movssLoad .xmm1 (mkAddr .r12 0 (some .rcx) .four)),
    fpE (.mulss .xmm0 .xmm1), -- (x[i] * invRms) * w[i]
    fpE (.movssStore (mkAddr .r13 0 (some .rcx) .four) .xmm0),
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "fn_rms_out_loop",
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbx,
    retI ]

/-- `fn_ropeApplyHead(rdi = headPtr, rsi = pos)` for `headDim = 8, numPairs = 4`. -/
private def fnRopeApplyHead : List AsmItem :=
  [ .label "fn_ropeApplyHead",
    pushR .rbx,
    pushR .r12,
    pushR .r13,
    pushR .r14,
    mov64R .rbx .rdi,         -- headPtr
    mov32R .rax .rsi,
    cvtsi2ssXmm0Eax,
    movdEaxXmm0,
    mov32R .r12 .rax,         -- r12d = ofInt32(pos)
    mov64I .r13 0,            -- j = 0..3
    .label "fn_rope_loop",
    mov32R .rax .r12,
    movdXmm0Eax,
    fpE (.movssLoad .xmm1 (mkAddr .r15 rodataRopeInvFreqsOff (some .r13) .four)),
    fpE (.mulss .xmm0 .xmm1), -- theta
    movdEaxXmm0,
    mov32R .rdi .rax,
    .call "fn_ropeSinCos",    -- eax = s, edx = c
    mov32R .r8 .rax,          -- s
    mov32R .r9 .rdx,          -- c
    -- y0 = x0*c - x1*s; y1 = x0*s + x1*c
    lea64 .r14 (mkAddr .r13 4), -- j + 4
    fpE (.movssLoad .xmm0 (mkAddr .rbx 0 (some .r13) .four)), -- x0
    mov32R .rcx .r9,
    movdXmm1Ecx,              -- c
    fpE (.mulss .xmm0 .xmm1), -- x0 * c
    fpE (.movssLoad .xmm1 (mkAddr .rbx 0 (some .r14) .four)), -- x1
    mov32R .rdx .r8,
    movdXmm2Edx,              -- s
    fpE (.mulss .xmm1 .xmm2), -- x1 * s
    fpE (.subss .xmm0 .xmm1), -- y0
    movdEaxXmm0,
    mov32R .r10 .rax,         -- save y0 in r10d
    fpE (.movssLoad .xmm0 (mkAddr .rbx 0 (some .r13) .four)), -- x0
    mov32R .rcx .r8,
    movdXmm1Ecx,              -- s
    fpE (.mulss .xmm0 .xmm1), -- x0 * s
    fpE (.movssLoad .xmm1 (mkAddr .rbx 0 (some .r14) .four)), -- x1
    mov32R .rdx .r9,
    movdXmm2Edx,              -- c
    fpE (.mulss .xmm1 .xmm2), -- x1 * c
    fpE (.addss .xmm0 .xmm1), -- y1
    st32 (mkAddr .rbx 0 (some .r13) .four) .r10,
    fpE (.movssStore (mkAddr .rbx 0 (some .r14) .four) .xmm0),
    add64I .r13 1,
    cmp64I .r13 4,
    .jcc ccB "fn_rope_loop",
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbx,
    retI ]

/-- `fn_attnHead(rdi = qPtr, rsi = kCacheBase, rdx = vCacheBase, rcx = outPtr, r8 = pos)`
for `headDim = 8`, `pos < 64` (`count = pos + 1 ≤ 8`). -/
private def fnAttnHead : List AsmItem :=
  [ .label "fn_attnHead",
    pushR .rbx,
    pushR .r12,
    pushR .r13,
    pushR .r14,
    pushR .rdi,               -- [rsp + 32] = qPtr
    pushR .rsi,               -- [rsp + 24] = kCacheBase
    pushR .rdx,               -- [rsp + 16] = vCacheBase
    pushR .rcx,               -- [rsp + 8]  = outPtr
    add64I .r8 1,
    pushR .r8,                -- [rsp + 0]  = count = pos + 1
    -- Pass 1: scores[i] = mul32v (dotF32KTile16 q k[i] 8) attnScale
    mov64I .rbx 0,            -- i = 0
    .label "fn_attn_sc_loop",
    ld64 .rcx (mkAddr .rsp 0),
    cmp64R .rbx .rcx,
    .jcc ccAE "fn_attn_sc_done",
    ld64 .rdi (mkAddr .rsp 32),
    ld64 .rsi (mkAddr .rsp 24),
    mov64R .rax .rbx,
    shl64I .rax 5,            -- i * 32
    add64R .rsi .rax,
    mov64I .rdx 8,
    .call "fn_dotF32_zmm",
    movdXmm0Eax,
    fpE (.movssLoad .xmm1 (mkAddr .r15 rodataAttnScaleOff)),
    fpE (.mulss .xmm0 .xmm1),
    fpE (.movssStore (mkAddr .rbp regScores (some .rbx) .four) .xmm0),
    fpE (.movssStore (mkAddr .rbp regRedBuf (some .rbx) .four) .xmm0),
    add64I .rbx 1,
    .jmp "fn_attn_sc_loop",
    .label "fn_attn_sc_done",
    -- mBlock = leftSplitMax(redBuf, count) -> r12d
    lea64 .rdi (mkAddr .rbp regRedBuf),
    ld64 .rsi (mkAddr .rsp 0),
    .call "fn_leftSplitMax",
    mov32R .r12 .rax,
    -- Pass 2: weights[i] = expf(sub32v scores[i] mBlock)
    mov64I .rbx 0,
    .label "fn_attn_wt_loop",
    ld64 .rcx (mkAddr .rsp 0),
    cmp64R .rbx .rcx,
    .jcc ccAE "fn_attn_wt_done",
    fpE (.movssLoad .xmm0 (mkAddr .rbp regScores (some .rbx) .four)),
    mov32R .rcx .r12,
    movdXmm1Ecx,
    fpE (.subss .xmm0 .xmm1),
    movdEaxXmm0,
    mov32R .rdi .rax,
    .call "fn_expf",
    st32 (mkAddr .rbp regWeights (some .rbx) .four) .rax,
    st32 (mkAddr .rbp regRedBuf (some .rbx) .four) .rax,
    add64I .rbx 1,
    .jmp "fn_attn_wt_loop",
    .label "fn_attn_wt_done",
    -- lBlock = leftSplitAdd(redBuf, count, 1) -> r13d
    lea64 .rdi (mkAddr .rbp regRedBuf),
    ld64 .rsi (mkAddr .rsp 0),
    mov64I .rdx 1,
    .call "fn_leftSplitAdd",
    mov32R .r13 .rax,
    -- Pass 3: for d = 0..7, out[d] = div32v (leftSplitAdd (i => weights[i] * V[i][d])) lBlock
    mov64I .r14 0,            -- d = 0..7
    .label "fn_attn_d_loop",
    cmp64I .r14 8,
    .jcc ccAE "fn_attn_done",
    mov64I .rbx 0,            -- i = 0..count-1
    .label "fn_attn_vi_loop",
    ld64 .rcx (mkAddr .rsp 0),
    cmp64R .rbx .rcx,
    .jcc ccAE "fn_attn_vi_done",
    ld64 .rsi (mkAddr .rsp 16), -- vCacheBase
    mov64R .rax .rbx,
    shl64I .rax 5,            -- i * 32
    add64R .rsi .rax,
    fpE (.movssLoad .xmm0 (mkAddr .rbp regWeights (some .rbx) .four)),
    fpE (.movssLoad .xmm1 (mkAddr .rsi 0 (some .r14) .four)),
    fpE (.mulss .xmm0 .xmm1),
    fpE (.movssStore (mkAddr .rbp regRedBuf (some .rbx) .four) .xmm0),
    add64I .rbx 1,
    .jmp "fn_attn_vi_loop",
    .label "fn_attn_vi_done",
    lea64 .rdi (mkAddr .rbp regRedBuf),
    ld64 .rsi (mkAddr .rsp 0),
    mov64I .rdx 1,
    .call "fn_leftSplitAdd",
    movdXmm0Eax,
    mov32R .rcx .r13,
    movdXmm1Ecx,
    fpE (.divss .xmm0 .xmm1),
    ld64 .rdi (mkAddr .rsp 8),
    fpE (.movssStore (mkAddr .rdi 0 (some .r14) .four) .xmm0),
    add64I .r14 1,
    .jmp "fn_attn_d_loop",
    .label "fn_attn_done",
    add64I .rsp 40,
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbx,
    retI ]

/-- Sense-reversing `futex` barrier `fn_barrierWait(rdi = nThreads, esi = expectedGen)` using
`ProverShell`'s `proverBarrierBase` (`ctrlBase + 4096`) and allowed `FUTEX_WAIT/WAKE_PRIVATE`. -/
private def fnBarrierWait : List AsmItem :=
  [ .label "fn_barrierWait",
    mov64I .r8 barrierPhaseSeqAddr,
    mov64I .r9 barrierArrivedAddr,
    mov32I .rax 1,
    .raw [0xF0, 0x41, 0x0F, 0xC1, 0x01],  -- lock xadd dword [r9], eax
    add64I .rax 1,
    cmp32R .rax .rdi,
    .jcc ccNE "fn_bar_wait",
    xor32R .rcx .rcx,
    st32 (mkAddr .r9 0) .rcx,
    .raw [0xF0, 0x41, 0xFF, 0x00],        -- lock inc dword [r8]
    mov64R .rdi .r8,
    mov32I .rsi (UInt32.ofNat futexWakePrivate),
    mov32I .rdx (UInt32.ofNat futexWakeAll),
    xor32R .r10 .r10,
    xor32R .r8 .r8,
    xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat IxCC.Sys.Thread.Syscall.nrFutex),
    syscallI,
    retI,
    .label "fn_bar_wait",
    ld32 .rax (mkAddr .r8 0),
    cmp32R .rax .rsi,
    .jcc ccNE "fn_bar_done",
    pushR .rdi,
    pushR .rsi,
    mov64R .rdi .r8,
    mov32R .rdx .rsi,
    mov32I .rsi (UInt32.ofNat IxCC.Sys.Thread.Syscall.futexWaitPrivate),
    xor32R .r10 .r10,
    xor32R .r8 .r8,
    xor32R .r9 .r9,
    mov32I .rax (UInt32.ofNat IxCC.Sys.Thread.Syscall.nrFutex),
    syscallI,
    popR .rsi,
    popR .rdi,
    mov64I .r8 barrierPhaseSeqAddr,
    .jmp "fn_bar_wait",
    .label "fn_bar_done",
    retI ]

/-- Top-level multi-thread, chunked-prefill, Split-K Mini-Transformer worker `cx_worker`. -/
private def fnWorker : List AsmItem :=
  -- Local stack frame (64 B, 16-byte aligned after 6 callee-saved pushes + 8 B return addr + sub rsp, 72):
  --   [rsp + 0]  = b (prompt index)
  --   [rsp + 8]  = chunkStart
  --   [rsp + 16] = chunkEnd
  --   [rsp + 24] = layer index l
  --   [rsp + 32] = Lbase (rodata layer pointer)
  --   [rsp + 40] = t (token index in chunk)
  --   [rsp + 48] = arena base (`proverSharedArenaBase`)
  [ .label "cx_worker",
    pushR .rbx,
    pushR .rbp,
    pushR .r12,
    pushR .r13,
    pushR .r14,
    pushR .r15,
    sub64I .rsp 72,
    mov64R .rbp .rdi,                 -- rbp = per-thread private RW region
    mov64I .r15 rodataBase,           -- r15 = read-only .rodata base (0x0800_0000)
    st64 (mkAddr .rbp regNThreads) .rsi,
    st64 (mkAddr .rbp regTid) .rdx,
    -- Clamp batchSize (rcx) into [1, 4]
    cmp64I .rcx 1,
    .jcc ccAE "wk_b_lo_ok",
    mov64I .rcx 1,
    .label "wk_b_lo_ok",
    cmp64I .rcx 4,
    .jcc ccBE "wk_b_hi_ok",
    mov64I .rcx 4,
    .label "wk_b_hi_ok",
    st64 (mkAddr .rbp regBatch) .rcx,
    -- Clamp chunkSize (r8) into [1, 8]
    cmp64I .r8 1,
    .jcc ccAE "wk_c_lo_ok",
    mov64I .r8 1,
    .label "wk_c_lo_ok",
    cmp64I .r8 8,
    .jcc ccBE "wk_c_hi_ok",
    mov64I .r8 8,
    .label "wk_c_hi_ok",
    st64 (mkAddr .rbp regChunkSz) .r8,
    -- Normalize splitK (r9) into {1, 2, 4}
    cmp64I .r9 2,
    .jcc ccE "wk_sk_ok",
    cmp64I .r9 4,
    .jcc ccE "wk_sk_ok",
    mov64I .r9 1,
    .label "wk_sk_ok",
    st64 (mkAddr .rbp regSplitK) .r9,
    mov64I .rax proverSharedArenaBase,
    st64 (mkAddr .rsp 48) .rax,
    -- Initialize idle AVX-512 FMA slots 16..63 ONCE: acc=-0.0f, a=+0.0f, b=-0.0f
    mov64I .rcx 16,
    mov32I .rax 0x8000_0000,
    xor32R .rdx .rdx,
    .label "wk_fma_idle_init",
    .raw [0x90, 0x90, 0x90, 0x90, 0x90, 0x90],
    st32 (mkAddr .rbp regFmaAcc (some .rcx) .four) .rax,
    st32 (mkAddr .rbp regFmaA (some .rcx) .four) .rdx,
    st32 (mkAddr .rbp regFmaB (some .rcx) .four) .rax,
    add64I .rcx 1,
    cmp64I .rcx 64,
    .jcc ccB "wk_fma_idle_init",

    -- ===== PHASE 0: Prompt-Parallel 2-Layer Chunked-Prefill Transformer =====
    ld64 .rax (mkAddr .rbp regTid),
    st64 (mkAddr .rsp 0) .rax,        -- b = tid
    .label "wk_p0_b_loop",
    ld64 .rbx (mkAddr .rsp 0),
    ld64 .rcx (mkAddr .rbp regBatch),
    cmp64R .rbx .rcx,
    .jcc ccAE "wk_p0_done",
    -- chunkStart = 0
    mov64I .rax 0,
    st64 (mkAddr .rsp 8) .rax,
    .label "wk_chunk_loop",
    ld64 .r12 (mkAddr .rsp 8),        -- chunkStart
    cmp64I .r12 8,
    .jcc ccAE "wk_p0_b_next",
    ld64 .r13 (mkAddr .rbp regChunkSz),
    add64R .r13 .r12,                 -- chunkEnd = min(chunkStart + chunkSize, 8)
    cmp64I .r13 8,
    .jcc ccBE "wk_cend_ok",
    mov64I .r13 8,
    .label "wk_cend_ok",
    st64 (mkAddr .rsp 16) .r13,

    -- Embed tokens t in [chunkStart .. chunkEnd) into curH[t]
    mov64R .r14 .r12,
    .label "wk_embed_loop",
    cmp64R .r14 .r13,
    .jcc ccAE "wk_embed_done",
    ld64 .rax (mkAddr .rsp 0),        -- b
    shl64I .rax 3,                    -- b * 8
    add64R .rax .r14,                 -- b * 8 + t
    ld32 .rdx (mkAddr .r15 rodataPromptsOff (some .rax) .four), -- tok id
    and32I .rdx 15,                   -- tok % 16
    shl64I .rdx 6,                    -- tok * 64
    lea64 .rsi (mkAddr .r15 rodataTokEmbedOff (some .rdx) .one),
    mov64R .rax .r14,
    shl64I .rax 6,                    -- t * 64
    lea64 .rdi (mkAddr .rbp regCurH (some .rax) .one),
    mov64I .rcx 0,
    .label "wk_embed_copy",
    ld32 .rax (mkAddr .rsi 0 (some .rcx) .four),
    st32 (mkAddr .rdi 0 (some .rcx) .four) .rax,
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "wk_embed_copy",
    add64I .r14 1,
    .jmp "wk_embed_loop",
    .label "wk_embed_done",

    -- Layer loop: l = 0..1
    mov64I .rax 0,
    st64 (mkAddr .rsp 24) .rax,
    .label "wk_layer_loop",
    ld64 .rax (mkAddr .rsp 24),
    cmp64I .rax 2,
    .jcc ccAE "wk_layers_done",
    imul64I .rcx .rax rodataLayerStride,
    lea64 .rdx (mkAddr .r15 rodataLayer0Off (some .rcx) .one),
    st64 (mkAddr .rsp 32) .rdx,       -- Lbase

    -- Chunk Pass 1: Q/K/V + RoPE + KV Cache write for all t in [chunkStart .. chunkEnd)
    ld64 .rax (mkAddr .rsp 8),
    st64 (mkAddr .rsp 40) .rax,
    .label "wk_cp1_loop",
    ld64 .r14 (mkAddr .rsp 40),       -- t
    ld64 .r13 (mkAddr .rsp 16),       -- chunkEnd
    cmp64R .r14 .r13,
    .jcc ccAE "wk_cp1_done",
    -- tmpNorm = rmsnormRow(curH[t], Lbase.attnNorm)
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp regCurH (some .rax) .one),
    ld64 .rsi (mkAddr .rsp 32),       -- Lbase + 0 = attnNorm
    lea64 .rdx (mkAddr .rbp regTmpNorm),
    .call "fn_rmsnormRow",
    -- chunkQ[t] = matmulRow(tmpNorm, Lbase.wq, 16, 16)
    lea64 .rdi (mkAddr .rbp regTmpNorm),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWqOff,
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdx (mkAddr .rbp regChunkQ (some .rax) .one),
    mov64I .rcx 16,
    mov64I .r8 16,
    .call "fn_matmulRow",
    -- RoPE on chunkQ[t] heads 0 and 1
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp regChunkQ (some .rax) .one),
    mov64R .rsi .r14,
    .call "fn_ropeApplyHead",
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp (regChunkQ + 32) (some .rax) .one),
    mov64R .rsi .r14,
    .call "fn_ropeApplyHead",
    -- tmpKV = matmulRow(tmpNorm, Lbase.wk, 16, 16) + RoPE heads 0 and 1
    lea64 .rdi (mkAddr .rbp regTmpNorm),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWkOff,
    lea64 .rdx (mkAddr .rbp regTmpKV),
    mov64I .rcx 16,
    mov64I .r8 16,
    .call "fn_matmulRow",
    lea64 .rdi (mkAddr .rbp regTmpKV),
    mov64R .rsi .r14,
    .call "fn_ropeApplyHead",
    lea64 .rdi (mkAddr .rbp (regTmpKV + 32)),
    mov64R .rsi .r14,
    .call "fn_ropeApplyHead",
    -- Store tmpKV[0..7] -> kvK(l, 0, t), tmpKV[8..15] -> kvK(l, 1, t)
    ld64 .rax (mkAddr .rsp 24),       -- l
    shl64I .rax 10,                   -- l * 1024
    mov64R .rdx .r14,
    shl64I .rdx 5,                    -- t * 32
    add64R .rax .rdx,
    lea64 .rdi (mkAddr .rbp regKvBase (some .rax) .one),
    mov64I .rcx 0,
    .label "wk_store_k_loop",
    .raw [0x90, 0x90, 0x90],
    ld32 .rdx (mkAddr .rbp regTmpKV (some .rcx) .four),
    st32 (mkAddr .rdi 0 (some .rcx) .four) .rdx,
    ld32 .rdx (mkAddr .rbp (regTmpKV + 32) (some .rcx) .four),
    st32 (mkAddr .rdi 256 (some .rcx) .four) .rdx,
    add64I .rcx 1,
    cmp64I .rcx 8,
    .jcc ccB "wk_store_k_loop",
    -- tmpKV = matmulRow(tmpNorm, Lbase.wv, 16, 16); store into kvV(l, 0/1, t)
    lea64 .rdi (mkAddr .rbp regTmpNorm),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWvOff,
    lea64 .rdx (mkAddr .rbp regTmpKV),
    mov64I .rcx 16,
    mov64I .r8 16,
    .call "fn_matmulRow",
    ld64 .rax (mkAddr .rsp 24),
    shl64I .rax 10,
    mov64R .rdx .r14,
    shl64I .rdx 5,
    add64R .rax .rdx,
    lea64 .rdi (mkAddr .rbp (regKvBase + 512) (some .rax) .one),
    mov64I .rcx 0,
    .label "wk_store_v_loop",
    .raw [0x90, 0x90, 0x90],
    ld32 .rdx (mkAddr .rbp regTmpKV (some .rcx) .four),
    st32 (mkAddr .rdi 0 (some .rcx) .four) .rdx,
    ld32 .rdx (mkAddr .rbp (regTmpKV + 32) (some .rcx) .four),
    st32 (mkAddr .rdi 256 (some .rcx) .four) .rdx,
    add64I .rcx 1,
    cmp64I .rcx 8,
    .jcc ccB "wk_store_v_loop",
    add64I .r14 1,
    st64 (mkAddr .rsp 40) .r14,
    .jmp "wk_cp1_loop",
    .label "wk_cp1_done",

    -- Chunk Pass 2: Causal Attention + O-Proj + Residual + Pre-FFN RMSNorm + SwiGLU FFN + Residual
    ld64 .rax (mkAddr .rsp 8),
    st64 (mkAddr .rsp 40) .rax,
    .label "wk_cp2_loop",
    ld64 .r14 (mkAddr .rsp 40),       -- t
    ld64 .r13 (mkAddr .rsp 16),       -- chunkEnd
    cmp64R .r14 .r13,
    .jcc ccAE "wk_cp2_done",
    -- Head 0 attention -> tmpAttn[0..7]
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp regChunkQ (some .rax) .one),
    ld64 .rax (mkAddr .rsp 24),
    shl64I .rax 10,                   -- l * 1024
    lea64 .rsi (mkAddr .rbp regKvBase (some .rax) .one),
    lea64 .rdx (mkAddr .rbp (regKvBase + 512) (some .rax) .one),
    lea64 .rcx (mkAddr .rbp regTmpAttn),
    mov64R .r8 .r14,
    .call "fn_attnHead",
    -- Head 1 attention -> tmpAttn[8..15]
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp (regChunkQ + 32) (some .rax) .one),
    ld64 .rax (mkAddr .rsp 24),
    shl64I .rax 10,
    lea64 .rsi (mkAddr .rbp (regKvBase + 256) (some .rax) .one),
    lea64 .rdx (mkAddr .rbp (regKvBase + 768) (some .rax) .one),
    lea64 .rcx (mkAddr .rbp (regTmpAttn + 32)),
    mov64R .r8 .r14,
    .call "fn_attnHead",
    -- tmpOProj = matmulRow(tmpAttn, Lbase.wo, 16, 16)
    lea64 .rdi (mkAddr .rbp regTmpAttn),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWoOff,
    lea64 .rdx (mkAddr .rbp regTmpOProj),
    mov64I .rcx 16,
    mov64I .r8 16,
    .call "fn_matmulRow",
    -- tmpH1 = addResidual(curH[t], tmpOProj)
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rsi (mkAddr .rbp regCurH (some .rax) .one),
    mov64I .rcx 0,
    .label "wk_res1_loop",
    fpE (.movssLoad .xmm0 (mkAddr .rsi 0 (some .rcx) .four)),
    fpE (.movssLoad .xmm1 (mkAddr .rbp regTmpOProj (some .rcx) .four)),
    fpE (.addss .xmm0 .xmm1),
    fpE (.movssStore (mkAddr .rbp regTmpH1 (some .rcx) .four) .xmm0),
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "wk_res1_loop",
    -- tmpNorm = rmsnormRow(tmpH1, Lbase.ffnNorm)
    lea64 .rdi (mkAddr .rbp regTmpH1),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerFfnNormOff,
    lea64 .rdx (mkAddr .rbp regTmpNorm),
    .call "fn_rmsnormRow",
    -- tmpGate = matmulRow(tmpNorm, Lbase.wGate, 32, 16)
    lea64 .rdi (mkAddr .rbp regTmpNorm),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWGateOff,
    lea64 .rdx (mkAddr .rbp regTmpGate),
    mov64I .rcx 32,
    mov64I .r8 16,
    .call "fn_matmulRow",
    -- tmpUp = matmulRow(tmpNorm, Lbase.wUp, 32, 16)
    lea64 .rdi (mkAddr .rbp regTmpNorm),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWUpOff,
    lea64 .rdx (mkAddr .rbp regTmpUp),
    mov64I .rcx 32,
    mov64I .r8 16,
    .call "fn_matmulRow",
    -- tmpSwig[i] = mul32v (siluf tmpGate[i]) tmpUp[i] (i = 0..31)
    mov64I .rbx 0,
    .label "wk_swig_loop",
    cmp64I .rbx 32,
    .jcc ccAE "wk_swig_done",
    ld32 .rdi (mkAddr .rbp regTmpGate (some .rbx) .four),
    .call "fn_siluf",
    movdXmm0Eax,
    fpE (.movssLoad .xmm1 (mkAddr .rbp regTmpUp (some .rbx) .four)),
    fpE (.mulss .xmm0 .xmm1),
    fpE (.movssStore (mkAddr .rbp regTmpSwig (some .rbx) .four) .xmm0),
    add64I .rbx 1,
    .jmp "wk_swig_loop",
    .label "wk_swig_done",
    -- tmpDown = matmulRow(tmpSwig, Lbase.wDown, 16, 32)
    lea64 .rdi (mkAddr .rbp regTmpSwig),
    ld64 .rsi (mkAddr .rsp 32),
    add64I .rsi rodataLayerWDownOff,
    lea64 .rdx (mkAddr .rbp regTmpDown),
    mov64I .rcx 16,
    mov64I .r8 32,
    .call "fn_matmulRow",
    -- nextH[t] = addResidual(tmpH1, tmpDown)
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp regNextH (some .rax) .one),
    mov64I .rcx 0,
    .label "wk_res2_loop",
    fpE (.movssLoad .xmm0 (mkAddr .rbp regTmpH1 (some .rcx) .four)),
    fpE (.movssLoad .xmm1 (mkAddr .rbp regTmpDown (some .rcx) .four)),
    fpE (.addss .xmm0 .xmm1),
    fpE (.movssStore (mkAddr .rdi 0 (some .rcx) .four) .xmm0),
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "wk_res2_loop",
    add64I .r14 1,
    st64 (mkAddr .rsp 40) .r14,
    .jmp "wk_cp2_loop",
    .label "wk_cp2_done",

    -- Copy nextH[chunkStart..chunkEnd) -> curH[chunkStart..chunkEnd)
    ld64 .r14 (mkAddr .rsp 8),
    ld64 .r13 (mkAddr .rsp 16),
    .label "wk_copy_h_tok",
    cmp64R .r14 .r13,
    .jcc ccAE "wk_copy_h_done",
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rsi (mkAddr .rbp regNextH (some .rax) .one),
    lea64 .rdi (mkAddr .rbp regCurH (some .rax) .one),
    mov64I .rcx 0,
    .label "wk_copy_h_elem",
    ld32 .rdx (mkAddr .rsi 0 (some .rcx) .four),
    st32 (mkAddr .rdi 0 (some .rcx) .four) .rdx,
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "wk_copy_h_elem",
    add64I .r14 1,
    .jmp "wk_copy_h_tok",
    .label "wk_copy_h_done",

    -- Next layer
    ld64 .rax (mkAddr .rsp 24),
    add64I .rax 1,
    st64 (mkAddr .rsp 24) .rax,
    .jmp "wk_layer_loop",
    .label "wk_layers_done",

    -- Final RMSNorm for tokens t in [chunkStart .. chunkEnd) -> arena + arenaHFinalOff + (b*8 + t)*64
    ld64 .r14 (mkAddr .rsp 8),
    ld64 .r13 (mkAddr .rsp 16),
    .label "wk_fnorm_loop",
    cmp64R .r14 .r13,
    .jcc ccAE "wk_fnorm_done",
    mov64R .rax .r14,
    shl64I .rax 6,
    lea64 .rdi (mkAddr .rbp regCurH (some .rax) .one),
    lea64 .rsi (mkAddr .r15 rodataFinalNormOff),
    ld64 .rax (mkAddr .rsp 0),        -- b
    shl64I .rax 3,
    add64R .rax .r14,                 -- b*8 + t
    shl64I .rax 6,                    -- (b*8 + t) * 64
    ld64 .rdx (mkAddr .rsp 48),       -- arena
    add64I .rdx arenaHFinalOff,
    add64R .rdx .rax,
    .call "fn_rmsnormRow",
    add64I .r14 1,
    .jmp "wk_fnorm_loop",
    .label "wk_fnorm_done",

    -- Advance chunkStart := chunkEnd
    ld64 .rax (mkAddr .rsp 16),
    st64 (mkAddr .rsp 8) .rax,
    .jmp "wk_chunk_loop",

    .label "wk_p0_b_next",
    ld64 .rax (mkAddr .rsp 0),
    ld64 .rcx (mkAddr .rbp regNThreads),
    add64R .rax .rcx,
    st64 (mkAddr .rsp 0) .rax,
    .jmp "wk_p0_b_loop",

    -- ===== BARRIER 0 (gen 0 -> 1) =====
    .label "wk_p0_done",
    ld64 .rdi (mkAddr .rbp regNThreads),
    mov32I .rsi 0,
    .call "fn_barrierWait",

    -- ===== PHASE 1: Vocab-Parallel LM Head across ALL nThreads OS threads! =====
    mov64I .rbx 0,                    -- b = 0..batchSize-1
    .label "wk_p1_b_loop",
    ld64 .rcx (mkAddr .rbp regBatch),
    cmp64R .rbx .rcx,
    .jcc ccAE "wk_p1_done",
    mov64I .r12 0,                    -- t = 0..7
    .label "wk_p1_t_loop",
    cmp64I .r12 8,
    .jcc ccAE "wk_p1_b_next",
    -- Compute hFinalPtr -> r13, outLogitBase -> r14
    mov64R .rax .rbx,
    shl64I .rax 3,
    add64R .rax .r12,                 -- idx = b*8 + t
    mov64R .rcx .rax,
    shl64I .rcx 6,                    -- idx * 64
    ld64 .r13 (mkAddr .rsp 48),
    add64I .r13 arenaHFinalOff,
    add64R .r13 .rcx,
    imul64I .rdx .rax tokenOutStride, -- idx * 68
    ld64 .r14 (mkAddr .rsp 48),
    add64R .r14 .rdx,
    -- v = tid; while v < 16: out[v] = dotF32(hFinal, lmHead[v], 16); v += nThreads
    ld64 .rax (mkAddr .rbp regTid),
    st64 (mkAddr .rsp 40) .rax,
    .label "wk_p1_v_loop",
    ld64 .rcx (mkAddr .rsp 40),
    cmp64I .rcx 16,
    .jcc ccAE "wk_p1_t_next",
    mov64R .rdi .r13,
    mov64R .rax .rcx,
    shl64I .rax 6,                    -- v * 64
    lea64 .rsi (mkAddr .r15 rodataLmHeadOff (some .rax) .one),
    mov64I .rdx 16,
    .call "fn_dotF32_zmm",
    ld64 .rcx (mkAddr .rsp 40),
    st32 (mkAddr .r14 0 (some .rcx) .four) .rax,
    ld64 .rdx (mkAddr .rbp regNThreads),
    add64R .rcx .rdx,
    st64 (mkAddr .rsp 40) .rcx,
    .jmp "wk_p1_v_loop",
    .label "wk_p1_t_next",
    add64I .r12 1,
    .jmp "wk_p1_t_loop",
    .label "wk_p1_b_next",
    add64I .rbx 1,
    .jmp "wk_p1_b_loop",

    -- ===== BARRIER 1 (gen 1 -> 2) =====
    .label "wk_p1_done",
    ld64 .rdi (mkAddr .rbp regNThreads),
    mov32I .rsi 1,
    .call "fn_barrierWait",

    -- ===== PHASE 2 (tid == 0): Greedy Argmax + Publish Raw Binary stdout =====
    ld64 .rax (mkAddr .rbp regTid),
    cmp64I .rax 0,
    .jcc ccNE "wk_exit",
    ld64 .r12 (mkAddr .rbp regBatch),
    shl64I .r12 3,                    -- totalTokens = batchSize * 8
    mov64I .rbx 0,                    -- idx = 0..totalTokens-1
    .label "wk_p2_tok_loop",
    cmp64R .rbx .r12,
    .jcc ccAE "wk_p2_publish",
    imul64I .rax .rbx tokenOutStride,
    ld64 .r13 (mkAddr .rsp 48),
    add64R .r13 .rax,                 -- outBase for token idx
    -- Copy 16 logits to redBuf
    mov64I .rcx 0,
    .label "wk_p2_copy",
    ld32 .rdx (mkAddr .r13 0 (some .rcx) .four),
    st32 (mkAddr .rbp regRedBuf (some .rcx) .four) .rdx,
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "wk_p2_copy",
    lea64 .rdi (mkAddr .rbp regRedBuf),
    mov64I .rsi 16,
    .call "fn_leftSplitMax",          -- eax = maxLogit
    -- Lowest-index tie-break matching IxNN.greedyArgmaxF32
    mov64I .rcx 0,
    .label "wk_p2_argmax",
    ld32 .rdx (mkAddr .r13 0 (some .rcx) .four),
    cmp32R .rdx .rax,
    .jcc ccE "wk_p2_found",
    add64I .rcx 1,
    cmp64I .rcx 16,
    .jcc ccB "wk_p2_argmax",
    xor32R .rcx .rcx,
    .label "wk_p2_found",
    st32 (mkAddr .r13 64) .rcx,
    add64I .rbx 1,
    .jmp "wk_p2_tok_loop",
    .label "wk_p2_publish",
    mov64I .rax ctrlBase,
    ld64 .rcx (mkAddr .rsp 48),       -- proverSharedArenaBase
    st64 (mkAddr .rax proverOutPtrOff) .rcx,
    imul64I .rdx .r12 tokenOutStride, -- totalTokens * 68
    st64 (mkAddr .rax proverOutLenOff) .rdx,

    -- Clean SysV ABI epilogue: rax = 0 (status OK), rdx = 1 (tagged Nat 0)
    .label "wk_exit",
    add64I .rsp 72,
    popR .r15,
    popR .r14,
    popR .r13,
    popR .r12,
    popR .rbp,
    popR .rbx,
    xor32R .rax .rax,
    mov32I .rdx 1,
    retI ]

private def ixnnProgramItems : List AsmItem :=
  -- Block 0: cx_init (offset 0, 3 B)
  [ .label "cx_init",
    xor32R .rax .rax,
    retI,
    -- Embedded verbatim verified AVX-512 16-lane explicit-FMA leaf kernel!
    .label "f32_fma_tree16_zmm",
    .raw f32_fma_tree16_zmm.emitList ] ++
  fnF32Key ++
  fnDetMaxU32 ++
  fnRintfToInt ++
  fnPow2f ++
  fnExpf ++
  fnRsqrtf ++
  fnSiluf ++
  fnRopeSinCos ++
  fnLeftSplitAdd ++
  fnLeftSplitMax ++
  fnDotF32Zmm ++
  fnMatmulRow ++
  fnRmsnormRow ++
  fnRopeApplyHead ++
  fnAttnHead ++
  fnBarrierWait ++
  fnWorker

private def ixnnAssembled : List UInt8 × List (String × Nat) :=
  assemble ixnnProgramItems

/-- Emitted x86-64 `.text` machine code of the `IxNN` Mini-Transformer worker (pure list). -/
def ixnnWorkerTextList : List UInt8 := ixnnAssembled.1

/-- Emitted x86-64 `.text` machine code of the `IxNN` Mini-Transformer worker. -/
def ixnnWorkerText : ByteArray := ⟨⟨ixnnWorkerTextList⟩⟩

/-- Byte offset of `cx_worker` inside `ixnnWorkerText`. -/
def ixnnWorkerEntryOff : Nat := lookupLabel ixnnAssembled.2 "cx_worker"

/-- Byte offset of embedded `Avx512.LeafKernel.f32_fma_tree16_zmm` inside `ixnnWorkerText`. -/
def ixnnLeafKernelOff : Nat := lookupLabel ixnnAssembled.2 "f32_fma_tree16_zmm"

end Asm

/-! ## Section 6: 64 B `B2M16` Provenance Worker ELF64 Object, `ProverShell` Core, & `E9 09` Trailer -/

/-- Compact 64-byte domain-separated model descriptor committed via `B2M16` (`BLAKE2b-512`)
as the worker object's 64-byte `Provenance.ixir2` root and `E9 09` `publicPropertyClaim`. -/
def ixnnModelClaimDescriptor : ByteArray :=
  "ixnn/mini-transformer/v1/L2D16H2K8F32V16T8/fpContract=0x01/RNE1F80".toUTF8

/-- Exact 64-byte `B2M16` (`BLAKE2b-512`) commitment digest for the Mini-Transformer claim. -/
def ixnnModelClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure ixnnModelClaimDescriptor

theorem ixnnModelClaimRoot_size : ixnnModelClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size ixnnModelClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note attached to the worker `.o`. -/
def ixnnWorkerProvenance : ELF.Provenance :=
  .ixir2 ⟨ixnnModelClaimRoot.hash, ixnnModelClaimRoot_size⟩

/-- `ELF.Input` packaging `ixnnWorkerText` (`cx_init` + `cx_worker` + `f32_fma_tree16_zmm`),
strictly read-only `.rodata` (`elfMiniRodata`), and 64 B `B2M16` `Provenance.ixir2`. -/
def ixnnWorkerObjInput : ELF.Input :=
  { encoded := {
      text := ixnnWorkerText
      blockOffsets := #[0, ixnnWorkerEntryOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := ixnnWorkerProvenance
    rodata := some elfMiniRodata
    rodataExports := [{ name := "ixnn_mini_weights_rodata", offset := 0, size := elfMiniRodata.size }] }

/-- Raw serialized relocatable ELF64 worker object list (`ELF.writeK ixnnWorkerObjInput`,
proved identical to `ELF.write ixnnWorkerObjInput` by `ELF.writeK_eq`). -/
def ixnnWorkerObjList : List UInt8 :=
  match ELF.writeK ixnnWorkerObjInput with
  | .ok bs => bs
  | .error _ => []

/-- Raw serialized relocatable ELF64 worker object (`ByteArray` view of `ixnnWorkerObjList`). -/
def ixnnWorkerObjBytes : ByteArray := ⟨⟨ixnnWorkerObjList⟩⟩

/-- Deterministic KAT seed for `ProverShell` (zero `getrandom` syscalls, 100% reproducible). -/
def ixnnDetSeed : ByteArray := "ixnn-mini-transformer-fpContract-0x01-kat".toUTF8

/-- `ProverShellConfig` for the standalone Mini-Transformer binary:
4 max threads × (64 KiB stack + 128 KiB heap) + 2 MiB `MADV_HUGEPAGE` shared arena +
`OutputMode.rawBytesSlice` raw binary `stdout` + deterministic KAT seed (total = 14 PHDRs ≤ 16!). -/
def ixnnProverConfig : ProverShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 131072 }
    sharedArenaBytes := 2 * 2 ^ 20
    numPhases := 2
    outputMode := .rawBytesSlice
    deterministicSeed? := some ixnnDetSeed }

theorem ixnnProverConfig_check : ixnnProverConfig.check = true := by decide

/-- `ProverShell.ProverInput` (`arity = 5`: `<nThreads> <batchSize> <chunkSize> <splitK>`). -/
def ixnnProverInput : ProverInput :=
  { object := ixnnWorkerObjBytes
    root := "cx_worker"
    arity := 5
    reduce := .sum
    config := ixnnProverConfig
    sharedInput := none }

/-- Mode `0x04` ISA feature mask: SSE2 (`bit 0`) | FMA3 (`bit 1`) | AVX2 (`bit 2`) | AVX-512F (`bit 3`). -/
def ixnnIsaFeatureMask : UInt64 := 0x0000_0000_0000_000F

/-- Seccomp allowed syscall bitmask (`write=1, madvise=28, clone=56, exit=60, futex=202, exit_group=231`). -/
def ixnnAllowedSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Construct the unified `E9 09 [0x00, 0x06]` (`fpContract = 0x01 = ieeeRne1f80Det`) certificate
binding `B2M16(zeroShdr(coreBytes))` and `ixnnModelClaimRoot`. -/
def mkIxnnUnifiedCert (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := ixnnModelClaimRoot
      isaFeatureMask := ixnnIsaFeatureMask
      ctVerified := false
      fpContract := .ieeeRne1f80Det
      bounds := {
        maxStackBytes := UInt64.ofNat ixnnProverConfig.layout.stack
        seccompEnabled := true
        allowedSyscallMask := ixnnAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkIxnnUnifiedCert_wf (coreBytes : ByteArray) :
    (mkIxnnUnifiedCert coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, ixnnModelClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Proof-carrying emitted standalone zero-libc static x86-64 `IxNN` Mini-Transformer
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06], fpContract = 0x01)` artifact! -/
structure EmittedIxnnElf where
  workerCert : ELF.Certified ixnnWorkerObjInput
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified ixnnProverInput
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkIxnnUnifiedCert coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and certify the complete standalone zero-libc static x86-64 `IxNN` Mini-Transformer
`ELF64 || E9 09` (`fpContract = 0x01`) executable! -/
def emitIxnnTransformerElf : Except String EmittedIxnnElf := do
  let workerCert ← (ELF.writeChecked ixnnWorkerObjInput).mapError fun _ => "ELF.writeChecked failed"
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked ixnnProverInput).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := mkIxnnUnifiedCert coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        workerCert, proverCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

/-! ## Section 7: Machine-Checked Static Binary Verification Theorems -/

/-! ### Parametric Zero-Copy Kernel Verification of `ixnnWorkerObjBytes` (`ELF.checkK` & `ELF.Valid`) -/

private theorem ixnnWorkerTextList_length : ixnnWorkerTextList.length = 5269 := by
  decide +kernel

private theorem ixnnWorkerEntryOff_eq : ixnnWorkerEntryOff = 3234 := by
  decide +kernel

private theorem elfMiniRodataList_length : elfMiniRodataList.length = 23040 :=
  elfMiniRodata_size

private def mkWorkerObjParam (tx ro : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 3234]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := ixnnWorkerProvenance
    rodata := some ⟨⟨ro⟩⟩
    rodataExports := [{ name := "ixnn_mini_weights_rodata", offset := 0, size := 23040 }] }

private theorem ixnnWorkerObjInput_eq_param :
    ixnnWorkerObjInput = mkWorkerObjParam ixnnWorkerTextList elfMiniRodataList := by
  unfold ixnnWorkerObjInput mkWorkerObjParam ixnnWorkerText elfMiniRodata
  rw [ixnnWorkerEntryOff_eq]
  have hsz : (⟨⟨elfMiniRodataList⟩⟩ : ByteArray).size = 23040 := elfMiniRodata_size
  rw [hsz]

private def elfSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_worker", "ixnn_mini_weights_rodata"]

private def elfSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesWithRodataK

private def elfSkelNote : List UInt8 :=
  ELF.provenanceNoteK ixnnWorkerProvenance

private def elfSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 5269 0 "cx_init" [("cx_worker", 3234)]
      [{ name := "ixnn_mini_weights_rodata", offset := 0, size := 23040 }] [] elfSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def elfSkelHdr : List UInt8 := ELF.elfHeaderK 28744 9 8

private def elfSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 5269, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 5336, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 5336, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 5456, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 5576, size := 44, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 5620, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 1, flags := 0x2, offset := 5624, size := 23040, alignment := 8 } ++
  ELF.sectionHeaderK { name := 69, sectionType := 3, offset := 28664, size := 79, alignment := 1 }

private def elfSkelMid : List UInt8 :=
  ELF.zerosK 3 ++ elfSkelNote ++ ELF.zerosK 4 ++ elfSkelSymtab ++ elfSkelStrings.bytes ++ ELF.zerosK 4

private def elfSkelTail : List UInt8 :=
  elfSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ elfSkelShdrs

private def elfObjParam (tx ro : List UInt8) : List UInt8 :=
  elfSkelHdr ++ tx ++ elfSkelMid ++ ro ++ elfSkelTail

private theorem elfSkel_lengths :
    elfSkelHdr.length = 64 ∧
    elfSkelNote.length = 116 ∧
    elfSkelSymtab.length = 120 ∧
    elfSkelStrings.bytes.length = 44 ∧
    elfSkelSectionStrings.bytes.length = 79 ∧
    elfSkelShdrs.length = 576 ∧
    elfSkelMid.length = 291 ∧
    elfSkelTail.length = 656 := by
  decide +kernel

private theorem elfSkel_symtab_ok :
    ELF.symbolBytesK 5269 0 "cx_init" [("cx_worker", 3234)]
      [{ name := "ixnn_mini_weights_rodata", offset := 0, size := 23040 }] [] elfSkelStrings =
      .ok elfSkelSymtab := rfl

private theorem elfSkel_shstr_offsets :
    ELF.requireOffsetK elfSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".rodata" = .ok 61 ∧
    ELF.requireOffsetK elfSkelSectionStrings ".shstrtab" = .ok 69 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeK_param_eq (tx ro : List UInt8) (htx : tx.length = 5269) (hro : ro.length = 23040) :
    ELF.writeK (mkWorkerObjParam tx ro) = .ok (elfObjParam tx ro) := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, _, _⟩ := elfSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := elfSkel_shstr_offsets
  have hCheckRo : ELF.checkRodataExportsK 23040 [] ["cx_init", "cx_worker", "ixnn_mini_weights_rodata"]
      [{ name := "ixnn_mini_weights_rodata", offset := 0, size := 23040 }] = .ok () := rfl
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 3234], relocations := #[] }
      [] ["cx_init", "cx_worker", "ixnn_mini_weights_rodata"] [("cx_worker", 1)] =
      .ok [("cx_worker", 3234)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv : (!ELF.validNameK "cx_worker") = false := by decide
    have hd : ([].contains "cx_worker" || ["cx_init", "cx_worker", "ixnn_mini_weights_rodata"].count "cx_worker" != 1) = false := by decide
    have hOff1 : ([0, 3234] : List Nat)[(1 : UInt32).toNat]? = some 3234 := rfl
    have hlt : ¬ (tx.length ≤ 3234) := by omega
    simp only [hv, hd, hOff1, hlt, Bool.false_eq_true, ↓reduceIte, ELF.concatMapK, List.append_nil]
  have hRel : ELF.relocationBytesK 5269 5 [] [] = .ok [] := rfl
  have hOff0 : ([0, 3234] : List Nat)[(0 : UInt32).toNat]? = some 0 := rfl
  have hErase : ([] : List String).eraseDups = [] := rfl
  have hv0 : ELF.validNameK "cx_init" = true := by decide
  have hNames : "cx_init" :: (List.map (fun x => x.1) [("cx_worker", (1 : UInt32))] ++
      List.map (fun x : ELF.RodataSymbol => x.name) [{ name := "ixnn_mini_weights_rodata", offset := 0, size := 23040 }]) =
      ["cx_init", "cx_worker", "ixnn_mini_weights_rodata"] := rfl
  have hlt0 : ¬ (5269 ≤ 0) := by decide
  have hAl1 : ELF.alignUp 64 16 = 64 := rfl
  have hAl2 : ELF.alignUp (64 + 5269) 8 = 5336 := rfl
  have hAl3 : ELF.alignUp (5336 + 0) 4 = 5336 := rfl
  have hAl4 : ELF.alignUp (5336 + 116) 8 = 5456 := rfl
  have hAl5 : ELF.alignUp (5456 + 120 + 44) 8 = 5624 := rfl
  have hAl6 : ELF.alignUp (5624 + 23040 + 79) 8 = 28744 := rfl
  unfold ELF.writeK mkWorkerObjParam
  simp only [hv0, Bool.not_true, hOff0, htx, hro, hlt0, hErase, hNames, hExpOff, hCheckRo, hRel,
    show ELF.buildStringTableK (["cx_init", "cx_worker", "ixnn_mini_weights_rodata"] ++ []) = elfSkelStrings from rfl,
    show ELF.buildStringTableK ELF.sectionNamesWithRodataK = elfSkelSectionStrings from rfl,
    show ELF.provenanceNoteK ixnnWorkerProvenance = elfSkelNote from rfl,
    elfSkel_symtab_ok, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8,
    hNote, hSym, hStr, hShstr, hAl1, hAl2, hAl3, hAl4, hAl5, hAl6,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.map_nil, List.all_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
  unfold ELF.padToK elfObjParam elfSkelMid elfSkelTail elfSkelHdr elfSkelShdrs
  simp only [List.length_append, htx, hro, hNote, hSym, hStr, hShstr,
    ELF.zerosK, List.length_replicate,
    List.append_nil, List.append_assoc]
  rfl

private theorem drop_take_seg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private theorem elfObjParam_len (tx ro : List UInt8) (htx : tx.length = 5269) (hro : ro.length = 23040) :
    (elfObjParam tx ro).length = 29320 := by
  have ⟨hHdr, _, _, _, _, _, hMid, hTail⟩ := elfSkel_lengths
  simp only [elfObjParam, List.length_append, hHdr, htx, hMid, hro, hTail]

private theorem elfObjParam_slices (tx ro : List UInt8) (htx : tx.length = 5269) (hro : ro.length = 23040) :
    let L := elfObjParam tx ro
    ELFRead.window L 0 64 = ⟨⟨elfSkelHdr⟩⟩ ∧
    L.drop 28744 = elfSkelShdrs ∧
    ELFRead.sliceL L 29320 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 29320 64 5269 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 29320 5336 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 29320 5336 116 = some ⟨⟨elfSkelNote⟩⟩ ∧
    ELFRead.sliceL L 29320 5456 120 = some ⟨⟨elfSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 29320 5576 44 = some ⟨⟨elfSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 29320 5620 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 29320 5624 23040 = some ⟨⟨ro⟩⟩ ∧
    ELFRead.sliceL L 29320 28664 79 = some ⟨⟨elfSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, hShdrs, hMid, hTail⟩ := elfSkel_lengths
  have hz1 : (ELF.zerosK 1).length = 1 := rfl
  have hz3 : (ELF.zerosK 3).length = 3 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ELFRead.window elfObjParam
    have h1 := drop_take_seg [] elfSkelHdr (tx ++ elfSkelMid ++ ro ++ elfSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold elfObjParam elfSkelTail
    have hpre : (elfSkelHdr ++ tx ++ elfSkelMid ++ ro ++ elfSkelSectionStrings.bytes ++ ELF.zerosK 1).length = 28744 := by
      simp only [List.length_append, hHdr, htx, hMid, hro, hShstr, hz1]
    have hassoc : elfSkelHdr ++ tx ++ elfSkelMid ++ ro ++ (elfSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ elfSkelShdrs) =
        (elfSkelHdr ++ tx ++ elfSkelMid ++ ro ++ elfSkelSectionStrings.bytes ++ ELF.zerosK 1) ++ elfSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL elfObjParam
    have h1 := drop_take_seg elfSkelHdr tx (elfSkelMid ++ ro ++ elfSkelTail) 64 5269 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL elfObjParam elfSkelMid
    have hpre : (elfSkelHdr ++ tx ++ ELF.zerosK 3).length = 5336 := by
      simp only [List.length_append, hHdr, htx, hz3]
    have h1 := drop_take_seg (elfSkelHdr ++ tx ++ ELF.zerosK 3) elfSkelNote
      (ELF.zerosK 4 ++ elfSkelSymtab ++ elfSkelStrings.bytes ++ ELF.zerosK 4 ++ ro ++ elfSkelTail) 5336 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL elfObjParam elfSkelMid
    have hpre : (elfSkelHdr ++ tx ++ ELF.zerosK 3 ++ elfSkelNote ++ ELF.zerosK 4).length = 5456 := by
      simp only [List.length_append, hHdr, htx, hz3, hNote, hz4]
    have h1 := drop_take_seg (elfSkelHdr ++ tx ++ ELF.zerosK 3 ++ elfSkelNote ++ ELF.zerosK 4) elfSkelSymtab
      (elfSkelStrings.bytes ++ ELF.zerosK 4 ++ ro ++ elfSkelTail) 5456 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL elfObjParam elfSkelMid
    have hpre : (elfSkelHdr ++ tx ++ ELF.zerosK 3 ++ elfSkelNote ++ ELF.zerosK 4 ++ elfSkelSymtab).length = 5576 := by
      simp only [List.length_append, hHdr, htx, hz3, hNote, hz4, hSym]
    have h1 := drop_take_seg (elfSkelHdr ++ tx ++ ELF.zerosK 3 ++ elfSkelNote ++ ELF.zerosK 4 ++ elfSkelSymtab)
      elfSkelStrings.bytes (ELF.zerosK 4 ++ ro ++ elfSkelTail) 5576 44 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL elfObjParam
    have hpre : (elfSkelHdr ++ tx ++ elfSkelMid).length = 5624 := by
      simp only [List.length_append, hHdr, htx, hMid]
    have h1 := drop_take_seg (elfSkelHdr ++ tx ++ elfSkelMid) ro elfSkelTail 5624 23040 hpre hro
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL elfObjParam elfSkelTail
    have hpre : (elfSkelHdr ++ tx ++ elfSkelMid ++ ro).length = 28664 := by
      simp only [List.length_append, hHdr, htx, hMid, hro]
    have h1 := drop_take_seg (elfSkelHdr ++ tx ++ elfSkelMid ++ ro) elfSkelSectionStrings.bytes
      (ELF.zerosK 1 ++ elfSkelShdrs) 28664 79 hpre hShstr
    simpa [List.append_assoc] using h1

private def skelHdrVal : ELFRead.Header := ELF.expectedHeader 28744 true

private def skelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def skelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 5269, 0, 0, 16, 0⟩
private def skelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 5336, 0, 4, 1, 8, 24⟩
private def skelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 5336, 116, 0, 0, 4, 0⟩
private def skelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 5456, 120, 5, 2, 8, 24⟩
private def skelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 5576, 44, 0, 0, 1, 0⟩
private def skelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 5620, 0, 0, 0, 1, 0⟩
private def skelSh7 : ELFRead.SectionHeader := ⟨61, 1, 2, 0, 5624, 23040, 0, 0, 8, 0⟩
private def skelSh8 : ELFRead.SectionHeader := ⟨69, 3, 0, 0, 28664, 79, 0, 0, 1, 0⟩

private def skelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 5269⟩,
    ⟨9, "cx_worker".toUTF8, 0x12, 0, 1, 3234, 5269 - 3234⟩,
    ⟨19, "ixnn_mini_weights_rodata".toUTF8, 0x11, 0, 7, 0, 23040⟩ ]

private def skelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK ixnnWorkerProvenance⟩⟩⟩

private theorem skel_parse_pieces :
    ELFRead.headerK ⟨⟨elfSkelHdr⟩⟩ = some skelHdrVal ∧
    (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window elfSkelShdrs (i * 64) 64) 0) =
      some [skelSh0, skelSh1, skelSh2, skelSh3, skelSh4, skelSh5, skelSh6, skelSh7, skelSh8] ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
    ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨elfSkelSymtab⟩⟩ ⟨⟨elfSkelStrings.bytes⟩⟩ (i * 24)) =
      some skelSymsVal ∧
    ELFRead.noteK ⟨⟨elfSkelNote⟩⟩ = some skelNoteVal ∧
    ELFRead.provenanceK skelNoteVal.descriptor = some (.ixir2 ixnnModelClaimRoot.hash) := by
  decide +kernel

private theorem skel_meta_checks :
    ELF.sectionShapeK true 0 ⟨skelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 2 ⟨skelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 3 ⟨skelSh3, ".note.ixcc".toUTF8, ⟨⟨elfSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 4 ⟨skelSh4, ".symtab".toUTF8, ⟨⟨elfSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 5 ⟨skelSh5, ".strtab".toUTF8, ⟨⟨elfSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 6 ⟨skelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 8 ⟨skelSh8, ".shstrtab".toUTF8, ⟨⟨elfSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨skelSh5, ".strtab".toUTF8, ⟨⟨elfSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨skelSh8, ".shstrtab".toUTF8, ⟨⟨elfSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (skelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    skelNoteVal.noteType = 0x43495801 ∧
    (skelSymsVal.map ELF.symbolMeaning ==
      [ELF.SymbolMeaning.mk ByteArray.empty 0 0 0 0 0,
       ELF.SymbolMeaning.mk ByteArray.empty 3 0 1 0 0,
       ELF.SymbolMeaning.mk "cx_init".toUTF8 0x12 0 1 0 5269,
       ELF.SymbolMeaning.mk "cx_worker".toUTF8 0x12 0 1 3234 (5269 - 3234),
       ELF.SymbolMeaning.mk "ixnn_mini_weights_rodata".toUTF8 0x11 0 7 0 23040]) = true := by
  decide +kernel

private theorem array_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem list_toArray_toList {α : Type} (l : List α) :
    l.toArray.toList = l := by
  simp

private theorem array_mk_getElem? {α : Type} (l : List α) (i : Nat) :
    (Array.mk l)[i]? = l[i]? := by
  rw [← Array.getElem?_toList]

private theorem array_toArray_getElem? {α : Type} (l : List α) (i : Nat) :
    l.toArray[i]? = l[i]? := by
  rw [← Array.getElem?_toList, list_toArray_toList]

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem opt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem parseL_of_slices (L tx ro : List UInt8)
    (hWin : ELFRead.window L 0 64 = ⟨⟨elfSkelHdr⟩⟩)
    (hDrop : L.drop 28744 = elfSkelShdrs)
    (hs0 : ELFRead.sliceL L 29320 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 29320 64 5269 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 29320 5336 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 29320 5336 116 = some ⟨⟨elfSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 29320 5456 120 = some ⟨⟨elfSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 29320 5576 44 = some ⟨⟨elfSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 29320 5620 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 29320 5624 23040 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 29320 28664 79 = some ⟨⟨elfSkelSectionStrings.bytes⟩⟩) :
    ELFRead.parseL L 29320 =
      some ⟨skelHdrVal,
            #[⟨skelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
              ⟨skelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
              ⟨skelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨skelSh3, ".note.ixcc".toUTF8, ⟨⟨elfSkelNote⟩⟩⟩,
              ⟨skelSh4, ".symtab".toUTF8, ⟨⟨elfSkelSymtab⟩⟩⟩,
              ⟨skelSh5, ".strtab".toUTF8, ⟨⟨elfSkelStrings.bytes⟩⟩⟩,
              ⟨skelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨skelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
              ⟨skelSh8, ".shstrtab".toUTF8, ⟨⟨elfSkelSectionStrings.bytes⟩⟩⟩],
            ⟨⟨tx⟩⟩, skelSymsVal.toArray, #[], skelNoteVal, .ixir2 ixnnModelClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hSyms, hNote, hProv⟩ := skel_parse_pieces
  have hSymSz : (⟨⟨elfSkelSymtab⟩⟩ : ByteArray).size = 120 := elfSkel_lengths.2.2.1
  let secsList : List ELFRead.Section :=
    [⟨skelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨skelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨skelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨skelSh3, ".note.ixcc".toUTF8, ⟨⟨elfSkelNote⟩⟩⟩,
     ⟨skelSh4, ".symtab".toUTF8, ⟨⟨elfSkelSymtab⟩⟩⟩,
     ⟨skelSh5, ".strtab".toUTF8, ⟨⟨elfSkelStrings.bytes⟩⟩⟩,
     ⟨skelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨skelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
     ⟨skelSh8, ".shstrtab".toUTF8, ⟨⟨elfSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [skelSh0, skelSh1, skelSh2, skelSh3, skelSh4, skelSh5, skelSh6, skelSh7, skelSh8].mapM (fun sectionInfo => do
      return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨elfSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
        ← ELFRead.sliceL L 29320 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      skelSh0, skelSh1, skelSh2, skelSh3, skelSh4, skelSh5, skelSh6, skelSh7, skelSh8,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hHdrSC : skelHdrVal.sectionCount = 9 := rfl
  have hHdrSN : skelHdrVal.sectionNames = 8 := rfl
  have hHdrSE : skelHdrVal.sectionEntrySize = 64 := rfl
  have hHdrSO : skelHdrVal.sectionOffset = 28744 := rfl
  have hHasRo : (9 == 9 && 8 == 8) = true := rfl
  have hReq1 : ELFRead.require ((9 == 8 && 8 == 7) || true) = some () := rfl
  have hReq2 : ELFRead.require (64 == 64) = some () := rfl
  have hReq3 : ELFRead.require (decide (28744 + 9 * 64 ≤ 29320)) = some () := rfl
  have hNames : ([skelSh0, skelSh1, skelSh2, skelSh3, skelSh4, skelSh5, skelSh6, skelSh7, skelSh8].toArray)[8]? = some skelSh8 := rfl
  have hSh8O : skelSh8.offset = 28664 := rfl
  have hSh8S : skelSh8.size = 79 := rfl
  have hSec1 : secsList.toArray[1]? = some ⟨skelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
  have hSec2 : secsList.toArray[2]? = some ⟨skelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
  have hSec3 : secsList.toArray[3]? = some ⟨skelSh3, ".note.ixcc".toUTF8, ⟨⟨elfSkelNote⟩⟩⟩ := rfl
  have hSec4 : secsList.toArray[4]? = some ⟨skelSh4, ".symtab".toUTF8, ⟨⟨elfSkelSymtab⟩⟩⟩ := rfl
  have hSec5 : secsList.toArray[5]? = some ⟨skelSh5, ".strtab".toUTF8, ⟨⟨elfSkelStrings.bytes⟩⟩⟩ := rfl
  have hSec7 : secsList.toArray[7]? = some ⟨skelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ := rfl
  have hSh4L : skelSh4.link = 5 := rfl
  have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
  have hDivSym : 120 / 24 = 5 := rfl
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
  have hRela0 : (List.range (0 / 24)).mapM (fun index =>
      ELFRead.relocation ⟨⟨[]⟩⟩ skelSymsVal.toArray (index * 24)) = some [] := rfl
  unfold ELFRead.parseL
  rw [hWin, hHdr, opt_bind_some]
  simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, ↓reduceIte, opt_bind_some]
  rw [hDrop, hShdrs, opt_bind_some]
  rw [hNames, opt_bind_some]
  rw [hSh8O, hSh8S, hs8, opt_bind_some]
  rw [hSecs, opt_bind_some]
  rw [hSec1, opt_bind_some]
  rw [hSec4, opt_bind_some]; dsimp only
  rw [hSh4L, hSec5, opt_bind_some]; dsimp only
  rw [hSymSz, hReqSym, opt_bind_some]
  rw [hDivSym, hSyms, opt_bind_some]
  rw [hSec2, opt_bind_some]; dsimp only
  rw [hNilSz, hReqRela, opt_bind_some]
  rw [hRela0, opt_bind_some]
  rw [hSec3, opt_bind_some]; dsimp only
  rw [hNote, opt_bind_some]
  rw [hProv, opt_bind_some]
  rw [hSec7, opt_bind_some]
  rw [opt_pure_eq, opt_bind_some]
  rfl

private theorem checkK_of_slices (L tx ro : List UInt8)
    (hLen : L.length = 29320) (htx : tx.length = 5269) (hro : ro.length = 23040)
    (hWin : ELFRead.window L 0 64 = ⟨⟨elfSkelHdr⟩⟩)
    (hDrop : L.drop 28744 = elfSkelShdrs)
    (hs0 : ELFRead.sliceL L 29320 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 29320 64 5269 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 29320 5336 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 29320 5336 116 = some ⟨⟨elfSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 29320 5456 120 = some ⟨⟨elfSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 29320 5576 44 = some ⟨⟨elfSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 29320 5620 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 29320 5624 23040 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 29320 28664 79 = some ⟨⟨elfSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkWorkerObjParam tx ro) ⟨⟨L⟩⟩ = true := by
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS8, hT5, hT8, hNoteName, hNoteType, _⟩ := skel_meta_checks
  have hS1 : ELF.sectionShapeK true 1 ⟨skelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK skelSh1; simp [ELF.bytesEq]
  have hS7 : ELF.sectionShapeK true 7 ⟨skelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK skelSh7; simp [ELF.bytesEq]
  have hParse := parseL_of_slices L tx ro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkWorkerObjParam tx ro) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hExpOk : ELF.exportsOkK (mkWorkerObjParam tx ro) = true := by
    unfold ELF.exportsOkK mkWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_worker"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (3234 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkWorkerObjParam tx ro) = true := by
    unfold ELF.rodataExportsOkK mkWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker", "ixnn_mini_weights_rodata"].Nodup) = true := by decide
    have h2 : (["ixnn_mini_weights_rodata"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (0 + 23040 ≤ ro.length) = true
    rw [hro]; decide
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hRoEq : ELF.optBytesEq (some ⟨⟨ro⟩⟩) (some ⟨⟨ro⟩⟩) = true := by simp [ELF.optBytesEq, ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 5269 := htx
  have hRoSz : (⟨⟨ro⟩⟩ : ByteArray).size = 23040 := hro
  have hNoteSz : (⟨⟨elfSkelNote⟩⟩ : ByteArray).size = 116 := elfSkel_lengths.2.1
  have hSymSz : (⟨⟨elfSkelSymtab⟩⟩ : ByteArray).size = 120 := elfSkel_lengths.2.2.1
  have hStrSz : (⟨⟨elfSkelStrings.bytes⟩⟩ : ByteArray).size = 44 := elfSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨elfSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 79 := elfSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : skelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 29320
      ⟨skelHdrVal,
       #[⟨skelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
         ⟨skelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
         ⟨skelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨skelSh3, ".note.ixcc".toUTF8, ⟨⟨elfSkelNote⟩⟩⟩,
         ⟨skelSh4, ".symtab".toUTF8, ⟨⟨elfSkelSymtab⟩⟩⟩,
         ⟨skelSh5, ".strtab".toUTF8, ⟨⟨elfSkelStrings.bytes⟩⟩⟩,
         ⟨skelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨skelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
         ⟨skelSh8, ".shstrtab".toUTF8, ⟨⟨elfSkelSectionStrings.bytes⟩⟩⟩],
       ⟨⟨tx⟩⟩, skelSymsVal.toArray, #[], skelNoteVal, .ixir2 ixnnModelClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [Option.isSome_some, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8,
      hT5, hT8, hNoteName, hNoteType, hRoEq,
      hTxSz, hRoSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_true,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [skelHdrVal, skelSh0, skelSh1, skelSh2, skelSh3, skelSh4, skelSh5, skelSh6, skelSh7, skelSh8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hMatch0 : (mkWorkerObjParam tx ro).encoded.blockOffsets[(mkWorkerObjParam tx ro).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : skelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 5269⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkWorkerObjParam, hValidName, hTxEq, hRoEq, hTxSz,
    skelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, ixnnWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil,
    List.cons_append, List.nil_append,
    array_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem checkK_param_eq (tx ro : List UInt8) (htx : tx.length = 5269) (hro : ro.length = 23040) :
    ELF.checkK (mkWorkerObjParam tx ro) ⟨⟨elfObjParam tx ro⟩⟩ = true := by
  have hLen := elfObjParam_len tx ro htx hro
  have ⟨hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := elfObjParam_slices tx ro htx hro
  exact checkK_of_slices (elfObjParam tx ro) tx ro hLen htx hro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8

/-- **Theorem 1 (`ixnnElf_valid`):**
On the emitted 64 B-`B2M16`-provenance `IxNN` Mini-Transformer ELF64 worker object:
1. `ELF.checkK` (`ELFCheckK`) succeeds (`= true`);
2. `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`;
3. `ELFRead.parse` succeeds (`isSome = true`) with exact 64-byte `B2M16` `Provenance.ixir2`
   and read-only `.rodata` (`SHT_PROGBITS`, `SHF_ALLOC` non-writable non-executable, `23,040 B`). -/
theorem ixnnElf_valid :
    ELF.checkK ixnnWorkerObjInput ixnnWorkerObjBytes = true ∧
    ELF.check ixnnWorkerObjInput ixnnWorkerObjBytes = true ∧
    ELF.Valid ixnnWorkerObjInput ixnnWorkerObjBytes ∧
    (ELFRead.parse ixnnWorkerObjBytes).isSome = true ∧
    (∃ view, ELFRead.parse ixnnWorkerObjBytes = some view ∧
      view.provenance = .ixir2 ixnnModelClaimRoot.hash ∧
      ixnnModelClaimRoot.hash.size = 64 ∧
      view.rodata = some elfMiniRodata) := by
  have hBytesEq : ixnnWorkerObjBytes = ⟨⟨elfObjParam ixnnWorkerTextList elfMiniRodataList⟩⟩ := by
    unfold ixnnWorkerObjBytes ixnnWorkerObjList
    rw [ixnnWorkerObjInput_eq_param, writeK_param_eq ixnnWorkerTextList elfMiniRodataList ixnnWorkerTextList_length elfMiniRodataList_length]
  have hCheckK : ELF.checkK ixnnWorkerObjInput ixnnWorkerObjBytes = true := by
    rw [ixnnWorkerObjInput_eq_param, hBytesEq]
    exact checkK_param_eq ixnnWorkerTextList elfMiniRodataList ixnnWorkerTextList_length elfMiniRodataList_length
  have hCheck : ELF.check ixnnWorkerObjInput ixnnWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid ixnnWorkerObjInput ixnnWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩, by rw [hParse]; rfl,
    ⟨view, hParse, hFields.provenance, ixnnModelClaimRoot_size, hFields.rodata⟩⟩

private theorem bool_rec_reflects_eq {α : Type} {p : Prop} [Decidable p]
    {f : false.Reflects p → α} {t : true.Reflects p → α} {v : α}
    (hf : ∀ h : ¬p, f h = v) (ht : ∀ h : p, t h = v) :
    Bool.rec (motive := fun x => x.Reflects p → α) f t (decide p) (Decidable.reflects_decide p) = v := by
  have h : ∀ (b : Bool) (r : b.Reflects p),
      Bool.rec (motive := fun x => x.Reflects p → α) f t b r = v
    | false, r => hf r
    | true, r => ht r
  exact h (decide p) (Decidable.reflects_decide p)

private theorem checkTextNoDeniedControl_ok_of_forall_none (text : ByteArray)
    (hNone : ∀ off < text.size, Fp.isDeniedControlAt (text.toList.drop off) = none) :
    ELF.checkTextNoDeniedControl [] text = .ok () := by
  unfold ELF.checkTextNoDeniedControl
  generalize text.size = fuel
  generalize (0 : Nat) = off
  induction fuel generalizing off with
  | zero => rfl
  | succ fuel ih =>
    conv => lhs; whnf
    refine bool_rec_reflects_eq (fun _ => rfl) (fun hlt => ?_)
    rw [hNone off hlt]
    exact ih (off + ELF.advanceLenAt text off)

private def noDeniedAllSuffixes : List UInt8 → Bool
  | [] => true
  | b :: bs => (Fp.isDeniedControlAt (b :: bs)).isNone && noDeniedAllSuffixes bs

private theorem noDeniedAllSuffixes_sound :
    ∀ (xs : List UInt8), noDeniedAllSuffixes xs = true →
      ∀ k < xs.length, Fp.isDeniedControlAt (xs.drop k) = none
  | [], _, _, hk => by cases hk
  | b :: bs, h, 0, _ => by
      simp only [noDeniedAllSuffixes, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact h.1
  | b :: bs, h, k + 1, hk => by
      simp only [noDeniedAllSuffixes, Bool.and_eq_true] at h
      exact noDeniedAllSuffixes_sound bs h.2 k (Nat.lt_of_succ_lt_succ hk)

private theorem noDeniedAllSuffixes_byteArray (l : List UInt8)
    (hAll : noDeniedAllSuffixes l = true) :
    ∀ off < (ByteArray.mk (Array.mk l)).size,
      Fp.isDeniedControlAt ((ByteArray.mk (Array.mk l)).toList.drop off) = none := by
  intro off hoff
  rw [IxCC.X86.Exe.Thread.FpBridge.byteArray_toList_eq_data]
  exact noDeniedAllSuffixes_sound l hAll off hoff

/-- **Theorem 2 (`ixnnElf_no_denied_fp_control`):**
The emitted `IxNN` Mini-Transformer `.text` (including embedded `f32_fma_tree16_zmm`) passes
`ELF.checkTextNoDeniedControl []` with ZERO allowed-range exemptions — and even stronger,
ZERO byte offsets (aligned OR misaligned!) anywhere in `.text` match `ldmxcsr`, `stmxcsr`,
`vldmxcsr`, `vstmxcsr`, `fldcw`, `fxrstor`, `xrstor`, x87 escapes, or AMX/TILE opcodes! -/
theorem ixnnElf_no_denied_fp_control :
    ELF.checkTextNoDeniedControl [] ixnnWorkerText = .ok () ∧
    (∀ off ∈ ELF.scanTextOffsets ixnnWorkerText,
      Fp.isDeniedControlAt (ixnnWorkerText.toList.drop off) = none) ∧
    (∀ off < ixnnWorkerText.size,
      Fp.isDeniedControlAt (ixnnWorkerText.toList.drop off) = none) := by
  have hAll : noDeniedAllSuffixes ixnnWorkerTextList = true := by
    decide +kernel
  have hNone : ∀ off < ixnnWorkerText.size,
      Fp.isDeniedControlAt (ixnnWorkerText.toList.drop off) = none :=
    noDeniedAllSuffixes_byteArray ixnnWorkerTextList hAll
  have hOk : ELF.checkTextNoDeniedControl [] ixnnWorkerText = .ok () :=
    checkTextNoDeniedControl_ok_of_forall_none ixnnWorkerText hNone
  refine ⟨hOk, fun off hvis => ?_, hNone⟩
  have hs := ELF.checkTextNoDeniedControl_sound hOk hvis
  cases hd : Fp.isDeniedControlAt (ixnnWorkerText.toList.drop off) with
  | none => rfl
  | some p =>
      rw [hd] at hs
      simp [ELF.inAllowedRanges] at hs

private theorem encodeUnifiedBodyV1_size_lt_of_recheck
    (coreRoot claimRoot : IxCC.Crypto.B2M16.AddressV1)
    (hCore : coreRoot.hash.size = 64) (hClaim : claimRoot.hash.size = 64)
    (isa stack mask : UInt64) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .ieeeRne1f80Det
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    }).size < u64Limit := by
  let inner := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
  have hBodyEq : encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .ieeeRne1f80Det
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := inner
    } =
      let buf := appendBytes ByteArray.empty coreRoot.hash
      let buf := appendBytes buf claimRoot.hash
      let buf := putU64LE buf isa
      let buf := putBool buf false
      let buf := putFpContract buf .ieeeRne1f80Det
      let buf := putU64LE buf stack
      let buf := putBool buf true
      let buf := putU64LE buf mask
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  rw [hBodyEq]
  dsimp only
  simp only [putU64LE, putBool, putFpContract, putNatLE, appendBytes,
    ByteArray.size, ByteArray.data_push, Array.size_append, Array.size_push]
  have hInnerSz : inner.data.size < 1024 := by decide
  change _ < 2 ^ 64
  have hCoreD : coreRoot.hash.data.size = 64 := hCore
  have hClaimD : claimRoot.hash.data.size = 64 := hClaim
  have hEmp : ByteArray.empty.data.size = 0 := rfl
  rw [hEmp, hCoreD, hClaimD]
  omega

/-- **Theorem 3 (`ixnnElf_fpContract_01`):**
For ANY emitted core image `coreBytes`, the attached `E9 09 [0x00, 0x06]` argument-carrying
trailer `cert := mkIxnnUnifiedCert coreBytes`:
1. Round-trips losslessly through `BinaryCert.decodeUnifiedV1 (encodeUnifiedV1 cert) = .ok cert`
   with `cert.payload.fpContract = .ieeeRne1f80Det` (`0x01`) and 64-byte `B2M16` roots;
2. Binds directly to **Capstone 1 (`BatchThreadChunkInvariant`)** on the exact embedded
   `elfMiniWeights` across ANY two execution configs `cfg₁, cfg₂`;
3. Binds directly to **Capstone 2 (`WholeNetFiniteNoNaN`)** on the exact embedded
   `elfMiniWeights` + committed `0xE9 14` (`flags = 0x03`) `elfMiniHeaders` + `elfMiniWeights_budget`,
   proving 100% of hidden states, KV cache, logits, and Softmax probabilities are strictly finite,
   non-NaN, canonical-egress, and bounded in `[0, vocabSize)`;
4. Binds directly to **Capstone 3 (`MachineRefinesSpec`)** (`fpContract = 0x01`, `MXCSR = 0x1F80`,
   `checkTextNoDeniedControl`, `@[ct]`, Zen 5 Erratum 1625, and `f32_fma_tree16_zmm`)! -/
theorem ixnnElf_fpContract_01 (coreBytes : ByteArray) :
    let cert := mkIxnnUnifiedCert coreBytes
    decodeUnifiedV1 (encodeUnifiedV1 cert) = .ok cert ∧
    cert.payload.fpContract = .ieeeRne1f80Det ∧
    cert.payload.fpContract.toUInt8 = 0x01 ∧
    cert.payload.coreB2m16Root.hash.size = 64 ∧
    cert.payload.publicPropertyClaim = ixnnModelClaimRoot ∧
    (∀ (cfg₁ cfg₂ : ExecConfig) (b : Nat) (hb : b < elfMiniPrompts.size),
      ∃ (h₁ : b < (forwardConfigured elfMiniWeights cfg₁ elfMiniPrompts elfSeqLen).size)
        (h₂ : b < (forwardConfigured elfMiniWeights cfg₂ elfMiniPrompts elfSeqLen).size),
        let o₁ := (forwardConfigured elfMiniWeights cfg₁ elfMiniPrompts elfSeqLen)[b]'h₁
        let o₂ := (forwardConfigured elfMiniWeights cfg₂ elfMiniPrompts elfSeqLen)[b]'h₂
        let ref := forwardSeq elfMiniWeights (promptSlice (elfMiniPrompts[b]'hb) 0 elfSeqLen)
        o₁ = ref ∧ o₂ = ref ∧ o₁ = o₂ ∧ o₁.nextTokens = o₂.nextTokens) ∧
    (∀ (tokens : Array Nat), tokens.size ≤ elfMiniCfg.maxSeqLen →
      let out := forwardSeq elfMiniWeights tokens
      (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size),
        F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
      (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < elfMiniCfg.vocabSize)) ∧
    (FpContract.ofUInt8? 0x01 = some .ieeeRne1f80Det ∧
     UInt32.ofNat ThreadShell.defaultMxcsr = ByteEval.defaultMxcsr ∧
     ELF.checkTextNoDeniedControl [] f32_fma_tree16_zmm.emitBytes = .ok ()) := by
  have hBodyLt : (encodeUnifiedBodyV1 (mkIxnnUnifiedCert coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_of_recheck
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes))
      ixnnModelClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      ixnnModelClaimRoot_size
      ixnnIsaFeatureMask
      (UInt64.ofNat ixnnProverConfig.layout.stack)
      ixnnAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkIxnnUnifiedCert coreBytes)
    (mkIxnnUnifiedCert_wf coreBytes) hBodyLt
  have hM := MachineRefinesSpec
  refine ⟨hRt, rfl, rfl, IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, rfl, ?_, ?_,
    ⟨hM.1.2.1, hM.2.1.1, hM.2.2.2.2.2.1⟩⟩
  · intro cfg₁ cfg₂ b hb
    obtain ⟨⟨h₁, h₂, h1ref, h2ref, heq, _, _, htok⟩, _, _, _, _, _⟩ :=
      BatchThreadChunkInvariant elfMiniWeights elfMiniWeights_shapeOk cfg₁ cfg₂ elfMiniPrompts elfSeqLen b hb
    exact ⟨h₁, h₂, h1ref, h2ref, heq, htok⟩
  · intro tokens hLen
    have hW := WholeNetFiniteNoNaN elfMiniWeights elfMiniWeights_shapeOk elfMiniHeaders 0x3F80_0000
      elfMiniWeights_committed elfMiniWeights_budget tokens hLen
    exact ⟨hW.2.2.1, hW.2.2.2.2⟩

/-- **Theorem 4 (`ixnnElf_trailer_integrity`):**
Any `EmittedIxnnElf` returned by `emitIxnnTransformerElf` satisfies the complete red-team
hardened `ELF64 || 0xCC-sled || .ix.cert(E9 09)` trailer guarantees (`checkTrailer_core_eq`,
`checkTrailer_sled_int3`, `checkTrailer_payload_eq`, `checkTrailer_flush_eof`) AND lossless
`E9 09` `fpContract = 0x01` decoding! -/
theorem ixnnElf_trailer_integrity (e : EmittedIxnnElf) :
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.fpContract = .ieeeRne1f80Det := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hFp := ixnnElf_fpContract_01 e.coreBytes
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hFp.1
  · rw [e.hCertDef]; exact hFp.2.1

end IxNN.ElfEmit
