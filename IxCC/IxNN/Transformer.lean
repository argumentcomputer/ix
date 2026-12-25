/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP
import IxNN.Tensor
import IxNN.Quant
import IxNN.MatMul
import IxNN.Elemwise
import IxNN.RMSNorm
import IxNN.Softmax
import IxNN.RoPE
import IxNN.Attention

/-!
# `IxNN.Transformer`: End-to-End Deterministic Llama/TinyLlama-Style Transformer
Pure-Lean (`Init` + `IxFP` + `IxNN`, zero Mathlib, zero `IxCC` imports) multi-layer
Llama/TinyLlama-style causal Transformer composing all 8 `IxNN` kernels:
Pre-norm `RMSNorm` → Q/K/V `MatMul` (`K_TILE = 16, C = 256`) → bounded-angle `RoPE`
→ `KV_BLOCK = 64` paged causal `Attention` (unaligned `cacheLen`, PagedAttention, Split-KV)
→ O-Proj `MatMul` → Residual add → Pre-FFN `RMSNorm` → SwiGLU FFN → Residual add
→ Final `RMSNorm` → LM Head `MatMul` → canonical greedy argmax & `Softmax`.
Includes canonical sequential reference (`forwardSeq`), parameterized execution
(`forwardFromPrefixCache`, `forwardConfigured`) sweeping `(B, prefillChunks, cacheLen,
pageSize, splitK, splitKV, nThreads, simdTier)`, and Track B quantized quire layers.
-/

set_option autoImplicit false

namespace IxNN

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Bridge

/-! ## Configuration, Weights, KV Cache & Output Structures -/

/-- SIMD vector width tier for `K_TILE = 16` chunk dot products (`1×zmm = 2×ymm = 4×v`). -/
inductive SimdTier where | zmm512 | ymm256 | xmm128
  deriving BEq, DecidableEq, Repr, Inhabited
/-- Parameterized inference execution configuration swept by `BatchThreadChunkInvariant`. -/
structure ExecConfig where
  batchSize : Nat := 1
  prefillChunks : List Nat := []
  cacheLen : Nat := 0
  pageSize : Nat := 64
  splitK : Nat := 1
  splitKV : Nat := 1
  nThreads : Nat := 1
  simdTier : SimdTier := .zmm512
  deriving BEq, DecidableEq, Repr, Inhabited
/-- Llama/TinyLlama-style Transformer architecture hyperparameters. -/
structure TransformerConfig where
  nLayers : Nat
  dModel : Nat
  nHeads : Nat
  nKvHeads : Nat
  headDim : Nat
  dFfn : Nat
  vocabSize : Nat
  maxSeqLen : Nat
  rmsEps : UInt32
  attnScale : UInt32
  ropeInvFreqs : Array UInt32
  deriving DecidableEq, Repr, Inhabited
/-- Full-precision (`F32`) weights for one Llama/TinyLlama decoder layer. -/
structure LayerWeights where
  attnNorm : Array UInt32
  wq : TensorF32
  wk : TensorF32
  wv : TensorF32
  wo : TensorF32
  ffnNorm : Array UInt32
  wGate : TensorF32
  wUp : TensorF32
  wDown : TensorF32
  deriving DecidableEq, Repr
/-- Complete multi-layer Transformer weights. -/
structure TransformerWeights where
  cfg : TransformerConfig
  tokEmbed : TensorF32
  layers : Array LayerWeights
  finalNorm : Array UInt32
  lmHead : TensorF32
  deriving DecidableEq, Repr
/-- Per-layer KV cache: `[nKvHeads][seqLen][headDim]`. -/
structure KvCacheLayer where
  k : Array (Array (Array UInt32))
  v : Array (Array (Array UInt32))
  deriving DecidableEq, Repr, Inhabited
abbrev KvCache := List KvCacheLayer
/-- Full deterministic forward output across a sequence of `T` positions. -/
structure ForwardOutput where
  hidden : Array (Array UInt32)
  logits : Array (Array UInt32)
  probs : Array (Array UInt32)
  nextTokens : Array Nat
  kvCache : KvCache
  deriving DecidableEq, Repr, Inhabited
def LayerShapeOk (cfg : TransformerConfig) (lw : LayerWeights) : Prop :=
  lw.attnNorm.size = cfg.dModel ∧ lw.wq.shape = Shape.mat (cfg.nHeads * cfg.headDim) cfg.dModel ∧
  lw.wk.shape = Shape.mat (cfg.nKvHeads * cfg.headDim) cfg.dModel ∧
  lw.wv.shape = Shape.mat (cfg.nKvHeads * cfg.headDim) cfg.dModel ∧
  lw.wo.shape = Shape.mat cfg.dModel (cfg.nHeads * cfg.headDim) ∧ lw.ffnNorm.size = cfg.dModel ∧
  lw.wGate.shape = Shape.mat cfg.dFfn cfg.dModel ∧ lw.wUp.shape = Shape.mat cfg.dFfn cfg.dModel ∧
  lw.wDown.shape = Shape.mat cfg.dModel cfg.dFfn
structure WeightsShapeOk (w : TransformerWeights) : Prop where
  hLayersSize : w.layers.size = w.cfg.nLayers
  hDModelPos  : 1 ≤ w.cfg.dModel
  hHeadsPos   : 1 ≤ w.cfg.nHeads
  hKvHeadsPos : 1 ≤ w.cfg.nKvHeads
  hHeadDimPos : 1 ≤ w.cfg.headDim
  hDModelEq   : w.cfg.dModel = w.cfg.nHeads * w.cfg.headDim
  hDFfnPos    : 1 ≤ w.cfg.dFfn
  hVocabPos   : 1 ≤ w.cfg.vocabSize
  hEmbed      : w.tokEmbed.shape = Shape.mat w.cfg.vocabSize w.cfg.dModel
  hFinalNorm  : w.finalNorm.size = w.cfg.dModel
  hLmHead     : w.lmHead.shape = Shape.mat w.cfg.vocabSize w.cfg.dModel
  hLayers     : ∀ lw ∈ w.layers.toList, LayerShapeOk w.cfg lw
/-! ## Compact Array, SIMD-Tier, Layout & Paging Primitives -/

private theorem getD_pos {α : Type} (a : Array α) (d : α) {i : Nat} (hi : i < a.size) :
    a.getD i d = a[i]'hi := by simp [Array.getD, hi]
private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) {i : Nat} (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by simp [Array.getD, hi]
private theorem flatIdx_lt {B C b t : Nat} (hb : b < B) (ht : t < C) : b * C + t < B * C := Shape.flatIndex2D_lt hb ht
private theorem fullKvFetch_append_left (a b : Array (Array UInt32)) {j : Nat} (hj : j < a.size) :
    Attention.fullKvFetch (a ++ b) j = Attention.fullKvFetch a j := by
  unfold Attention.fullKvFetch; rw [getD_pos (a ++ b) #[] (by rw [Array.size_append]; omega), getD_pos a #[] hj, Array.getElem_append_left hj]
private theorem fullKvFetch_append_right (a b : Array (Array UInt32)) {t : Nat} (ht : t < b.size) :
    Attention.fullKvFetch (a ++ b) (a.size + t) = b[t]'ht := by
  unfold Attention.fullKvFetch; rw [getD_pos (a ++ b) #[] (by rw [Array.size_append]; omega), Array.getElem_append_right (by omega)]; simp
private theorem fullKvFetch_push_lt (a : Array (Array UInt32)) (x : Array UInt32) {j : Nat} (hj : j < a.size) :
    Attention.fullKvFetch (a.push x) j = Attention.fullKvFetch a j := by
  unfold Attention.fullKvFetch; rw [getD_pos (a.push x) #[] (by rw [Array.size_push]; omega), getD_pos a #[] hj, Array.getElem_push_lt hj]
private theorem fullKvFetch_push_eq (a : Array (Array UInt32)) (x : Array UInt32) :
    Attention.fullKvFetch (a.push x) a.size = x := by
  unfold Attention.fullKvFetch; rw [getD_pos (a.push x) #[] (by rw [Array.size_push]; omega), Array.getElem_push_eq]
private theorem push_append_ofFn {α : Type} {n : Nat} (pref : Array α) (x : α)
    (f : Fin n → α) (g : Fin (n + 1) → α)
    (h0 : g ⟨0, Nat.zero_lt_succ _⟩ = x) (hs : ∀ i (hi : i < n), g ⟨i + 1, Nat.succ_lt_succ hi⟩ = f ⟨i, hi⟩) :
    pref.push x ++ Array.ofFn f = pref ++ Array.ofFn g := by
  apply Array.ext (by simp; omega); intro i hi1 _
  by_cases hlt : i < pref.size
  · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hlt, Array.getElem_append_left hlt]
  · by_cases heq : i = pref.size
    · subst heq; rw [Array.getElem_append_left (by simp), Array.getElem_push_eq, Array.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, Array.getElem_ofFn]; exact h0.symm
    · rw [Array.getElem_append_right (by simp; omega), Array.getElem_append_right (by omega)]
      simp only [Array.size_push, Array.getElem_ofFn]
      have hi2 : i - pref.size - 1 < n := by simp at hi1; omega
      have hidx : (⟨i - pref.size, by omega⟩ : Fin (n + 1)) = ⟨(i - pref.size - 1) + 1, Nat.succ_lt_succ hi2⟩ := by ext; dsimp only; omega
      rw [hidx, hs _ hi2]; apply congrArg f; ext; dsimp only; omega
theorem concatRowsF32_size_eq (rows : Array (Array UInt32)) (d : Nat)
    (h : ∀ i (hi : i < rows.size), (rows[i]'hi).size = d) : (Elemwise.concatRowsF32 rows).size = rows.size * d := by
  have haux : ∀ (ls : List (Array UInt32)) (acc : Array UInt32), (∀ r ∈ ls, r.size = d) → (ls.foldl (· ++ ·) acc).size = acc.size + ls.length * d := by
    intro ls; induction ls with
    | nil => intro acc _; simp
    | cons r rest ih =>
      intro acc hall; simp only [List.foldl_cons, List.length_cons]
      rw [ih (acc ++ r) (fun x hx => hall x (List.mem_cons_of_mem _ hx)), Array.size_append, hall r List.mem_cons_self, Nat.succ_mul]; omega
  unfold Elemwise.concatRowsF32
  rw [← Array.foldl_toList, haux rows.toList #[] (fun r hr => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr; exact h i (by simpa using hi))]; simp
@[inline] def chunkDotByTier (tier : SimdTier) (xChunk wChunk : Array UInt32) : UInt32 :=
  match tier with | .zmm512 => chunkDotF32 xChunk wChunk | .ymm256 => chunkDotF32_2xYmm xChunk wChunk | .xmm128 => chunkDotF32_4xV xChunk wChunk
theorem chunkDotByTier_eq (tier : SimdTier) (xChunk wChunk : Array UInt32) : chunkDotByTier tier xChunk wChunk = chunkDotF32 xChunk wChunk := by
  cases tier with | zmm512 => rfl | ymm256 => exact (chunkDotF32_eq_2xYmm xChunk wChunk).symm | xmm128 => exact (chunkDotF32_eq_4xV xChunk wChunk).symm
def dotF32Configured (tier : SimdTier) (splitK : Nat) (xRow wCol : Array UInt32) (K : Nat) : UInt32 :=
  let partials := (List.range (numChunks K)).map fun c =>
    chunkDotByTier tier (xRow.extract (c * CHUNK_SIZE) (c * CHUNK_SIZE + CHUNK_SIZE)) (wCol.extract (c * CHUNK_SIZE) (c * CHUNK_SIZE + CHUNK_SIZE))
  leftSplitFold add32v f32NegZero ((chunksOf (2 ^ splitBlockLog2 (Nat.log2 (max splitK 1)) (numChunks K)) partials).map (leftSplitFold add32v f32NegZero))
theorem dotF32Configured_eq_dotF32 (tier : SimdTier) (splitK : Nat) (xRow wCol : Array UInt32) (K : Nat) :
    dotF32Configured tier splitK xRow wCol K = dotF32 xRow wCol K := by
  unfold dotF32Configured dotF32 dotChunkPartialsF32
  have hPartEq : ((List.range (numChunks K)).map fun c => chunkDotByTier tier (xRow.extract (c * CHUNK_SIZE) (c * CHUNK_SIZE + CHUNK_SIZE))
      (wCol.extract (c * CHUNK_SIZE) (c * CHUNK_SIZE + CHUNK_SIZE))) = (List.range (numChunks K)).map (chunkPartialF32 xRow wCol) := by
    congr 1; funext c; exact chunkDotByTier_eq tier _ _
  rw [hPartEq]; exact leftSplit_powerOfTwo_splitK_eq_seq add32v f32NegZero _ _
def matmulF32BatchConfigured (tier : SimdTier) (splitK : Nat) (X W : TensorF32) (B N K : Nat) : TensorF32 :=
  Tensor.ofFn2D B N fun b n => dotF32Configured tier splitK (X.row K b) (W.row K n) K
theorem matmulF32BatchConfigured_row_eq (tier : SimdTier) (splitK : Nat) (X W : TensorF32) (B N K b : Nat) (hb : b < B) :
    (matmulF32BatchConfigured tier splitK X W B N K).row N b = matmulF32Row (X.row K b) W N K := by
  unfold matmulF32BatchConfigured matmulF32Row Tensor.row; rw [Tensor.batchRow_ofFn2D B N _ hb]
  congr 1; funext n; exact dotF32Configured_eq_dotF32 tier splitK (X.row K b) (W.row K n.val) K
def flatToTensor (flat : Array UInt32) (rows cols : Nat) : TensorF32 :=
  Tensor.ofFn2D rows cols fun r c => (Elemwise.extractRowF32 flat cols r).getD c f32PosZero
private theorem flatToTensor_row_eq (flat : Array UInt32) (rows cols r : Nat) (hsz : flat.size = rows * cols) (hr : r < rows) :
    (flatToTensor flat rows cols).row cols r = Elemwise.extractRowF32 flat cols r := by
  unfold flatToTensor Tensor.row; rw [Tensor.batchRow_ofFn2D rows cols _ hr]
  apply Array.ext (by simp [Elemwise.extractRowF32_size hsz hr])
  intro c _ hc2; simp only [Array.getElem_ofFn]; exact getD_pos _ f32PosZero hc2
private theorem batchBinaryF32_size (f : Array UInt32 → Array UInt32 → Array UInt32)
    (hfSz : ∀ a b, (f a b).size = min a.size b.size) (xs ys : Array UInt32) (B d : Nat) (hX : xs.size = B * d) (hY : ys.size = B * d) :
    (Elemwise.batchBinaryF32 f xs ys B d).size = B * d := by
  unfold Elemwise.batchBinaryF32
  let rows := Array.ofFn (n := B) fun b => f (Elemwise.extractRowF32 xs d b.val) (Elemwise.extractRowF32 ys d b.val)
  simpa [rows] using concatRowsF32_size_eq rows d (fun k hk => by
    have hk' : k < B := by simp [rows] at hk; exact hk
    simp only [rows, Array.getElem_ofFn, hfSz, Elemwise.extractRowF32_size hX hk', Elemwise.extractRowF32_size hY hk', Nat.min_self])
def batchRmsNormTensor (flatX weight : Array UInt32) (eps : UInt32) (B d : Nat) : TensorF32 :=
  flatToTensor (RMSNorm.rmsnormBatchF32 flatX weight eps B d) B d
private theorem batchRmsNormTensor_row_eq (flatX weight : Array UInt32) (eps : UInt32) (B d r : Nat)
    (hX : flatX.size = B * d) (hW : weight.size = d) (hr : r < B) :
    (batchRmsNormTensor flatX weight eps B d).row d r = RMSNorm.rmsnormRowF32 (Elemwise.extractRowF32 flatX d r) weight eps := by
  let rows := Array.ofFn (n := B) fun b => RMSNorm.rmsnormRowF32 (RMSNorm.extractRowF32 flatX d b.val) weight eps
  have hSz : (RMSNorm.rmsnormBatchF32 flatX weight eps B d).size = B * d := by
    simpa [RMSNorm.rmsnormBatchF32, RMSNorm.concatRowsF32, Elemwise.concatRowsF32, rows] using concatRowsF32_size_eq rows d (fun k hk => by
      have hk' : k < B := by simp [rows] at hk; exact hk
      simp only [rows, Array.getElem_ofFn, RMSNorm.rmsnormRowF32_size, RMSNorm.extractRowF32_size hX hk', hW, Nat.min_self])
  unfold batchRmsNormTensor; rw [flatToTensor_row_eq _ B d r hSz hr]
  exact (RMSNorm.rmsnorm_batch_invariant flatX weight eps B d r hX hW hr).2.1
def batchSwigluTensor (gates ups : Array UInt32) (B dFfn : Nat) : TensorF32 :=
  flatToTensor (Elemwise.swigluBatchF32 gates ups B dFfn) B dFfn
private theorem batchSwigluTensor_row_eq (gates ups : Array UInt32) (B dFfn r : Nat)
    (hG : gates.size = B * dFfn) (hU : ups.size = B * dFfn) (hr : r < B) :
    (batchSwigluTensor gates ups B dFfn).row dFfn r =
      Elemwise.swigluRowF32 (Elemwise.extractRowF32 gates dFfn r) (Elemwise.extractRowF32 ups dFfn r) := by
  have hSz : (Elemwise.swigluBatchF32 gates ups B dFfn).size = B * dFfn :=
    batchBinaryF32_size Elemwise.swigluRowF32 Elemwise.swigluRowF32_size gates ups B dFfn hG hU
  unfold batchSwigluTensor; rw [flatToTensor_row_eq _ B dFfn r hSz hr]
  exact (Elemwise.elemwise_binary_batch_invariant Elemwise.swigluRowF32 Elemwise.swigluRowF32_size gates ups B dFfn r hG hU hr).2
def splitHeads (vec : Array UInt32) (nH headDim : Nat) : Array (Array UInt32) :=
  Array.ofFn (n := nH) fun h => Elemwise.extractRowF32 vec headDim h.val
@[simp] theorem splitHeads_size (vec : Array UInt32) (nH headDim : Nat) : (splitHeads vec nH headDim).size = nH := by simp [splitHeads]
@[inline] def concatHeads (heads : Array (Array UInt32)) : Array UInt32 := Elemwise.concatRowsF32 heads
@[inline] def kvHeadOf (cfg : TransformerConfig) (h : Nat) : Nat := min (h / max (cfg.nHeads / max cfg.nKvHeads 1) 1) (cfg.nKvHeads - 1)
theorem kvHeadOf_lt (cfg : TransformerConfig) (hKv : 1 ≤ cfg.nKvHeads) (h : Nat) : kvHeadOf cfg h < cfg.nKvHeads := by unfold kvHeadOf; omega
def emptyKvCacheLayer (nKvHeads : Nat) : KvCacheLayer := ⟨Array.replicate nKvHeads #[], Array.replicate nKvHeads #[]⟩
def emptyKvCache (cfg : TransformerConfig) : KvCache := List.replicate cfg.nLayers (emptyKvCacheLayer cfg.nKvHeads)
def appendKvCacheLayer (cache : KvCacheLayer) (kHeads vHeads : Array (Array UInt32)) : KvCacheLayer :=
  ⟨Array.ofFn (n := cache.k.size) fun h => cache.k[h.val].push (kHeads.getD h.val #[]),
   Array.ofFn (n := cache.v.size) fun h => cache.v[h.val].push (vHeads.getD h.val #[])⟩
def concatKvCacheLayer (prefixCache : KvCacheLayer) (chunkK chunkV : Array (Array (Array UInt32))) : KvCacheLayer :=
  ⟨Array.ofFn (n := prefixCache.k.size) fun h => prefixCache.k[h.val] ++ chunkK.getD h.val #[],
   Array.ofFn (n := prefixCache.v.size) fun h => prefixCache.v[h.val] ++ chunkV.getD h.val #[]⟩
private theorem concatKvCacheLayer_getD (c : KvCacheLayer) (ck cv : Array (Array (Array UInt32)))
    {kvh : Nat} (hk : kvh < c.k.size) (hv : kvh < c.v.size) :
    (concatKvCacheLayer c ck cv).k.getD kvh #[] = c.k.getD kvh #[] ++ ck.getD kvh #[] ∧
    (concatKvCacheLayer c ck cv).v.getD kvh #[] = c.v.getD kvh #[] ++ cv.getD kvh #[] := by
  unfold concatKvCacheLayer; rw [getD_ofFn _ #[] hk, getD_ofFn _ #[] hv, getD_pos c.k #[] hk, getD_pos c.v #[] hv]; exact ⟨rfl, rfl⟩
def packIntoPages (pageSize : Nat) (seq : Array (Array UInt32)) : Array (Array (Array UInt32)) :=
  let ps := max pageSize 1
  Array.ofFn (n := (seq.size + ps - 1) / ps) fun p => seq.extract (p.val * ps) (min seq.size ((p.val + 1) * ps))
theorem pagedTableKvFetch_packIntoPages (pageSize : Nat) (seq : Array (Array UInt32)) (k : Nat) (hk : k < seq.size) :
    Attention.pagedTableKvFetch (max pageSize 1) (packIntoPages pageSize seq) k = Attention.fullKvFetch seq k := by
  let ps := max pageSize 1; have hpsPos : 0 < ps := by omega
  have hDivMod : k / ps * ps + k % ps = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k ps
  have hModLtPs : k % ps < ps := Nat.mod_lt k hpsPos
  have hPackSz : (packIntoPages pageSize seq).size = (seq.size + ps - 1) / ps := by simp [packIntoPages, ps]
  have hPageLt : k / ps < (packIntoPages pageSize seq).size := by rw [hPackSz]; exact (Nat.lt_div_iff_mul_lt hpsPos).mpr (by omega)
  have hPageEq : (packIntoPages pageSize seq)[k / ps]'hPageLt = seq.extract (k / ps * ps) (min seq.size ((k / ps + 1) * ps)) := by simp [packIntoPages, ps]
  have hModLt : k % ps < ((packIntoPages pageSize seq)[k / ps]'hPageLt).size := by rw [hPageEq, Array.size_extract, Nat.succ_mul]; omega
  unfold Attention.pagedTableKvFetch Attention.fullKvFetch
  rw [getD_pos (packIntoPages pageSize seq) #[] hPageLt, getD_pos _ #[] hModLt, getD_pos seq #[] hk]
  simp only [hPageEq, Array.getElem_extract, hDivMod]
@[inline] def pagedHybridKvFetch (pageSize : Nat) (prefixPages newPages : Array (Array (Array UInt32))) (cacheLen k : Nat) : Array UInt32 :=
  if k < cacheLen then Attention.pagedTableKvFetch (max pageSize 1) prefixPages k
  else Attention.pagedTableKvFetch (max pageSize 1) newPages (k - cacheLen)
theorem pagedHybridKvFetch_eq_full (pageSize : Nat) (prefixSeq newSeq fullSeq : Array (Array UInt32))
    (hApp : prefixSeq ++ newSeq = fullSeq) (k : Nat) (hk : k < fullSeq.size) :
    pagedHybridKvFetch pageSize (packIntoPages pageSize prefixSeq) (packIntoPages pageSize newSeq) prefixSeq.size k = Attention.fullKvFetch fullSeq k := by
  have hsz : prefixSeq.size + newSeq.size = fullSeq.size := by rw [← Array.size_append, hApp]
  unfold pagedHybridKvFetch
  by_cases hlt : k < prefixSeq.size
  · simp only [hlt, ↓reduceIte]; rw [pagedTableKvFetch_packIntoPages pageSize prefixSeq k hlt]; subst hApp; exact (fullKvFetch_append_left prefixSeq newSeq hlt).symm
  · simp only [hlt, ↓reduceIte]; have hk2 : k - prefixSeq.size < newSeq.size := by omega
    rw [pagedTableKvFetch_packIntoPages pageSize newSeq (k - prefixSeq.size) hk2]; subst hApp; unfold Attention.fullKvFetch
    rw [getD_pos newSeq #[] hk2, getD_pos (prefixSeq ++ newSeq) #[] hk, Array.getElem_append_right (by omega)]
def findFirstEqAux (a : Array UInt32) (target : UInt32) : Nat → Nat
  | 0 => 0
  | i + 1 => if a.getD (a.size - (i + 1)) 0 == target then a.size - (i + 1) else findFirstEqAux a target i
/-- Canonical greedy argmax using portable `detMaxF32` (`Softmax.softmaxMaxF32`) with lowest-index tie-break. -/
def greedyArgmaxF32 (logits : Array UInt32) : Nat :=
  if logits.size == 0 then 0 else findFirstEqAux logits (Softmax.softmaxMaxF32 logits) logits.size
theorem greedyArgmaxF32_lt (logits : Array UInt32) (hpos : 1 ≤ logits.size) : greedyArgmaxF32 logits < logits.size := by
  have haux : ∀ n, n ≤ logits.size → findFirstEqAux logits (Softmax.softmaxMaxF32 logits) n < logits.size := by
    intro n; induction n with
    | zero => intro _; unfold findFirstEqAux; omega
    | succ k ih =>
      intro hk; unfold findFirstEqAux; split
      · omega
      · exact ih (by omega)
  unfold greedyArgmaxF32
  have hnz : (logits.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact haux logits.size (Nat.le_refl _)
@[inline] def tokenEmbedding (w : TransformerWeights) (tok : Nat) : Array UInt32 :=
  w.tokEmbed.row w.cfg.dModel (if w.cfg.vocabSize == 0 then 0 else tok % w.cfg.vocabSize)
theorem tokenEmbedding_size (w : TransformerWeights) (hw : WeightsShapeOk w) (tok : Nat) : (tokenEmbedding w tok).size = w.cfg.dModel := by
  unfold tokenEmbedding
  have hnz : (w.cfg.vocabSize == 0) = false := beq_eq_false_iff_ne.mpr (by have := hw.hVocabPos; omega)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact w.tokEmbed.batchRow_size hw.hEmbed (Nat.mod_lt tok hw.hVocabPos)
/-! ## Canonical Sequential Reference Transformer (`forwardSeq`) -/

def tokenFfnSublayer (cfg : TransformerConfig) (lw : LayerWeights) (h1 : Array UInt32) : Array UInt32 :=
  let hNorm2 := RMSNorm.rmsnormRowF32 h1 lw.ffnNorm cfg.rmsEps
  Elemwise.addResidualF32 h1 (matmulF32Row (Elemwise.swigluRowF32 (matmulF32Row hNorm2 lw.wGate cfg.dFfn cfg.dModel)
    (matmulF32Row hNorm2 lw.wUp cfg.dFfn cfg.dModel)) lw.wDown cfg.dModel cfg.dFfn)
def tokenQHeads (cfg : TransformerConfig) (lw : LayerWeights) (h : Array UInt32) (pos : Nat) : Array (Array UInt32) :=
  RoPE.ropeApplyTokenHeadsF32 cfg.ropeInvFreqs pos
    (splitHeads (matmulF32Row (RMSNorm.rmsnormRowF32 h lw.attnNorm cfg.rmsEps) lw.wq (cfg.nHeads * cfg.headDim) cfg.dModel) cfg.nHeads cfg.headDim)
def tokenKHeads (cfg : TransformerConfig) (lw : LayerWeights) (h : Array UInt32) (pos : Nat) : Array (Array UInt32) :=
  RoPE.ropeApplyTokenHeadsF32 cfg.ropeInvFreqs pos
    (splitHeads (matmulF32Row (RMSNorm.rmsnormRowF32 h lw.attnNorm cfg.rmsEps) lw.wk (cfg.nKvHeads * cfg.headDim) cfg.dModel) cfg.nKvHeads cfg.headDim)
def tokenVHeads (cfg : TransformerConfig) (lw : LayerWeights) (h : Array UInt32) : Array (Array UInt32) :=
  splitHeads (matmulF32Row (RMSNorm.rmsnormRowF32 h lw.attnNorm cfg.rmsEps) lw.wv (cfg.nKvHeads * cfg.headDim) cfg.dModel) cfg.nKvHeads cfg.headDim
def tokenPostQkvWithKv (cfg : TransformerConfig) (lw : LayerWeights) (h : Array UInt32) (qHeads : Array (Array UInt32)) (kv : KvCacheLayer) (pos : Nat) : Array UInt32 :=
  let attnHeads := Array.ofFn (n := cfg.nHeads) fun hd =>
    Attention.attnTokenFull (kv.k.getD (kvHeadOf cfg hd.val) #[]) (kv.v.getD (kvHeadOf cfg hd.val) #[]) (qHeads.getD hd.val #[]) cfg.attnScale pos cfg.headDim
  tokenFfnSublayer cfg lw (Elemwise.addResidualF32 h (matmulF32Row (concatHeads attnHeads) lw.wo cfg.dModel (cfg.nHeads * cfg.headDim)))
def forwardTokenLayerSeq (cfg : TransformerConfig) (lw : LayerWeights) (h : Array UInt32) (cache : KvCacheLayer) (pos : Nat) : Array UInt32 × KvCacheLayer :=
  let cache' := appendKvCacheLayer cache (tokenKHeads cfg lw h pos) (tokenVHeads cfg lw h)
  (tokenPostQkvWithKv cfg lw h (tokenQHeads cfg lw h pos) cache' pos, cache')
def forwardLayerListSeq (cfg : TransformerConfig) (lw : LayerWeights) : Nat → List (Array UInt32) → KvCacheLayer → List (Array UInt32) × KvCacheLayer
  | _, [], cache => ([], cache)
  | pos, h :: rest, cache =>
    let (hOut, cache1) := forwardTokenLayerSeq cfg lw h cache pos
    let (restOut, cache2) := forwardLayerListSeq cfg lw (pos + 1) rest cache1
    (hOut :: restOut, cache2)
def forwardLayerSeqFrom (cfg : TransformerConfig) (lw : LayerWeights) (hs : Array (Array UInt32)) (cache : KvCacheLayer) (startPos : Nat) : Array (Array UInt32) × KvCacheLayer :=
  let p := forwardLayerListSeq cfg lw startPos hs.toList cache; (p.1.toArray, p.2)
def forwardLayersListSeq (cfg : TransformerConfig) (startPos : Nat) : List LayerWeights → Array (Array UInt32) → KvCache → Array (Array UInt32) × KvCache
  | [], hs, _ => (hs, [])
  | lw :: rest, hs, kvs =>
    let (hs1, c1) := forwardLayerSeqFrom cfg lw hs (kvs.headD (emptyKvCacheLayer cfg.nKvHeads)) startPos
    let (hsOut, csOut) := forwardLayersListSeq cfg startPos rest hs1 kvs.tail
    (hsOut, c1 :: csOut)
def finalizeHeadSeq (w : TransformerWeights) (hs : Array (Array UInt32)) (kv : KvCache) : ForwardOutput :=
  let logits := (hs.map fun h => RMSNorm.rmsnormRowF32 h w.finalNorm w.cfg.rmsEps).map fun h => matmulF32Row h w.lmHead w.cfg.vocabSize w.cfg.dModel
  ⟨hs, logits, logits.map Softmax.softmaxRowF32, logits.map greedyArgmaxF32, kv⟩
def forwardSeqFrom (w : TransformerWeights) (tokens : Array Nat) (prefixCache : KvCache) (startPos : Nat) : ForwardOutput :=
  let (finalHs, finalKv) := forwardLayersListSeq w.cfg startPos w.layers.toList (tokens.map (tokenEmbedding w)) prefixCache
  finalizeHeadSeq w finalHs finalKv
/-- **Canonical Sequential Reference Transformer (`forwardSeq`).** -/
def forwardSeq (w : TransformerWeights) (tokens : Array Nat) : ForwardOutput := forwardSeqFrom w tokens (emptyKvCache w.cfg) 0
/-! ## Prefix-Cache & Sequence Append Theorems -/

private theorem forwardLayerListSeq_size (cfg : TransformerConfig) (lw : LayerWeights) :
    ∀ (hs : List (Array UInt32)) (pos : Nat) (cache : KvCacheLayer),
      (forwardLayerListSeq cfg lw pos hs cache).1.length = hs.length ∧
      (forwardLayerListSeq cfg lw pos hs cache).2.k.size = cache.k.size ∧ (forwardLayerListSeq cfg lw pos hs cache).2.v.size = cache.v.size
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | h :: rest, pos, cache => by
    unfold forwardLayerListSeq; dsimp only
    have ih := forwardLayerListSeq_size cfg lw rest (pos + 1) (forwardTokenLayerSeq cfg lw h cache pos).2
    exact ⟨by simp [ih.1], by rw [ih.2.1]; simp [forwardTokenLayerSeq, appendKvCacheLayer], by rw [ih.2.2]; simp [forwardTokenLayerSeq, appendKvCacheLayer]⟩
theorem forwardLayerSeqFrom_size (cfg : TransformerConfig) (lw : LayerWeights) (hs : Array (Array UInt32)) (cache : KvCacheLayer) (startPos : Nat) :
    (forwardLayerSeqFrom cfg lw hs cache startPos).1.size = hs.size ∧
    (forwardLayerSeqFrom cfg lw hs cache startPos).2.k.size = cache.k.size ∧ (forwardLayerSeqFrom cfg lw hs cache startPos).2.v.size = cache.v.size := by
  have h := forwardLayerListSeq_size cfg lw hs.toList startPos cache; exact ⟨by simp [forwardLayerSeqFrom, h.1], h.2.1, h.2.2⟩
private theorem forwardLayerListSeq_append (cfg : TransformerConfig) (lw : LayerWeights) :
    ∀ (hs₁ hs₂ : List (Array UInt32)) (pos : Nat) (cache : KvCacheLayer),
      forwardLayerListSeq cfg lw pos (hs₁ ++ hs₂) cache =
        let p₁ := forwardLayerListSeq cfg lw pos hs₁ cache; let p₂ := forwardLayerListSeq cfg lw (pos + hs₁.length) hs₂ p₁.2
        (p₁.1 ++ p₂.1, p₂.2)
  | [], _, _, _ => by simp [forwardLayerListSeq]
  | h :: rest, hs₂, pos, cache => by
    simp only [List.cons_append, forwardLayerListSeq, List.length_cons]
    rw [forwardLayerListSeq_append cfg lw rest hs₂ (pos + 1), show pos + 1 + rest.length = pos + (rest.length + 1) by omega]
theorem forwardLayerSeqFrom_append (cfg : TransformerConfig) (lw : LayerWeights) (hs₁ hs₂ : Array (Array UInt32)) (cache : KvCacheLayer) (startPos : Nat) :
    forwardLayerSeqFrom cfg lw (hs₁ ++ hs₂) cache startPos =
      let p₁ := forwardLayerSeqFrom cfg lw hs₁ cache startPos; let p₂ := forwardLayerSeqFrom cfg lw hs₂ p₁.2 (startPos + hs₁.size)
      (p₁.1 ++ p₂.1, p₂.2) := by
  unfold forwardLayerSeqFrom; rw [Array.toList_append, forwardLayerListSeq_append, Array.length_toList]; simp
theorem forwardLayersListSeq_append (cfg : TransformerConfig) (startPos : Nat) :
    ∀ (ls : List LayerWeights) (hs₁ hs₂ : Array (Array UInt32)) (kvs : KvCache),
      forwardLayersListSeq cfg startPos ls (hs₁ ++ hs₂) kvs =
        let p₁ := forwardLayersListSeq cfg startPos ls hs₁ kvs; let p₂ := forwardLayersListSeq cfg (startPos + hs₁.size) ls hs₂ p₁.2
        (p₁.1 ++ p₂.1, p₂.2)
  | [], _, _, _ => rfl
  | lw :: rest, hs₁, hs₂, kvs => by
    simp only [forwardLayersListSeq, forwardLayerSeqFrom_append, (forwardLayerSeqFrom_size _ _ _ _ _).1, forwardLayersListSeq_append, List.headD_cons, List.tail_cons]
theorem forwardSeqFrom_append (w : TransformerWeights) (toks₁ toks₂ : Array Nat) (prefixCache : KvCache) (startPos : Nat) :
    forwardSeqFrom w (toks₁ ++ toks₂) prefixCache startPos =
      let o₁ := forwardSeqFrom w toks₁ prefixCache startPos; let o₂ := forwardSeqFrom w toks₂ o₁.kvCache (startPos + toks₁.size)
      ⟨o₁.hidden ++ o₂.hidden, o₁.logits ++ o₂.logits, o₁.probs ++ o₂.probs, o₁.nextTokens ++ o₂.nextTokens, o₂.kvCache⟩ := by
  unfold forwardSeqFrom finalizeHeadSeq
  rw [Array.map_append, forwardLayersListSeq_append w.cfg startPos w.layers.toList (toks₁.map (tokenEmbedding w)) (toks₂.map (tokenEmbedding w)) prefixCache]
  simp [Array.size_map, Array.map_append]
/-! ## Parameterized Batched / Chunked / Paged / Split-K / Split-KV / SIMD-Tiered Execution -/

def normalizeChunksAux : Nat → List Nat → List Nat
  | 0, _ => []
  | rem, [] => [rem]
  | rem, c :: rest => if c == 0 then normalizeChunksAux rem rest else if rem ≤ c then [rem] else c :: normalizeChunksAux (rem - c) rest
def normalizeChunks (rem : Nat) (chunks : List Nat) : List Nat := normalizeChunksAux rem chunks
theorem normalizeChunks_props : ∀ (chunks : List Nat) (rem : Nat), (normalizeChunks rem chunks).sum = rem ∧ ∀ c ∈ normalizeChunks rem chunks, 0 < c := by
  intro chunks; induction chunks with
  | nil => intro rem; cases rem <;> simp [normalizeChunks, normalizeChunksAux]
  | cons c rest ih =>
    intro rem; cases rem with
    | zero => simp [normalizeChunks, normalizeChunksAux]
    | succ r =>
      unfold normalizeChunks normalizeChunksAux
      by_cases hc0 : c == 0
      · simp only [hc0, ↓reduceIte]; exact ih (r + 1)
      · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
        have hcPos : 0 < c := Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp (by simpa using hc0))
        by_cases hle : r + 1 ≤ c
        · simp [hle]
        · simp only [hle, ↓reduceIte, List.sum_cons, List.mem_cons]
          have ⟨hS, hP⟩ := ih (r + 1 - c); unfold normalizeChunks at hS hP
          exact ⟨by omega, fun x hx => by rcases hx with rfl | hm; exact hcPos; exact hP x hm⟩
def flattenBatchChunks (batchHs : Array (Array (Array UInt32))) (chunkLen : Nat) : Array UInt32 :=
  Elemwise.concatRowsF32 (Array.ofFn (n := batchHs.size * chunkLen) fun idx => (batchHs.getD (idx.val / chunkLen) #[]).getD (idx.val % chunkLen) #[])
def batchRopeProj (invFreqs : Array UInt32) (positions : Array Nat) (projBatch : TensorF32) (nH headDim totalRows : Nat) : Array (Array (Array UInt32)) :=
  Array.ofFn (n := nH) fun hd => RoPE.ropeApplyBatchF32 invFreqs positions
    (Array.ofFn (n := totalRows) fun idx => (splitHeads (projBatch.row (nH * headDim) idx.val) nH headDim).getD hd.val #[])
def batchAttnForSeq (cfg : TransformerConfig) (execCfg : ExecConfig) (cache : KvCacheLayer)
    (qRope kRope : Array (Array (Array UInt32))) (vBatch : TensorF32) (startPos chunkLen b : Nat) : Array (Array UInt32) × KvCacheLayer :=
  let newK := Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := chunkLen) fun t => (kRope.getD kvh.val #[]).getD (b * chunkLen + t.val) #[]
  let newV := Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := chunkLen) fun t =>
    (splitHeads (vBatch.row (cfg.nKvHeads * cfg.headDim) (b * chunkLen + t.val)) cfg.nKvHeads cfg.headDim).getD kvh.val #[]
  let kPrefP := Array.ofFn (n := cfg.nKvHeads) fun kvh => packIntoPages execCfg.pageSize (cache.k.getD kvh.val #[])
  let vPrefP := Array.ofFn (n := cfg.nKvHeads) fun kvh => packIntoPages execCfg.pageSize (cache.v.getD kvh.val #[])
  let kNewP  := Array.ofFn (n := cfg.nKvHeads) fun kvh => packIntoPages execCfg.pageSize (newK.getD kvh.val #[])
  let vNewP  := Array.ofFn (n := cfg.nKvHeads) fun kvh => packIntoPages execCfg.pageSize (newV.getD kvh.val #[])
  let attnChunk := Array.ofFn (n := chunkLen) fun t => concatHeads (Array.ofFn (n := cfg.nHeads) fun hd =>
    let kvh := kvHeadOf cfg hd.val
    Attention.attnTokenSplitKVWithFetch execCfg.splitKV
      (pagedHybridKvFetch execCfg.pageSize (kPrefP.getD kvh #[]) (kNewP.getD kvh #[]) (cache.k.getD kvh #[]).size)
      (pagedHybridKvFetch execCfg.pageSize (vPrefP.getD kvh #[]) (vNewP.getD kvh #[]) (cache.v.getD kvh #[]).size)
      ((qRope.getD hd.val #[]).getD (b * chunkLen + t.val) #[]) cfg.attnScale (startPos + t.val) cfg.headDim)
  (attnChunk, concatKvCacheLayer cache newK newV)
def packBatchAttnTensor (seqKVAndAttn : Array (Array (Array UInt32) × KvCacheLayer)) (cfg : TransformerConfig) (chunkLen : Nat) : TensorF32 :=
  Tensor.ofFn2D (seqKVAndAttn.size * chunkLen) (cfg.nHeads * cfg.headDim) fun idx c =>
    ((seqKVAndAttn.getD (idx / chunkLen) (#[], emptyKvCacheLayer cfg.nKvHeads)).1.getD (idx % chunkLen) #[]).getD c f32PosZero
def batchFfnSublayer (cfg : TransformerConfig) (lw : LayerWeights) (execCfg : ExecConfig) (flatH1 : Array UInt32) (totalRows : Nat) : Array UInt32 :=
  let norm2T := batchRmsNormTensor flatH1 lw.ffnNorm cfg.rmsEps totalRows cfg.dModel
  let gateB  := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm2T lw.wGate totalRows cfg.dFfn cfg.dModel
  let upB    := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm2T lw.wUp totalRows cfg.dFfn cfg.dModel
  let downB  := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK (batchSwigluTensor gateB.data upB.data totalRows cfg.dFfn) lw.wDown totalRows cfg.dModel cfg.dFfn
  Elemwise.addResidualBatchF32 flatH1 downB.data totalRows cfg.dModel
def forwardChunkBatchLayerConfigured (cfg : TransformerConfig) (lw : LayerWeights) (execCfg : ExecConfig)
    (batchHs : Array (Array (Array UInt32))) (batchCaches : Array KvCacheLayer) (startPos chunkLen : Nat) : Array (Array (Array UInt32)) × Array KvCacheLayer :=
  let B := batchHs.size; let totalRows := B * chunkLen
  let flatX  := flattenBatchChunks batchHs chunkLen
  let norm1T := batchRmsNormTensor flatX lw.attnNorm cfg.rmsEps totalRows cfg.dModel
  let qBatch := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm1T lw.wq totalRows (cfg.nHeads * cfg.headDim) cfg.dModel
  let kBatch := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm1T lw.wk totalRows (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let vBatch := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm1T lw.wv totalRows (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let positions := Array.ofFn (n := totalRows) fun idx => startPos + (idx.val % chunkLen)
  let qRope := batchRopeProj cfg.ropeInvFreqs positions qBatch cfg.nHeads cfg.headDim totalRows
  let kRope := batchRopeProj cfg.ropeInvFreqs positions kBatch cfg.nKvHeads cfg.headDim totalRows
  let seqKVAndAttn := Array.ofFn (n := B) fun b =>
    batchAttnForSeq cfg execCfg (batchCaches.getD b.val (emptyKvCacheLayer cfg.nKvHeads)) qRope kRope vBatch startPos chunkLen b.val
  let oBatch  := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK (packBatchAttnTensor seqKVAndAttn cfg chunkLen) lw.wo totalRows cfg.dModel (cfg.nHeads * cfg.headDim)
  let flatOut := batchFfnSublayer cfg lw execCfg (Elemwise.addResidualBatchF32 flatX oBatch.data totalRows cfg.dModel) totalRows
  (Array.ofFn (n := B) fun b => Array.ofFn (n := chunkLen) fun t => Elemwise.extractRowF32 flatOut cfg.dModel (b.val * chunkLen + t.val), seqKVAndAttn.map (·.2))
def forwardChunkBatchLayersConfigured (cfg : TransformerConfig) (execCfg : ExecConfig) (startPos chunkLen : Nat) :
    List LayerWeights → Array (Array (Array UInt32)) → Array KvCache → Array (Array (Array UInt32)) × Array KvCache
  | [], batchHs, batchKvs => (batchHs, Array.replicate batchKvs.size [])
  | lw :: rest, batchHs, batchKvs =>
    let (batchHs1, layerOut) := forwardChunkBatchLayerConfigured cfg lw execCfg batchHs (batchKvs.map fun kv => kv.headD (emptyKvCacheLayer cfg.nKvHeads)) startPos chunkLen
    let (batchHsOut, tailKvs) := forwardChunkBatchLayersConfigured cfg execCfg startPos chunkLen rest batchHs1 (batchKvs.map List.tail)
    (batchHsOut, Array.ofFn (n := batchKvs.size) fun b => layerOut.getD b.val (emptyKvCacheLayer cfg.nKvHeads) :: tailKvs.getD b.val [])
def finalizeHeadBatchConfigured (w : TransformerWeights) (execCfg : ExecConfig)
    (batchHs : Array (Array (Array UInt32))) (batchKvs : Array KvCache) (chunkLen : Nat) : Array ForwardOutput :=
  let B := batchHs.size; let totalRows := B * chunkLen
  let logitsB := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK
    (batchRmsNormTensor (flattenBatchChunks batchHs chunkLen) w.finalNorm w.cfg.rmsEps totalRows w.cfg.dModel) w.lmHead totalRows w.cfg.vocabSize w.cfg.dModel
  let flatProbs := Softmax.softmaxBatchF32 logitsB.data totalRows w.cfg.vocabSize
  Array.ofFn (n := B) fun b =>
    let lsB := Array.ofFn (n := chunkLen) fun t => logitsB.row w.cfg.vocabSize (b.val * chunkLen + t.val)
    ⟨Array.ofFn (n := chunkLen) fun t => (batchHs[b.val]).getD t.val #[], lsB,
     Array.ofFn (n := chunkLen) fun t => Elemwise.extractRowF32 flatProbs w.cfg.vocabSize (b.val * chunkLen + t.val),
     lsB.map greedyArgmaxF32, batchKvs.getD b.val (emptyKvCache w.cfg)⟩
def forwardChunksBatchAux (w : TransformerWeights) (execCfg : ExecConfig) (prompts : Array (Array Nat)) :
    Nat → List Nat → Array ForwardOutput → Array ForwardOutput
  | _, [], acc => acc
  | offset, c :: rest, acc =>
    let batchHs := Array.ofFn (n := prompts.size) fun b => Array.ofFn (n := c) fun t => tokenEmbedding w ((prompts[b.val]).getD (offset + t.val) 0)
    let (outHs, outKvs) := forwardChunkBatchLayersConfigured w.cfg execCfg offset c w.layers.toList batchHs (acc.map (·.kvCache))
    let chunkOuts := finalizeHeadBatchConfigured w execCfg outHs outKvs c
    let acc' : Array ForwardOutput := Array.ofFn (n := acc.size) fun b =>
      let prev := acc[b.val]; let cur := chunkOuts.getD b.val ⟨#[], #[], #[], #[], prev.kvCache⟩
      ⟨prev.hidden ++ cur.hidden, prev.logits ++ cur.logits, prev.probs ++ cur.probs, prev.nextTokens ++ cur.nextTokens, cur.kvCache⟩
    forwardChunksBatchAux w execCfg prompts (offset + c) rest acc'
def forwardFromPrefixCache (w : TransformerWeights) (execCfg : ExecConfig)
    (prompts : Array (Array Nat)) (prefixKvs : Array KvCache) (cacheLen totalLen : Nat) : Array ForwardOutput :=
  let initAcc : Array ForwardOutput := Array.ofFn (n := prompts.size) fun b => ⟨#[], #[], #[], #[], prefixKvs.getD b.val (emptyKvCache w.cfg)⟩
  forwardChunksBatchAux w execCfg prompts cacheLen (normalizeChunks (totalLen - cacheLen) execCfg.prefillChunks) initAcc
/-- **Full Parameterized Execution (`forwardConfigured`):**
sweeps `(batchSize, prefillChunks, cacheLen, pageSize, splitK, splitKV, nThreads, simdTier)`. -/
def forwardConfigured (w : TransformerWeights) (execCfg : ExecConfig) (prompts : Array (Array Nat)) (totalLen : Nat) : Array ForwardOutput :=
  let c0 := min execCfg.cacheLen totalLen
  let chunks := (if c0 == 0 then [] else [c0]) ++ normalizeChunks (totalLen - c0) execCfg.prefillChunks
  let initAcc : Array ForwardOutput := Array.ofFn (n := prompts.size) fun _ => ⟨#[], #[], #[], #[], emptyKvCache w.cfg⟩
  forwardChunksBatchAux w execCfg prompts 0 chunks initAcc
/-! ## Modular Bit-Exact Equivalence Proofs (`forwardConfigured_eq_forwardSeq`) -/

structure KvCacheLayerValid (cfg : TransformerConfig) (lc : KvCacheLayer) (seqLen : Nat) : Prop where
  hkSz  : lc.k.size = cfg.nKvHeads
  hvSz  : lc.v.size = cfg.nKvHeads
  hkLen : ∀ kvh (hk : kvh < lc.k.size), (lc.k[kvh]'hk).size = seqLen
  hvLen : ∀ kvh (hk : kvh < lc.v.size), (lc.v[kvh]'hk).size = seqLen
def KvCacheValid (cfg : TransformerConfig) (kv : KvCache) (nL seqLen : Nat) : Prop :=
  kv.length = nL ∧ ∀ lc ∈ kv, KvCacheLayerValid cfg lc seqLen
theorem emptyKvCache_valid (cfg : TransformerConfig) : KvCacheValid cfg (emptyKvCache cfg) cfg.nLayers 0 := by
  refine ⟨by simp [emptyKvCache], fun lc hlc => ?_⟩
  rw [emptyKvCache, List.mem_replicate] at hlc; rw [hlc.2]
  exact ⟨by simp [emptyKvCacheLayer], by simp [emptyKvCacheLayer], fun _ _ => by simp [emptyKvCacheLayer], fun _ _ => by simp [emptyKvCacheLayer]⟩
private theorem kvCacheLayer_ext {a b : KvCacheLayer} (hk : a.k = b.k) (hv : a.v = b.v) : a = b := by
  cases a; cases b; dsimp only at hk hv; subst hk; subst hv; rfl
private theorem attnHeadOut_size (fetchK fetchV : Nat → Array UInt32) (q : Array UInt32) (scale : UInt32) (pos headDim : Nat) :
    (Attention.attnTokenWithFetch fetchK fetchV q scale pos headDim).size = headDim := by
  unfold Attention.attnTokenWithFetch Attention.finalizeAttnStats Attention.reduceAttnBlocksLeftSplit; rw [Array.size_map]
  have haux : ∀ (fuel : Nat) (xs : List Attention.AttnBlockStats), (∀ s ∈ xs, s.acc.size = headDim) →
      (Attention.leftSplitReduce Attention.combineSoftmaxPair (Attention.emptyAttnBlockStats headDim) fuel xs).acc.size = headDim := by
    intro fuel; induction fuel with
    | zero => intro xs hxs; cases xs with | nil => simp [Attention.leftSplitReduce, Attention.emptyAttnBlockStats] | cons x r => cases r <;> exact hxs x List.mem_cons_self
    | succ f ihf => intro xs hxs; cases xs with
      | nil => simp [Attention.leftSplitReduce, Attention.emptyAttnBlockStats]
      | cons x r => cases r with
        | nil => exact hxs x List.mem_cons_self
        | cons y r' => simp only [Attention.leftSplitReduce, Attention.combineSoftmaxPair, Array.size_ofFn]; exact ihf _ (fun s hs => hxs s (List.mem_of_mem_take hs))
  apply haux; intro s hs; rw [Array.mem_toList_iff] at hs; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hs
  simp [Attention.buildCausalBlockStats, Attention.computeAttnBlockStats]
private theorem flattenBatchChunks_props (batchHs : Array (Array (Array UInt32))) (chunkLen d : Nat) (hcPos : 0 < chunkLen)
    (hDims : ∀ b (hb : b < batchHs.size), (batchHs[b]'hb).size = chunkLen ∧ ∀ t (ht : t < (batchHs[b]'hb).size), ((batchHs[b]'hb)[t]'ht).size = d) :
    (flattenBatchChunks batchHs chunkLen).size = (batchHs.size * chunkLen) * d ∧
    ∀ b (hb : b < batchHs.size) t (ht : t < chunkLen),
      Elemwise.extractRowF32 (flattenBatchChunks batchHs chunkLen) d (b * chunkLen + t) = (batchHs[b]'hb)[t]'(by rw [(hDims b hb).1]; exact ht) := by
  let rows := Array.ofFn (n := batchHs.size * chunkLen) fun idx => (batchHs.getD (idx.val / chunkLen) #[]).getD (idx.val % chunkLen) #[]
  have hRowSz : ∀ idx (hidx : idx < rows.size), (rows[idx]'hidx).size = d := by
    intro idx hidx; simp only [rows, Array.size_ofFn] at hidx
    have hdiv : idx / chunkLen < batchHs.size := (Nat.div_lt_iff_lt_mul hcPos).mpr (by simpa [Nat.mul_comm] using hidx)
    simp only [rows, Array.getElem_ofFn]; rw [getD_pos batchHs #[] hdiv, getD_pos (batchHs[idx / chunkLen]'hdiv) #[] (by rw [(hDims _ hdiv).1]; exact Nat.mod_lt idx hcPos)]
    exact (hDims _ hdiv).2 _ _
  refine ⟨by simpa [flattenBatchChunks, rows] using concatRowsF32_size_eq rows d hRowSz, fun b hb t ht => ?_⟩
  have hr : b * chunkLen + t < rows.size := by simp only [rows, Array.size_ofFn]; exact flatIdx_lt hb ht
  change Elemwise.extractRowF32 (Elemwise.concatRowsF32 rows) d (b * chunkLen + t) = _
  rw [Elemwise.extractRowF32_concatRowsF32 rows d _ hRowSz hr]
  have hdiv : (b * chunkLen + t) / chunkLen = b := by rw [Nat.mul_comm b chunkLen, Nat.mul_add_div hcPos, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmod : (b * chunkLen + t) % chunkLen = t := by rw [Nat.mul_comm b chunkLen, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  simp only [rows, Array.getElem_ofFn, hdiv, hmod]; rw [getD_pos batchHs #[] hb, getD_pos (batchHs[b]'hb) #[] (by rw [(hDims b hb).1]; exact ht)]
private theorem batchRopeProj_at (invFreqs : Array UInt32) (positions : Array Nat) (projBatch : TensorF32) (nH headDim totalRows r hd pos : Nat)
    (hPosSz : positions.size = totalRows) (hr : r < totalRows) (hhd : hd < nH) (hPosAt : positions[r]'(by omega) = pos) :
    ((batchRopeProj invFreqs positions projBatch nH headDim totalRows).getD hd #[]).getD r #[] =
      (RoPE.ropeApplyTokenHeadsF32 invFreqs pos (splitHeads (projBatch.row (nH * headDim) r) nH headDim)).getD hd #[] := by
  unfold batchRopeProj; rw [getD_ofFn _ #[] hhd]
  let inp := Array.ofFn (n := totalRows) fun idx => (splitHeads (projBatch.row (nH * headDim) idx.val) nH headDim).getD hd #[]
  have hSz : (RoPE.ropeApplyBatchF32 invFreqs positions inp).size = totalRows := by rw [RoPE.ropeApplyBatchF32_size]; simp [inp]
  rw [getD_pos (RoPE.ropeApplyBatchF32 invFreqs positions inp) #[] (by omega)]
  have hElem : (RoPE.ropeApplyBatchF32 invFreqs positions inp)[r]'(by omega) =
      RoPE.ropeApplyHeadF32 invFreqs (positions.getD r 0) (inp.getD r #[]) := by
    unfold RoPE.ropeApplyBatchF32; simp only [Array.getElem_ofFn]; rw [getD_pos inp #[] (by simp [inp, hr])]
  rw [hElem, getD_pos positions 0 (by omega), hPosAt, getD_ofFn _ #[] hr]
  rw [getD_pos (RoPE.ropeApplyTokenHeadsF32 invFreqs pos _) #[] (by simp [RoPE.ropeApplyTokenHeadsF32, hhd])]
  simp only [RoPE.ropeApplyTokenHeadsF32, Array.getElem_map]; congr 1; exact getD_pos _ #[] (by simp [hhd])
private theorem packBatchAttnTensor_row_eq (seqKVAndAttn : Array (Array (Array UInt32) × KvCacheLayer))
    (cfg : TransformerConfig) (chunkLen b t : Nat) (hb : b < seqKVAndAttn.size) (ht : t < chunkLen)
    (hChunkSz : (seqKVAndAttn[b]'hb).1.size = chunkLen) (hRowSz : ((seqKVAndAttn[b]'hb).1[t]'(by omega)).size = cfg.nHeads * cfg.headDim) :
    (packBatchAttnTensor seqKVAndAttn cfg chunkLen).row (cfg.nHeads * cfg.headDim) (b * chunkLen + t) = (seqKVAndAttn[b]'hb).1[t]'(by omega) := by
  have hcPos : 0 < chunkLen := by omega
  have hdiv : (b * chunkLen + t) / chunkLen = b := by rw [Nat.mul_comm b chunkLen, Nat.mul_add_div hcPos, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmod : (b * chunkLen + t) % chunkLen = t := by rw [Nat.mul_comm b chunkLen, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  unfold packBatchAttnTensor Tensor.row; rw [Tensor.batchRow_ofFn2D _ _ _ (flatIdx_lt hb ht)]
  apply Array.ext (by simp [hRowSz]); intro c _ hc2; simp only [Array.getElem_ofFn, hdiv, hmod]
  rw [getD_pos seqKVAndAttn _ hb, getD_pos (seqKVAndAttn[b]'hb).1 #[] (by omega)]; exact getD_pos _ f32PosZero hc2
private theorem batchFfnSublayer_row_eq (cfg : TransformerConfig) (lw : LayerWeights) (execCfg : ExecConfig)
    (flatH1 : Array UInt32) (totalRows r : Nat) (hFfnNorm : lw.ffnNorm.size = cfg.dModel) (hH1Sz : flatH1.size = totalRows * cfg.dModel) (hr : r < totalRows) :
    Elemwise.extractRowF32 (batchFfnSublayer cfg lw execCfg flatH1 totalRows) cfg.dModel r = tokenFfnSublayer cfg lw (Elemwise.extractRowF32 flatH1 cfg.dModel r) := by
  unfold batchFfnSublayer tokenFfnSublayer Elemwise.addResidualBatchF32; dsimp only
  let norm2T := batchRmsNormTensor flatH1 lw.ffnNorm cfg.rmsEps totalRows cfg.dModel
  let gateB  := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm2T lw.wGate totalRows cfg.dFfn cfg.dModel
  let upB    := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm2T lw.wUp totalRows cfg.dFfn cfg.dModel
  let swigT  := batchSwigluTensor gateB.data upB.data totalRows cfg.dFfn
  let downB  := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK swigT lw.wDown totalRows cfg.dModel cfg.dFfn
  have hGSz : gateB.data.size = totalRows * cfg.dFfn := by simp [gateB, matmulF32BatchConfigured, Tensor.ofFn2D, arrayOfFn2D_size]
  have hUSz : upB.data.size = totalRows * cfg.dFfn := by simp [upB, matmulF32BatchConfigured, Tensor.ofFn2D, arrayOfFn2D_size]
  have hDSz : downB.data.size = totalRows * cfg.dModel := by simp [downB, matmulF32BatchConfigured, Tensor.ofFn2D, arrayOfFn2D_size]
  have hN2 := batchRmsNormTensor_row_eq flatH1 lw.ffnNorm cfg.rmsEps totalRows cfg.dModel r hH1Sz hFfnNorm hr
  have hG : Elemwise.extractRowF32 gateB.data cfg.dFfn r = matmulF32Row (norm2T.row cfg.dModel r) lw.wGate cfg.dFfn cfg.dModel := by
    simpa [Tensor.row, Tensor.batchRow, extractRow, Elemwise.extractRowF32] using matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK norm2T lw.wGate totalRows cfg.dFfn cfg.dModel r hr
  have hU : Elemwise.extractRowF32 upB.data cfg.dFfn r = matmulF32Row (norm2T.row cfg.dModel r) lw.wUp cfg.dFfn cfg.dModel := by
    simpa [Tensor.row, Tensor.batchRow, extractRow, Elemwise.extractRowF32] using matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK norm2T lw.wUp totalRows cfg.dFfn cfg.dModel r hr
  have hSw := batchSwigluTensor_row_eq gateB.data upB.data totalRows cfg.dFfn r hGSz hUSz hr
  have hD : Elemwise.extractRowF32 downB.data cfg.dModel r = matmulF32Row (swigT.row cfg.dFfn r) lw.wDown cfg.dModel cfg.dFfn := by
    simpa [Tensor.row, Tensor.batchRow, extractRow, Elemwise.extractRowF32] using matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK swigT lw.wDown totalRows cfg.dModel cfg.dFfn r hr
  rw [(Elemwise.elemwise_binary_batch_invariant Elemwise.addResidualF32 Elemwise.addResidualF32_size flatH1 downB.data totalRows cfg.dModel r hH1Sz hDSz hr).2, hD, hSw, hG, hU, hN2]
private theorem appendKvCacheLayer_valid (cfg : TransformerConfig) (cache : KvCacheLayer) (kH vH : Array (Array UInt32)) (pos : Nat) (hC : KvCacheLayerValid cfg cache pos) :
    KvCacheLayerValid cfg (appendKvCacheLayer cache kH vH) (pos + 1) :=
  ⟨by simp [appendKvCacheLayer, hC.hkSz], by simp [appendKvCacheLayer, hC.hvSz],
   fun kvh hk => by have hk' : kvh < cache.k.size := by simp [appendKvCacheLayer] at hk; exact hk
                    simp [appendKvCacheLayer, hC.hkLen kvh hk'],
   fun kvh hk => by have hk' : kvh < cache.v.size := by simp [appendKvCacheLayer] at hk; exact hk
                    simp [appendKvCacheLayer, hC.hvLen kvh hk']⟩
private theorem forwardLayerListSeq_dims (cfg : TransformerConfig) (lw : LayerWeights) :
    ∀ (hs : List (Array UInt32)) (startPos : Nat) (cache : KvCacheLayer),
      (∀ h ∈ hs, h.size = cfg.dModel) → KvCacheLayerValid cfg cache startPos →
      let p := forwardLayerListSeq cfg lw startPos hs cache
      p.1.length = hs.length ∧ (∀ h ∈ p.1, h.size = cfg.dModel) ∧ KvCacheLayerValid cfg p.2 (startPos + hs.length)
  | [], _, _, _, hC => by dsimp only [forwardLayerListSeq]; exact ⟨rfl, (fun _ h => by cases h), by simpa using hC⟩
  | h :: rest, startPos, cache, hHs, hC => by
    dsimp only [forwardLayerListSeq]
    have hStepSz : (forwardTokenLayerSeq cfg lw h cache startPos).1.size = cfg.dModel := by
      simp [forwardTokenLayerSeq, tokenPostQkvWithKv, tokenFfnSublayer, Elemwise.addResidualF32_size, matmulF32Row, hHs h List.mem_cons_self]
    have ih := forwardLayerListSeq_dims cfg lw rest (startPos + 1) (forwardTokenLayerSeq cfg lw h cache startPos).2
      (fun x hx => hHs x (List.mem_cons_of_mem _ hx)) (appendKvCacheLayer_valid cfg cache _ _ startPos hC)
    refine ⟨by simp [ih.1], fun x hx => ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using ih.2.2⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hStepSz
    · exact ih.2.1 x hmem
private theorem forwardLayerSeqFrom_dims (cfg : TransformerConfig) (lw : LayerWeights) (hs : Array (Array UInt32)) (cache : KvCacheLayer) (startPos : Nat)
    (hHs : ∀ t (ht : t < hs.size), (hs[t]'ht).size = cfg.dModel) (hC : KvCacheLayerValid cfg cache startPos) :
    let p := forwardLayerSeqFrom cfg lw hs cache startPos
    p.1.size = hs.size ∧ (∀ t (ht : t < p.1.size), (p.1[t]'ht).size = cfg.dModel) ∧ KvCacheLayerValid cfg p.2 (startPos + hs.size) := by
  have h := forwardLayerListSeq_dims cfg lw hs.toList startPos cache
    (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; exact hHs i (by simpa using hi)) hC
  refine ⟨by simp [forwardLayerSeqFrom, h.1], fun t ht => ?_, by simpa [forwardLayerSeqFrom] using h.2.2⟩
  have hm := Array.getElem_mem ht; dsimp only [forwardLayerSeqFrom] at hm ⊢; exact h.2.1 _ (List.mem_toArray.mp hm)
private theorem forwardLayerListSeq_eq_fullKv (cfg : TransformerConfig) (lw : LayerWeights) (hKvPos : 1 ≤ cfg.nKvHeads) (fullC : KvCacheLayer) :
    ∀ (hs : List (Array UInt32)) (startPos : Nat) (cache : KvCacheLayer), KvCacheLayerValid cfg cache startPos →
      (∀ kvh, kvh < cfg.nKvHeads →
        (∀ j < startPos, Attention.fullKvFetch (cache.k.getD kvh #[]) j = Attention.fullKvFetch (fullC.k.getD kvh #[]) j ∧
          Attention.fullKvFetch (cache.v.getD kvh #[]) j = Attention.fullKvFetch (fullC.v.getD kvh #[]) j) ∧
        (∀ t (ht : t < hs.length), Attention.fullKvFetch (fullC.k.getD kvh #[]) (startPos + t) = (tokenKHeads cfg lw (hs[t]'ht) (startPos + t)).getD kvh #[] ∧
          Attention.fullKvFetch (fullC.v.getD kvh #[]) (startPos + t) = (tokenVHeads cfg lw (hs[t]'ht)).getD kvh #[])) →
      let seq := forwardLayerListSeq cfg lw startPos hs cache
      seq.2 = concatKvCacheLayer cache
        (Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := hs.length) fun t => (tokenKHeads cfg lw (hs[t.val]'t.isLt) (startPos + t.val)).getD kvh.val #[])
        (Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := hs.length) fun t => (tokenVHeads cfg lw (hs[t.val]'t.isLt)).getD kvh.val #[]) ∧
      ∀ t (ht : t < hs.length), seq.1[t]'(by rw [(forwardLayerListSeq_size cfg lw hs startPos cache).1]; exact ht) =
        tokenPostQkvWithKv cfg lw (hs[t]'ht) (tokenQHeads cfg lw (hs[t]'ht) (startPos + t)) fullC (startPos + t)
  | [], _, cache, hC, _ => by
    dsimp only [forwardLayerListSeq]; refine ⟨?_, fun _ ht => by cases ht⟩
    unfold concatKvCacheLayer; apply kvCacheLayer_ext
    · apply Array.ext (by simp); intro kvh hk1 _; have hk : kvh < cfg.nKvHeads := by rw [← hC.hkSz]; exact hk1
      simp only [Array.getElem_ofFn]; rw [getD_ofFn _ #[] hk]; simp
    · apply Array.ext (by simp); intro kvh hk1 _; have hk : kvh < cfg.nKvHeads := by rw [← hC.hvSz]; exact hk1
      simp only [Array.getElem_ofFn]; rw [getD_ofFn _ #[] hk]; simp
  | h :: rest, startPos, cache, hC, hAgr => by
    dsimp only [forwardLayerListSeq, forwardTokenLayerSeq]
    let kH0 := tokenKHeads cfg lw h startPos; let vH0 := tokenVHeads cfg lw h; let c1 := appendKvCacheLayer cache kH0 vH0
    have hC1 := appendKvCacheLayer_valid cfg cache kH0 vH0 startPos hC
    have hC1Agr : ∀ kvh (hk : kvh < cfg.nKvHeads) j, j < startPos + 1 →
        Attention.fullKvFetch (c1.k.getD kvh #[]) j = Attention.fullKvFetch (fullC.k.getD kvh #[]) j ∧
        Attention.fullKvFetch (c1.v.getD kvh #[]) j = Attention.fullKvFetch (fullC.v.getD kvh #[]) j := by
      intro kvh hk j hj
      have hkC : kvh < cache.k.size := by rw [hC.hkSz]; exact hk
      have hvC : kvh < cache.v.size := by rw [hC.hvSz]; exact hk
      have hK1 : c1.k.getD kvh #[] = (cache.k[kvh]'hkC).push (kH0.getD kvh #[]) := getD_ofFn _ #[] hkC
      have hV1 : c1.v.getD kvh #[] = (cache.v[kvh]'hvC).push (vH0.getD kvh #[]) := getD_ofFn _ #[] hvC
      rw [hK1, hV1]
      by_cases hlt : j < startPos
      · have ⟨h1, h2⟩ := (hAgr kvh hk).1 j hlt
        rw [getD_pos cache.k #[] hkC] at h1; rw [getD_pos cache.v #[] hvC] at h2
        rw [fullKvFetch_push_lt _ _ (by rw [hC.hkLen kvh hkC]; exact hlt), fullKvFetch_push_lt _ _ (by rw [hC.hvLen kvh hvC]; exact hlt)]; exact ⟨h1, h2⟩
      · have hjEq : j = startPos := by omega
        subst hjEq; have ⟨h0k, h0v⟩ := (hAgr kvh hk).2 0 (by simp); simp only [Nat.add_zero] at h0k h0v
        have hPk : Attention.fullKvFetch ((cache.k[kvh]'hkC).push (kH0.getD kvh #[])) j = kH0.getD kvh #[] := by
          rw [← hC.hkLen kvh hkC]; exact fullKvFetch_push_eq _ _
        have hPv : Attention.fullKvFetch ((cache.v[kvh]'hvC).push (vH0.getD kvh #[])) j = vH0.getD kvh #[] := by
          rw [← hC.hvLen kvh hvC]; exact fullKvFetch_push_eq _ _
        rw [hPk, hPv, h0k, h0v]; exact ⟨rfl, rfl⟩
    have ih := forwardLayerListSeq_eq_fullKv cfg lw hKvPos fullC rest (startPos + 1) c1 hC1 (fun kvh hk =>
      ⟨hC1Agr kvh hk, fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using (hAgr kvh hk).2 (t + 1) (Nat.succ_lt_succ ht)⟩)
    refine ⟨?_, fun t ht => ?_⟩
    · change (forwardLayerListSeq cfg lw (startPos + 1) rest c1).2 = _; rw [ih.1]; apply kvCacheLayer_ext
      · apply Array.ext (by simp [concatKvCacheLayer, c1, appendKvCacheLayer])
        intro kvh hk1 _; have hkC : kvh < cache.k.size := by simp [concatKvCacheLayer, c1, appendKvCacheLayer] at hk1; exact hk1
        have hk : kvh < cfg.nKvHeads := by rw [← hC.hkSz]; exact hkC
        simp only [concatKvCacheLayer, c1, appendKvCacheLayer, Array.getElem_ofFn]; rw [getD_ofFn _ #[] hk, getD_ofFn _ #[] hk]
        exact push_append_ofFn (cache.k[kvh]'hkC) (kH0.getD kvh #[]) _ _ (by simp [kH0]) (fun i hi => by simp [Nat.add_assoc, Nat.add_comm 1 i])
      · apply Array.ext (by simp [concatKvCacheLayer, c1, appendKvCacheLayer])
        intro kvh hk1 _; have hvC : kvh < cache.v.size := by simp [concatKvCacheLayer, c1, appendKvCacheLayer] at hk1; exact hk1
        have hk : kvh < cfg.nKvHeads := by rw [← hC.hvSz]; exact hvC
        simp only [concatKvCacheLayer, c1, appendKvCacheLayer, Array.getElem_ofFn]; rw [getD_ofFn _ #[] hk, getD_ofFn _ #[] hk]
        exact push_append_ofFn (cache.v[kvh]'hvC) (vH0.getD kvh #[]) _ _ (by simp [vH0]) (fun _ _ => rfl)
    · cases t with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]; unfold tokenPostQkvWithKv; dsimp only
        have hAh : (Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenFull (c1.k.getD (kvHeadOf cfg hd.val) #[])
            (c1.v.getD (kvHeadOf cfg hd.val) #[]) ((tokenQHeads cfg lw h startPos).getD hd.val #[]) cfg.attnScale startPos cfg.headDim) =
          (Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenFull (fullC.k.getD (kvHeadOf cfg hd.val) #[])
            (fullC.v.getD (kvHeadOf cfg hd.val) #[]) ((tokenQHeads cfg lw h startPos).getD hd.val #[]) cfg.attnScale startPos cfg.headDim) := by
          apply congrArg Array.ofFn; funext hd; apply Attention.attnTokenWithFetch_congr
          intro j hj; exact hC1Agr (kvHeadOf cfg hd.val) (kvHeadOf_lt cfg hKvPos hd.val) j (by omega)
        exact congrArg (fun ah => tokenFfnSublayer cfg lw (Elemwise.addResidualF32 h (matmulF32Row (concatHeads ah) lw.wo cfg.dModel (cfg.nHeads * cfg.headDim)))) hAh
      | succ t' =>
        simp only [List.getElem_cons_succ]
        change (forwardLayerListSeq cfg lw (startPos + 1) rest c1).1[t']'_ = _
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using ih.2 t' (Nat.lt_of_succ_lt_succ ht)
/-- **Core Chunk-Batch Layer Equivalence (`forwardChunkBatchLayerConfigured_eq_seq`).** -/
theorem forwardChunkBatchLayerConfigured_eq_seq (cfg : TransformerConfig) (lw : LayerWeights) (execCfg : ExecConfig)
    (batchHs : Array (Array (Array UInt32))) (batchCaches : Array KvCacheLayer) (startPos chunkLen : Nat) (hcPos : 0 < chunkLen)
    (hKvPos : 1 ≤ cfg.nKvHeads) (hLayer : LayerShapeOk cfg lw) (hCacheSz : batchCaches.size = batchHs.size)
    (hBatchDims : ∀ b (hb : b < batchHs.size), (batchHs[b]'hb).size = chunkLen ∧ ∀ t (ht : t < (batchHs[b]'hb).size), ((batchHs[b]'hb)[t]'ht).size = cfg.dModel)
    (hCacheDims : ∀ b (hb : b < batchCaches.size), KvCacheLayerValid cfg (batchCaches[b]'hb) startPos)
    (b : Nat) (hb : b < batchHs.size) :
    let res := forwardChunkBatchLayerConfigured cfg lw execCfg batchHs batchCaches startPos chunkLen
    let seq := forwardLayerSeqFrom cfg lw (batchHs[b]'hb) (batchCaches[b]'(by omega)) startPos
    (res.1[b]'(by simp [res, forwardChunkBatchLayerConfigured, hb]) = seq.1) ∧ (res.2[b]'(by simp [res, forwardChunkBatchLayerConfigured, hb]) = seq.2) := by
  let hsB := batchHs[b]'hb; have hHsBSz : hsB.size = chunkLen := (hBatchDims b hb).1
  let cacheB := batchCaches[b]'(by omega); have hCB := hCacheDims b (by omega)
  have ⟨hFlatSz, hFlatAt⟩ := flattenBatchChunks_props batchHs chunkLen cfg.dModel hcPos hBatchDims
  let newKB := Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := hsB.size) fun t => (tokenKHeads cfg lw (hsB[t.val]'t.isLt) (startPos + t.val)).getD kvh.val #[]
  let newVB := Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := hsB.size) fun t => (tokenVHeads cfg lw (hsB[t.val]'t.isLt)).getD kvh.val #[]
  let fullCB := concatKvCacheLayer cacheB newKB newVB
  have hAppKV : ∀ kvh (hk : kvh < cfg.nKvHeads), fullCB.k.getD kvh #[] = cacheB.k.getD kvh #[] ++ newKB.getD kvh #[] ∧
      fullCB.v.getD kvh #[] = cacheB.v.getD kvh #[] ++ newVB.getD kvh #[] := fun kvh hk =>
    concatKvCacheLayer_getD cacheB newKB newVB (by rw [hCB.hkSz]; exact hk) (by rw [hCB.hvSz]; exact hk)
  have hSeqFull := forwardLayerListSeq_eq_fullKv cfg lw hKvPos fullCB hsB.toList startPos cacheB hCB (fun kvh hk => by
    have hkC : kvh < cacheB.k.size := by rw [hCB.hkSz]; exact hk
    have hvC : kvh < cacheB.v.size := by rw [hCB.hvSz]; exact hk
    have ⟨hAk, hAv⟩ := hAppKV kvh hk
    refine ⟨fun j hj => ?_, fun t ht => ?_⟩
    · rw [hAk, hAv, getD_pos cacheB.k #[] hkC, getD_pos cacheB.v #[] hvC]
      exact ⟨(fullKvFetch_append_left _ _ (by rw [hCB.hkLen kvh hkC]; exact hj)).symm, (fullKvFetch_append_left _ _ (by rw [hCB.hvLen kvh hvC]; exact hj)).symm⟩
    · have ht' : t < hsB.size := by simpa using ht
      rw [hAk, hAv, getD_pos cacheB.k #[] hkC, getD_pos cacheB.v #[] hvC, getD_ofFn _ #[] hk, getD_ofFn _ #[] hk]
      have h1 := fullKvFetch_append_right (cacheB.k[kvh]'hkC) (Array.ofFn fun t : Fin hsB.size => (tokenKHeads cfg lw (hsB[t.val]'t.isLt) (startPos + t.val)).getD kvh #[]) (by rw [Array.size_ofFn]; exact ht')
      have h2 := fullKvFetch_append_right (cacheB.v[kvh]'hvC) (Array.ofFn fun t : Fin hsB.size => (tokenVHeads cfg lw (hsB[t.val]'t.isLt)).getD kvh #[]) (by rw [Array.size_ofFn]; exact ht')
      rw [hCB.hkLen kvh hkC] at h1; rw [hCB.hvLen kvh hvC] at h2; simpa using And.intro h1 h2)
  dsimp only [forwardChunkBatchLayerConfigured]
  let B := batchHs.size; let totalRows := B * chunkLen; let flatX := flattenBatchChunks batchHs chunkLen
  let norm1T := batchRmsNormTensor flatX lw.attnNorm cfg.rmsEps totalRows cfg.dModel
  let qB := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm1T lw.wq totalRows (cfg.nHeads * cfg.headDim) cfg.dModel
  let kB := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm1T lw.wk totalRows (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let vB := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK norm1T lw.wv totalRows (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let positions := Array.ofFn (n := totalRows) fun idx => startPos + (idx.val % chunkLen)
  let qRope := batchRopeProj cfg.ropeInvFreqs positions qB cfg.nHeads cfg.headDim totalRows
  let kRope := batchRopeProj cfg.ropeInvFreqs positions kB cfg.nKvHeads cfg.headDim totalRows
  let seqKVAndAttn := Array.ofFn (n := B) fun b' => batchAttnForSeq cfg execCfg (batchCaches.getD b'.val (emptyKvCacheLayer cfg.nKvHeads)) qRope kRope vB startPos chunkLen b'.val
  have hSeqSz : b < seqKVAndAttn.size := by simp only [seqKVAndAttn, Array.size_ofFn]; exact hb
  have hN1Row : ∀ t (ht : t < chunkLen), norm1T.row cfg.dModel (b * chunkLen + t) = RMSNorm.rmsnormRowF32 (hsB[t]'(by omega)) lw.attnNorm cfg.rmsEps := fun t ht => by
    rw [batchRmsNormTensor_row_eq flatX lw.attnNorm cfg.rmsEps totalRows cfg.dModel _ hFlatSz hLayer.1 (flatIdx_lt hb ht), hFlatAt b hb t ht]
  have hPosAt : ∀ t (ht : t < chunkLen), positions[b * chunkLen + t]'(by simp only [positions, Array.size_ofFn]; exact flatIdx_lt hb ht) = startPos + t := fun t ht => by
    simp only [positions, Array.getElem_ofFn]; rw [Nat.mul_comm b chunkLen, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have hQRopeAt : ∀ t (ht : t < chunkLen) hd (hhd : hd < cfg.nHeads),
      (qRope.getD hd #[]).getD (b * chunkLen + t) #[] = (tokenQHeads cfg lw (hsB[t]'(by omega)) (startPos + t)).getD hd #[] := fun t ht hd hhd => by
    rw [batchRopeProj_at cfg.ropeInvFreqs positions qB cfg.nHeads cfg.headDim totalRows _ hd (startPos + t) (by simp [positions]) (flatIdx_lt hb ht) hhd (hPosAt t ht),
        matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK norm1T lw.wq _ _ _ _ (flatIdx_lt hb ht), hN1Row t ht]; rfl
  have hKRopeAt : ∀ t (ht : t < chunkLen) kvh (hkvh : kvh < cfg.nKvHeads),
      (kRope.getD kvh #[]).getD (b * chunkLen + t) #[] = (tokenKHeads cfg lw (hsB[t]'(by omega)) (startPos + t)).getD kvh #[] := fun t ht kvh hkvh => by
    rw [batchRopeProj_at cfg.ropeInvFreqs positions kB cfg.nKvHeads cfg.headDim totalRows _ kvh (startPos + t) (by simp [positions]) (flatIdx_lt hb ht) hkvh (hPosAt t ht),
        matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK norm1T lw.wk _ _ _ _ (flatIdx_lt hb ht), hN1Row t ht]; rfl
  have hBatchAttnB : seqKVAndAttn[b]'hSeqSz =
      (Array.ofFn (n := chunkLen) fun t => concatHeads (Array.ofFn (n := cfg.nHeads) fun hd =>
        Attention.attnTokenFull (fullCB.k.getD (kvHeadOf cfg hd.val) #[]) (fullCB.v.getD (kvHeadOf cfg hd.val) #[])
          ((tokenQHeads cfg lw (hsB[t.val]'(by omega)) (startPos + t.val)).getD hd.val #[]) cfg.attnScale (startPos + t.val) cfg.headDim), fullCB) := by
    simp only [seqKVAndAttn, Array.getElem_ofFn]; rw [getD_pos batchCaches _ (by omega)]; unfold batchAttnForSeq; dsimp only
    have hNK : (Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := chunkLen) fun t => (kRope.getD kvh.val #[]).getD (b * chunkLen + t.val) #[]) = newKB := by
      apply Array.ext (by simp [newKB]); intro kvh hk1 _; simp only [newKB, Array.getElem_ofFn]
      apply Array.ext (by simp [hHsBSz]); intro t ht1 _; simp only [Array.getElem_ofFn]; exact hKRopeAt t (by simp at ht1; exact ht1) kvh (by simp at hk1; exact hk1)
    have hNV : (Array.ofFn (n := cfg.nKvHeads) fun kvh => Array.ofFn (n := chunkLen) fun t =>
        (splitHeads (vB.row (cfg.nKvHeads * cfg.headDim) (b * chunkLen + t.val)) cfg.nKvHeads cfg.headDim).getD kvh.val #[]) = newVB := by
      apply Array.ext (by simp [newVB]); intro kvh hk1 _; simp only [newVB, Array.getElem_ofFn]
      apply Array.ext (by simp [hHsBSz]); intro t ht1 _; simp only [Array.getElem_ofFn]
      rw [matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK norm1T lw.wv _ _ _ _ (flatIdx_lt hb (by simp at ht1; exact ht1)), hN1Row t (by simp at ht1; exact ht1)]; rfl
    rw [hNK, hNV]; refine Prod.ext ?_ rfl
    apply congrArg Array.ofFn; funext t; apply congrArg concatHeads; apply congrArg Array.ofFn; funext hd
    let kvh := kvHeadOf cfg hd.val; have hkvh := kvHeadOf_lt cfg hKvPos hd.val
    rw [Attention.attnTokenSplitKVWithFetch_eq_seq, hQRopeAt t.val t.isLt hd.val hd.isLt]
    unfold Attention.attnTokenFull; apply Attention.attnTokenWithFetch_congr; intro k hk
    have ⟨hAk, hAv⟩ := hAppKV kvh hkvh
    have hFKLen : (fullCB.k.getD kvh #[]).size = startPos + chunkLen := by
      rw [hAk, Array.size_append, getD_pos cacheB.k #[] (by rw [hCB.hkSz]; exact hkvh), hCB.hkLen kvh (by rw [hCB.hkSz]; exact hkvh), getD_ofFn _ #[] hkvh]; simp [hHsBSz]
    have hFVLen : (fullCB.v.getD kvh #[]).size = startPos + chunkLen := by
      rw [hAv, Array.size_append, getD_pos cacheB.v #[] (by rw [hCB.hvSz]; exact hkvh), hCB.hvLen kvh (by rw [hCB.hvSz]; exact hkvh), getD_ofFn _ #[] hkvh]; simp [hHsBSz]
    rw [getD_ofFn (fun x : Fin cfg.nKvHeads => packIntoPages execCfg.pageSize (cacheB.k.getD x.val #[])) #[] hkvh,
        getD_ofFn (fun x : Fin cfg.nKvHeads => packIntoPages execCfg.pageSize (cacheB.v.getD x.val #[])) #[] hkvh,
        getD_ofFn (fun x : Fin cfg.nKvHeads => packIntoPages execCfg.pageSize (newKB.getD x.val #[])) #[] hkvh,
        getD_ofFn (fun x : Fin cfg.nKvHeads => packIntoPages execCfg.pageSize (newVB.getD x.val #[])) #[] hkvh]
    exact ⟨pagedHybridKvFetch_eq_full execCfg.pageSize _ _ _ hAk.symm k (by omega), pagedHybridKvFetch_eq_full execCfg.pageSize _ _ _ hAv.symm k (by omega)⟩
  refine ⟨?_, ?_⟩
  · simp only [Array.getElem_ofFn]
    apply Array.ext (by rw [Array.size_ofFn, (forwardLayerSeqFrom_size cfg lw hsB cacheB startPos).1, hHsBSz])
    intro t ht1 _; have ht : t < chunkLen := by simp at ht1; exact ht1
    have hr := flatIdx_lt hb ht; simp only [Array.getElem_ofFn]
    have hSeqT := hSeqFull.2 t (by simp [hHsBSz, ht])
    change Elemwise.extractRowF32 _ cfg.dModel (b * chunkLen + t) =
      (forwardLayerListSeq cfg lw startPos hsB.toList cacheB).1[t]'(by rw [(forwardLayerListSeq_size cfg lw hsB.toList startPos cacheB).1]; simp [hHsBSz, ht])
    rw [hSeqT]; unfold tokenPostQkvWithKv
    let attnT  := packBatchAttnTensor seqKVAndAttn cfg chunkLen
    let oBatch := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK attnT lw.wo totalRows cfg.dModel (cfg.nHeads * cfg.headDim)
    let flatH1 := Elemwise.addResidualBatchF32 flatX oBatch.data totalRows cfg.dModel
    have hOSz  : oBatch.data.size = totalRows * cfg.dModel := by simp [oBatch, matmulF32BatchConfigured, Tensor.ofFn2D, arrayOfFn2D_size]
    have hH1Sz : flatH1.size = totalRows * cfg.dModel := batchBinaryF32_size Elemwise.addResidualF32 Elemwise.addResidualF32_size flatX oBatch.data totalRows cfg.dModel hFlatSz hOSz
    have hAttnTRow : attnT.row (cfg.nHeads * cfg.headDim) (b * chunkLen + t) =
        concatHeads (Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenFull (fullCB.k.getD (kvHeadOf cfg hd.val) #[])
          (fullCB.v.getD (kvHeadOf cfg hd.val) #[]) ((tokenQHeads cfg lw (hsB[t]'(by omega)) (startPos + t)).getD hd.val #[]) cfg.attnScale (startPos + t) cfg.headDim) := by
      have hChSz : (seqKVAndAttn[b]'hSeqSz).1.size = chunkLen := by rw [hBatchAttnB]; simp
      have hRSz : ((seqKVAndAttn[b]'hSeqSz).1[t]'(by omega)).size = cfg.nHeads * cfg.headDim := by
        simp only [hBatchAttnB, Array.getElem_ofFn]
        let hdArr := Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenFull (fullCB.k.getD (kvHeadOf cfg hd.val) #[])
          (fullCB.v.getD (kvHeadOf cfg hd.val) #[]) ((tokenQHeads cfg lw (hsB[t]'(by omega)) (startPos + t)).getD hd.val #[]) cfg.attnScale (startPos + t) cfg.headDim
        have hS := concatRowsF32_size_eq hdArr cfg.headDim (fun hd _ => by simp only [hdArr, Array.getElem_ofFn]; exact attnHeadOut_size _ _ _ _ _ _)
        simpa [concatHeads, hdArr] using hS
      rw [packBatchAttnTensor_row_eq seqKVAndAttn cfg chunkLen b t hSeqSz ht hChSz hRSz]; simp [hBatchAttnB]
    have hORow : Elemwise.extractRowF32 oBatch.data cfg.dModel (b * chunkLen + t) =
        matmulF32Row (attnT.row (cfg.nHeads * cfg.headDim) (b * chunkLen + t)) lw.wo cfg.dModel (cfg.nHeads * cfg.headDim) := by
      simpa [Tensor.row, Tensor.batchRow, extractRow, Elemwise.extractRowF32] using
        matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK attnT lw.wo totalRows cfg.dModel (cfg.nHeads * cfg.headDim) _ hr
    have hH1Row : Elemwise.extractRowF32 flatH1 cfg.dModel (b * chunkLen + t) =
        Elemwise.addResidualF32 (hsB[t]'(by omega)) (matmulF32Row (attnT.row (cfg.nHeads * cfg.headDim) (b * chunkLen + t)) lw.wo cfg.dModel (cfg.nHeads * cfg.headDim)) := by
      dsimp only [flatH1]; unfold Elemwise.addResidualBatchF32
      rw [(Elemwise.elemwise_binary_batch_invariant Elemwise.addResidualF32 Elemwise.addResidualF32_size flatX oBatch.data totalRows cfg.dModel _ hFlatSz hOSz hr).2, hFlatAt b hb t ht, hORow]
    rw [batchFfnSublayer_row_eq cfg lw execCfg flatH1 totalRows _ hLayer.2.2.2.2.2.1 hH1Sz hr, hH1Row, hAttnTRow]
    simp only [Array.getElem_toList]
  · simp only [Array.getElem_map]; rw [hBatchAttnB]; unfold forwardLayerSeqFrom; dsimp only; rw [hSeqFull.1]
    dsimp only [fullCB, newKB, newVB, concatKvCacheLayer]
    apply kvCacheLayer_ext
    · apply Array.ext (by simp); intro kvh _ _; simp only [Array.getElem_ofFn]; congr 1
    · apply Array.ext (by simp); intro kvh _ _; simp only [Array.getElem_ofFn]; congr 1
private theorem forwardChunkBatchLayersConfigured_size (cfg : TransformerConfig) (execCfg : ExecConfig) (startPos chunkLen : Nat) :
    ∀ (ls : List LayerWeights) (batchHs : Array (Array (Array UInt32))) (batchKvs : Array KvCache),
      (forwardChunkBatchLayersConfigured cfg execCfg startPos chunkLen ls batchHs batchKvs).1.size = batchHs.size ∧
      (forwardChunkBatchLayersConfigured cfg execCfg startPos chunkLen ls batchHs batchKvs).2.size = batchKvs.size
  | [], _, _ => ⟨rfl, by simp [forwardChunkBatchLayersConfigured]⟩
  | lw :: rest, batchHs, batchKvs => by
    unfold forwardChunkBatchLayersConfigured; dsimp only
    have ih := forwardChunkBatchLayersConfigured_size cfg execCfg startPos chunkLen rest
      (forwardChunkBatchLayerConfigured cfg lw execCfg batchHs (batchKvs.map fun kv => kv.headD (emptyKvCacheLayer cfg.nKvHeads)) startPos chunkLen).1
      (batchKvs.map List.tail)
    exact ⟨by rw [ih.1]; simp [forwardChunkBatchLayerConfigured], by simp⟩
private theorem forwardChunkBatchLayersConfigured_eq_seq (cfg : TransformerConfig) (execCfg : ExecConfig) (startPos chunkLen : Nat)
    (hcPos : 0 < chunkLen) (hKvPos : 1 ≤ cfg.nKvHeads) :
    ∀ (ls : List LayerWeights) (_hLs : ∀ lw ∈ ls, LayerShapeOk cfg lw)
      (batchHs : Array (Array (Array UInt32))) (batchKvs : Array KvCache) (hKvSz : batchKvs.size = batchHs.size),
      (∀ b (hb : b < batchHs.size), (batchHs[b]'hb).size = chunkLen ∧ ∀ t (ht : t < (batchHs[b]'hb).size), ((batchHs[b]'hb)[t]'ht).size = cfg.dModel) →
      (∀ b (hb : b < batchKvs.size), KvCacheValid cfg (batchKvs[b]'hb) ls.length startPos) →
      ∀ b (hb : b < batchHs.size),
        let res := forwardChunkBatchLayersConfigured cfg execCfg startPos chunkLen ls batchHs batchKvs
        let seq := forwardLayersListSeq cfg startPos ls (batchHs[b]'hb) (batchKvs[b]'(by omega))
        let h1 : b < res.1.size := by rw [(forwardChunkBatchLayersConfigured_size cfg execCfg startPos chunkLen ls batchHs batchKvs).1]; exact hb
        let h2 : b < res.2.size := by rw [(forwardChunkBatchLayersConfigured_size cfg execCfg startPos chunkLen ls batchHs batchKvs).2]; omega
        res.1[b]'h1 = seq.1 ∧ res.2[b]'h2 = seq.2 ∧ (res.1[b]'h1).size = chunkLen ∧
        (∀ t (ht : t < (res.1[b]'h1).size), ((res.1[b]'h1)[t]'ht).size = cfg.dModel) ∧ KvCacheValid cfg (res.2[b]'h2) ls.length (startPos + chunkLen)
  | [], _, batchHs, batchKvs, hKvSz, hHsDims, _ => fun b hb =>
    ⟨rfl, by simp [forwardChunkBatchLayersConfigured, forwardLayersListSeq], (hHsDims b hb).1,
     (hHsDims b hb).2, ⟨by simp [forwardChunkBatchLayersConfigured], fun _ hx => by simp [forwardChunkBatchLayersConfigured] at hx⟩⟩
  | lw :: rest, hLs, batchHs, batchKvs, hKvSz, hHsDims, hKvV => by
    let curL := batchKvs.map fun kv => kv.headD (emptyKvCacheLayer cfg.nKvHeads)
    have hCurV : ∀ b (hb : b < curL.size), KvCacheLayerValid cfg (curL[b]'hb) startPos := by
      intro b hb; have hb' : b < batchKvs.size := by simp [curL] at hb; exact hb
      have ⟨hlen, hall⟩ := hKvV b hb'
      cases hkv : batchKvs[b]'hb' with | nil => simp [hkv] at hlen | cons c cs => simp [curL, hkv]; exact hall c (by rw [hkv]; exact List.mem_cons_self)
    let step := forwardChunkBatchLayerConfigured cfg lw execCfg batchHs curL startPos chunkLen
    have hStepEq := fun b hb => forwardChunkBatchLayerConfigured_eq_seq cfg lw execCfg batchHs curL startPos chunkLen
      hcPos hKvPos (hLs lw List.mem_cons_self) (by simp [curL, hKvSz]) hHsDims hCurV b hb
    have hStepDims : ∀ b (hb : b < step.1.size), (step.1[b]'hb).size = chunkLen ∧
        (∀ t (ht : t < (step.1[b]'hb).size), ((step.1[b]'hb)[t]'ht).size = cfg.dModel) ∧
        KvCacheLayerValid cfg (step.2[b]'(by simp [step, forwardChunkBatchLayerConfigured] at hb ⊢; exact hb)) (startPos + chunkLen) := by
      intro b hb; have hb' : b < batchHs.size := by simp [step, forwardChunkBatchLayerConfigured] at hb; exact hb
      have hE1 : step.1[b]'hb = (forwardLayerSeqFrom cfg lw (batchHs[b]'hb') (curL[b]'(by simp [curL, hKvSz, hb'])) startPos).1 := (hStepEq b hb').1
      have hE2 : step.2[b]'(by simp [step, forwardChunkBatchLayerConfigured] at hb ⊢; exact hb) =
          (forwardLayerSeqFrom cfg lw (batchHs[b]'hb') (curL[b]'(by simp [curL, hKvSz, hb'])) startPos).2 := (hStepEq b hb').2
      have hD := forwardLayerSeqFrom_dims cfg lw (batchHs[b]'hb') (curL[b]'(by simp [curL, hKvSz, hb'])) startPos (hHsDims b hb').2 (hCurV b (by simp [curL, hKvSz, hb']))
      rw [(hHsDims b hb').1] at hD; rw [hE1, hE2]; exact hD
    have hTailV : ∀ b (hb : b < (batchKvs.map List.tail).size), KvCacheValid cfg ((batchKvs.map List.tail)[b]'hb) rest.length startPos := by
      intro b hb; have hb' : b < batchKvs.size := by simp at hb; exact hb
      have ⟨hlen, hall⟩ := hKvV b hb'
      cases hkv : batchKvs[b]'hb' with
      | nil => simp [hkv] at hlen
      | cons c cs => simp only [Array.getElem_map, hkv, List.tail_cons]; exact ⟨by simp [hkv] at hlen; omega, fun x hx => hall x (by rw [hkv]; exact List.mem_cons_of_mem _ hx)⟩
    have ih := forwardChunkBatchLayersConfigured_eq_seq cfg execCfg startPos chunkLen hcPos hKvPos rest
      (fun x hx => hLs x (List.mem_cons_of_mem _ hx)) step.1 (batchKvs.map List.tail)
      (by simp [step, forwardChunkBatchLayerConfigured, hKvSz]) (fun b hb => ⟨(hStepDims b hb).1, (hStepDims b hb).2.1⟩) hTailV
    intro b hb
    have hbS : b < step.1.size := by simp [step, forwardChunkBatchLayerConfigured, hb]
    have hR := ih b hbS
    have hL2Sz : step.2.size = batchHs.size := by simp [step, forwardChunkBatchLayerConfigured]
    have hT2Sz : (forwardChunkBatchLayersConfigured cfg execCfg startPos chunkLen rest step.1 (batchKvs.map List.tail)).2.size = batchKvs.size := by
      rw [(forwardChunkBatchLayersConfigured_size _ _ _ _ _ _ _).2, Array.size_map]
    have hCurB : curL[b]'(by simp [curL, hKvSz, hb]) = (batchKvs[b]'(by omega)).headD (emptyKvCacheLayer cfg.nKvHeads) := by simp [curL]
    have ⟨hS1, hS2⟩ := hStepEq b hb; rw [hCurB] at hS1 hS2
    have hTailB : (batchKvs.map List.tail)[b]'(by simp [hKvSz, hb]) = (batchKvs[b]'(by omega)).tail := by simp
    dsimp only [forwardChunkBatchLayersConfigured, forwardLayersListSeq]
    simp only [Array.getElem_ofFn]
    rw [getD_pos step.2 _ (by omega), getD_pos (forwardChunkBatchLayersConfigured cfg execCfg startPos chunkLen rest step.1 (batchKvs.map List.tail)).2 [] (by rw [hT2Sz]; omega)]
    have hR1 := hR.1; have hR2 := hR.2.1; rw [hS1, hTailB] at hR1 hR2
    refine ⟨hR1, List.cons_eq_cons.mpr ⟨hS2, hR2⟩, hR.2.2.1, hR.2.2.2.1, ?_⟩
    have ⟨hTLen, hTAll⟩ := hR.2.2.2.2
    refine ⟨by simp [hTLen], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (hStepDims b hbS).2.2
    · exact hTAll x hmem
private theorem finalizeHeadBatchConfigured_eq_seq (w : TransformerWeights) (hw : WeightsShapeOk w) (execCfg : ExecConfig)
    (batchHs : Array (Array (Array UInt32))) (batchKvs : Array KvCache) (chunkLen : Nat) (hcPos : 0 < chunkLen) (hKvSz : batchKvs.size = batchHs.size)
    (hHsDims : ∀ b (hb : b < batchHs.size), (batchHs[b]'hb).size = chunkLen ∧ ∀ t (ht : t < (batchHs[b]'hb).size), ((batchHs[b]'hb)[t]'ht).size = w.cfg.dModel)
    (b : Nat) (hb : b < batchHs.size) :
    (finalizeHeadBatchConfigured w execCfg batchHs batchKvs chunkLen)[b]'(by simp [finalizeHeadBatchConfigured, hb]) =
      finalizeHeadSeq w (batchHs[b]'hb) (batchKvs[b]'(by omega)) := by
  have ⟨hFlatHSz, hFlatAt⟩ := flattenBatchChunks_props batchHs chunkLen w.cfg.dModel hcPos hHsDims
  unfold finalizeHeadBatchConfigured finalizeHeadSeq; simp only [Array.getElem_ofFn]; rw [getD_pos batchKvs _ (by omega)]
  let totalRows := batchHs.size * chunkLen
  let finalT := batchRmsNormTensor (flattenBatchChunks batchHs chunkLen) w.finalNorm w.cfg.rmsEps totalRows w.cfg.dModel
  let logitsB := matmulF32BatchConfigured execCfg.simdTier execCfg.splitK finalT w.lmHead totalRows w.cfg.vocabSize w.cfg.dModel
  have hHsEq : (Array.ofFn (n := chunkLen) fun t => (batchHs[b]'hb).getD t.val #[]) = batchHs[b]'hb := by
    apply Array.ext (by simp [(hHsDims b hb).1]); intro t _ ht2; simp only [Array.getElem_ofFn]; exact getD_pos (batchHs[b]'hb) #[] ht2
  have hLogEq : (Array.ofFn (n := chunkLen) fun t => logitsB.row w.cfg.vocabSize (b * chunkLen + t.val)) =
      ((batchHs[b]'hb).map fun h => RMSNorm.rmsnormRowF32 h w.finalNorm w.cfg.rmsEps).map (fun h => matmulF32Row h w.lmHead w.cfg.vocabSize w.cfg.dModel) := by
    apply Array.ext (by simp [(hHsDims b hb).1]); intro t ht1 _; have ht : t < chunkLen := by simp at ht1; exact ht1
    have hr := flatIdx_lt hb ht; simp only [Array.getElem_ofFn, Array.getElem_map]
    rw [matmulF32BatchConfigured_row_eq execCfg.simdTier execCfg.splitK finalT w.lmHead totalRows w.cfg.vocabSize w.cfg.dModel _ hr,
        batchRmsNormTensor_row_eq _ w.finalNorm w.cfg.rmsEps totalRows w.cfg.dModel _ hFlatHSz hw.hFinalNorm hr, hFlatAt b hb t ht]
  have hLogBSz : logitsB.data.size = totalRows * w.cfg.vocabSize := by simp [logitsB, matmulF32BatchConfigured, Tensor.ofFn2D, arrayOfFn2D_size]
  have hProbEq : (Array.ofFn (n := chunkLen) fun t => Elemwise.extractRowF32 (Softmax.softmaxBatchF32 logitsB.data totalRows w.cfg.vocabSize) w.cfg.vocabSize (b * chunkLen + t.val)) =
      (((batchHs[b]'hb).map fun h => RMSNorm.rmsnormRowF32 h w.finalNorm w.cfg.rmsEps).map (fun h => matmulF32Row h w.lmHead w.cfg.vocabSize w.cfg.dModel)).map Softmax.softmaxRowF32 := by
    apply Array.ext (by simp [(hHsDims b hb).1]); intro t ht1 _; have ht : t < chunkLen := by simp at ht1; exact ht1
    have hr := flatIdx_lt hb ht; simp only [Array.getElem_ofFn, Array.getElem_map]
    have hSm := (Softmax.softmax_batch_invariant logitsB.data totalRows w.cfg.vocabSize (b * chunkLen + t) hLogBSz hr).2.1
    have hLogT : Softmax.extractRowF32 logitsB.data w.cfg.vocabSize (b * chunkLen + t) =
        matmulF32Row (RMSNorm.rmsnormRowF32 ((batchHs[b]'hb)[t]'(by rw [(hHsDims b hb).1]; exact ht)) w.finalNorm w.cfg.rmsEps) w.lmHead w.cfg.vocabSize w.cfg.dModel := by
      have hG := congrArg (fun a => a.getD t #[]) hLogEq
      rw [getD_ofFn _ #[] ht, getD_pos _ #[] (by simp [(hHsDims b hb).1, ht])] at hG
      simpa [Tensor.row, Tensor.batchRow, extractRow, Softmax.extractRowF32] using hG
    change Softmax.extractRowF32 (Softmax.softmaxBatchF32 logitsB.data totalRows w.cfg.vocabSize) w.cfg.vocabSize (b * chunkLen + t) = _
    rw [hSm, hLogT]
  rw [hHsEq, hLogEq, hProbEq]
def promptSlice (p : Array Nat) (lo len : Nat) : Array Nat := Array.ofFn (n := len) fun i => p.getD (lo + i.val) 0
theorem promptSlice_append (p : Array Nat) (lo a b : Nat) : promptSlice p lo a ++ promptSlice p (lo + a) b = promptSlice p lo (a + b) := by
  apply Array.ext (by simp [promptSlice]); intro i _ hi2; simp only [promptSlice, Array.size_ofFn] at hi2
  by_cases hlt : i < a
  · rw [Array.getElem_append_left (by simp [promptSlice, hlt])]; simp [promptSlice]
  · rw [Array.getElem_append_right (by simp [promptSlice]; omega)]; simp only [promptSlice, Array.size_ofFn, Array.getElem_ofFn]; congr 1; omega
private theorem forwardLayersListSeq_empty (cfg : TransformerConfig) (startPos : Nat) :
    ∀ (ls : List LayerWeights) (kvs : KvCache), kvs.length = ls.length → forwardLayersListSeq cfg startPos ls #[] kvs = (#[], kvs)
  | [], [], _ => rfl
  | lw :: rest, c :: cs, hlen => by
    simp only [forwardLayersListSeq, List.headD_cons, List.tail_cons]
    have hEmp : forwardLayerSeqFrom cfg lw #[] c startPos = (#[], c) := rfl
    rw [hEmp, forwardLayersListSeq_empty cfg startPos rest cs (by simp at hlen; omega)]
private theorem forwardChunksBatchAux_size (w : TransformerWeights) (execCfg : ExecConfig) (prompts : Array (Array Nat)) :
    ∀ (chunks : List Nat) (offset : Nat) (acc : Array ForwardOutput), (forwardChunksBatchAux w execCfg prompts offset chunks acc).size = acc.size
  | [], _, _ => rfl
  | c :: rest, offset, acc => by unfold forwardChunksBatchAux; dsimp only; rw [forwardChunksBatchAux_size w execCfg prompts rest (offset + c)]; simp
private theorem forwardChunksBatchAux_eq_seq (w : TransformerWeights) (hw : WeightsShapeOk w) (execCfg : ExecConfig) (prompts : Array (Array Nat)) :
    ∀ (chunks : List Nat) (_hPos : ∀ c ∈ chunks, 0 < c) (offset : Nat) (acc : Array ForwardOutput) (hAccSz : acc.size = prompts.size),
      (∀ b (hb : b < acc.size), KvCacheValid w.cfg (acc[b]'hb).kvCache w.cfg.nLayers offset) →
      ∀ b (hb : b < prompts.size),
        let hOut : b < (forwardChunksBatchAux w execCfg prompts offset chunks acc).size := by rw [forwardChunksBatchAux_size]; omega
        let prev := acc[b]'(by omega)
        let suf := forwardSeqFrom w (promptSlice (prompts[b]'hb) offset chunks.sum) prev.kvCache offset
        (forwardChunksBatchAux w execCfg prompts offset chunks acc)[b]'hOut =
          ⟨prev.hidden ++ suf.hidden, prev.logits ++ suf.logits, prev.probs ++ suf.probs, prev.nextTokens ++ suf.nextTokens, suf.kvCache⟩ ∧
        KvCacheValid w.cfg ((forwardChunksBatchAux w execCfg prompts offset chunks acc)[b]'hOut).kvCache w.cfg.nLayers (offset + chunks.sum)
  | [], _, offset, acc, hAccSz, hKvValid => fun b hb => by
    have h0 : promptSlice (prompts[b]'hb) offset 0 = #[] := by unfold promptSlice; apply Array.ext <;> simp
    have hLen : (acc[b]'(by omega)).kvCache.length = w.layers.toList.length := by rw [Array.length_toList, hw.hLayersSize]; exact (hKvValid b (by omega)).1
    have hSuf : forwardSeqFrom w #[] (acc[b]'(by omega)).kvCache offset = ⟨#[], #[], #[], #[], (acc[b]'(by omega)).kvCache⟩ := by
      dsimp only [forwardSeqFrom, finalizeHeadSeq]; rw [Array.map_empty, forwardLayersListSeq_empty w.cfg offset w.layers.toList _ hLen]; simp
    simp only [forwardChunksBatchAux, List.sum_nil, Nat.add_zero, h0, hSuf]
    exact ⟨by cases acc[b]'(by omega); simp, hKvValid b (by omega)⟩
  | c :: rest, hPos, offset, acc, hAccSz, hKvValid => by
    have hcPos : 0 < c := hPos c List.mem_cons_self
    let batchHs := Array.ofFn (n := prompts.size) fun b => Array.ofFn (n := c) fun t => tokenEmbedding w ((prompts[b.val]).getD (offset + t.val) 0)
    let curKvs := acc.map (·.kvCache)
    have hLSz := forwardChunkBatchLayersConfigured_size w.cfg execCfg offset c w.layers.toList batchHs curKvs
    have hL := forwardChunkBatchLayersConfigured_eq_seq w.cfg execCfg offset c hcPos hw.hKvHeadsPos
      w.layers.toList hw.hLayers batchHs curKvs (by simp [curKvs, batchHs, hAccSz])
      (fun b hb => ⟨by simp [batchHs], fun t _ => by simp [batchHs, tokenEmbedding_size w hw]⟩)
      (fun b hb => by have hb' : b < acc.size := by simp [curKvs] at hb; exact hb
                      simpa [curKvs, Array.length_toList, hw.hLayersSize] using hKvValid b hb')
    let resL := forwardChunkBatchLayersConfigured w.cfg execCfg offset c w.layers.toList batchHs curKvs
    let chunkOuts := finalizeHeadBatchConfigured w execCfg resL.1 resL.2 c
    have hChunkSz : chunkOuts.size = prompts.size := by simp only [chunkOuts, finalizeHeadBatchConfigured, Array.size_ofFn, resL, hLSz.1, batchHs]
    have hBatchHsEq : ∀ b (hb : b < prompts.size), batchHs[b]'(by simp only [batchHs, Array.size_ofFn]; exact hb) = (promptSlice (prompts[b]'hb) offset c).map (tokenEmbedding w) := fun b hb => by
      apply Array.ext (by simp [batchHs, promptSlice]); intro t _ _; simp [batchHs, promptSlice]
    have hChunkAt : ∀ b (hb : b < prompts.size), chunkOuts[b]'(by omega) = forwardSeqFrom w (promptSlice (prompts[b]'hb) offset c) (acc[b]'(by omega)).kvCache offset ∧
        KvCacheValid w.cfg (chunkOuts[b]'(by omega)).kvCache w.cfg.nLayers (offset + c) := by
      intro b hb; have hb1 : b < resL.1.size := by rw [hLSz.1, Array.size_ofFn]; exact hb
      have hFin := finalizeHeadBatchConfigured_eq_seq w hw execCfg resL.1 resL.2 c hcPos (by rw [hLSz.1, hLSz.2]; simp [curKvs, batchHs, hAccSz])
        (fun b' hb' => by
          have hb'' : b' < batchHs.size := by rw [← hLSz.1]; exact hb'
          exact ⟨(hL b' hb'').2.2.1, (hL b' hb'').2.2.2.1⟩) b hb1
      have hLe := hL b (by simp only [batchHs, Array.size_ofFn]; exact hb)
      refine ⟨by rw [hFin, hLe.1, hLe.2.1, hBatchHsEq b hb]; simp [curKvs, forwardSeqFrom], ?_⟩
      rw [hFin]; simpa [finalizeHeadSeq, Array.length_toList, hw.hLayersSize] using hLe.2.2.2.2
    let acc' : Array ForwardOutput := Array.ofFn (n := acc.size) fun b =>
      let prev := acc[b.val]; let cur := chunkOuts.getD b.val ⟨#[], #[], #[], #[], prev.kvCache⟩
      ⟨prev.hidden ++ cur.hidden, prev.logits ++ cur.logits, prev.probs ++ cur.probs, prev.nextTokens ++ cur.nextTokens, cur.kvCache⟩
    have hAcc'Kv : ∀ b (hb : b < acc'.size), KvCacheValid w.cfg (acc'[b]'hb).kvCache w.cfg.nLayers (offset + c) := by
      intro b hb; have hbP : b < prompts.size := by simp [acc', hAccSz] at hb; exact hb
      simp only [acc', Array.getElem_ofFn]; rw [getD_pos chunkOuts _ (by omega)]; exact (hChunkAt b hbP).2
    have ih := forwardChunksBatchAux_eq_seq w hw execCfg prompts rest (fun x hx => hPos x (List.mem_cons_of_mem _ hx)) (offset + c) acc' (by simp [acc', hAccSz]) hAcc'Kv
    intro b hb; have ⟨hR1, hR2⟩ := ih b hb
    have hAcc'B : acc'[b]'(by simp [acc', hAccSz, hb]) =
        let prev := acc[b]'(by omega); let cur := forwardSeqFrom w (promptSlice (prompts[b]'hb) offset c) prev.kvCache offset
        ⟨prev.hidden ++ cur.hidden, prev.logits ++ cur.logits, prev.probs ++ cur.probs, prev.nextTokens ++ cur.nextTokens, cur.kvCache⟩ := by
      simp only [acc', Array.getElem_ofFn]; rw [getD_pos chunkOuts _ (by omega), (hChunkAt b hb).1]
    have hApp := forwardSeqFrom_append w (promptSlice (prompts[b]'hb) offset c) (promptSlice (prompts[b]'hb) (offset + c) rest.sum) (acc[b]'(by omega)).kvCache offset
    rw [promptSlice_append, show (promptSlice (prompts[b]'hb) offset c).size = c by simp [promptSlice]] at hApp
    have hElem : (forwardChunksBatchAux w execCfg prompts offset (c :: rest) acc)[b]'(by rw [forwardChunksBatchAux_size]; omega) =
        (forwardChunksBatchAux w execCfg prompts (offset + c) rest acc')[b]'(by rw [forwardChunksBatchAux_size]; simp [acc', hAccSz, hb]) := rfl
    dsimp only; rw [hElem, hR1, hAcc'B]
    exact ⟨by simp only [List.sum_cons, hApp, Array.append_assoc], by simpa [hR1, hAcc'B, List.sum_cons, Nat.add_assoc] using hR2⟩
/-- **Prefix-Cache Hit Bit-Exact Equivalence (`forwardFromPrefixCache_eq_forwardSeq`).** -/
theorem forwardFromPrefixCache_eq_forwardSeq (w : TransformerWeights) (hw : WeightsShapeOk w) (execCfg : ExecConfig)
    (prompts : Array (Array Nat)) (prefixKvs : Array KvCache) (cacheLen totalLen b : Nat) (hb : b < prompts.size) (hLe : cacheLen ≤ totalLen)
    (hPrefSz : prefixKvs.size = prompts.size) (hPrefValid : ∀ b' (hb' : b' < prefixKvs.size), KvCacheValid w.cfg (prefixKvs[b']'hb') w.cfg.nLayers cacheLen)
    (hPrefEq : prefixKvs[b]'(by omega) = (forwardSeq w (promptSlice (prompts[b]'hb) 0 cacheLen)).kvCache) :
    let prefOut := forwardSeq w (promptSlice (prompts[b]'hb) 0 cacheLen); let fullOut := forwardSeq w (promptSlice (prompts[b]'hb) 0 totalLen)
    ∃ hSize : b < (forwardFromPrefixCache w execCfg prompts prefixKvs cacheLen totalLen).size,
      let sufOut := (forwardFromPrefixCache w execCfg prompts prefixKvs cacheLen totalLen)[b]'hSize
      prefOut.hidden ++ sufOut.hidden = fullOut.hidden ∧ prefOut.logits ++ sufOut.logits = fullOut.logits ∧
      prefOut.probs ++ sufOut.probs = fullOut.probs ∧ prefOut.nextTokens ++ sufOut.nextTokens = fullOut.nextTokens ∧ sufOut.kvCache = fullOut.kvCache := by
  dsimp only [forwardFromPrefixCache]
  let initAcc : Array ForwardOutput := Array.ofFn (n := prompts.size) fun b' => ⟨#[], #[], #[], #[], prefixKvs.getD b'.val (emptyKvCache w.cfg)⟩
  have hInitKv : ∀ b' (hb' : b' < initAcc.size), KvCacheValid w.cfg (initAcc[b']'hb').kvCache w.cfg.nLayers cacheLen := by
    intro b' hb'; simp only [initAcc, Array.size_ofFn] at hb'; simp only [initAcc, Array.getElem_ofFn]; rw [getD_pos prefixKvs _ (by omega)]; exact hPrefValid b' (by omega)
  have ⟨hSum, hPos⟩ := normalizeChunks_props execCfg.prefillChunks (totalLen - cacheLen)
  have hAt := (forwardChunksBatchAux_eq_seq w hw execCfg prompts _ hPos cacheLen initAcc (by simp [initAcc]) hInitKv b hb).1
  rw [hSum] at hAt
  have hInitB : initAcc[b]'(by simp [initAcc, hb]) = ⟨#[], #[], #[], #[], (forwardSeq w (promptSlice (prompts[b]'hb) 0 cacheLen)).kvCache⟩ := by
    simp only [initAcc, Array.getElem_ofFn]; rw [getD_pos prefixKvs _ (by omega), hPrefEq]
  refine ⟨by rw [forwardChunksBatchAux_size]; simp [hb], ?_⟩
  have hApp := forwardSeqFrom_append w (promptSlice (prompts[b]'hb) 0 cacheLen) (promptSlice (prompts[b]'hb) cacheLen (totalLen - cacheLen)) (emptyKvCache w.cfg) 0
  have hSl : promptSlice (prompts[b]'hb) 0 cacheLen ++ promptSlice (prompts[b]'hb) cacheLen (totalLen - cacheLen) = promptSlice (prompts[b]'hb) 0 totalLen := by
    simpa [Nat.zero_add, Nat.add_sub_of_le hLe] using promptSlice_append (prompts[b]'hb) 0 cacheLen (totalLen - cacheLen)
  rw [hSl, show (promptSlice (prompts[b]'hb) 0 cacheLen).size = cacheLen by simp [promptSlice], Nat.zero_add] at hApp
  rw [hAt, hInitB]; simp only [Array.empty_append]; unfold forwardSeq; rw [hApp]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- **Headline Configured-vs-Sequential Transformer Bit-Exact Equivalence (`forwardConfigured_eq_forwardSeq`).** -/
theorem forwardConfigured_eq_forwardSeq (w : TransformerWeights) (hw : WeightsShapeOk w) (execCfg : ExecConfig)
    (prompts : Array (Array Nat)) (totalLen b : Nat) (hb : b < prompts.size) :
    ∃ hSize : b < (forwardConfigured w execCfg prompts totalLen).size,
      (forwardConfigured w execCfg prompts totalLen)[b]'hSize = forwardSeq w (promptSlice (prompts[b]'hb) 0 totalLen) := by
  dsimp only [forwardConfigured]
  let c0 := min execCfg.cacheLen totalLen
  let chunks := (if c0 == 0 then [] else [c0]) ++ normalizeChunks (totalLen - c0) execCfg.prefillChunks
  let initAcc : Array ForwardOutput := Array.ofFn (n := prompts.size) fun _ => ⟨#[], #[], #[], #[], emptyKvCache w.cfg⟩
  have ⟨hSum, hPosN⟩ := normalizeChunks_props execCfg.prefillChunks (totalLen - c0)
  have hChunksSum : chunks.sum = totalLen := by
    simp only [chunks, List.sum_append, hSum]; have hLe : c0 ≤ totalLen := Nat.min_le_right _ _
    split
    · rename_i hc; have h0 : c0 = 0 := beq_iff_eq.mp hc; simp [h0]
    · simp; omega
  have hChunksPos : ∀ c ∈ chunks, 0 < c := by
    intro c hc; simp only [chunks, List.mem_append] at hc
    rcases hc with h1 | h2
    · split at h1
      · cases h1
      · rename_i hne; simp at h1; subst h1; exact Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp (by simpa using hne))
    · exact hPosN c h2
  have hAt := (forwardChunksBatchAux_eq_seq w hw execCfg prompts chunks hChunksPos 0 initAcc (by simp [initAcc]) (fun _ _ => by simp [initAcc, emptyKvCache_valid]) b hb).1
  rw [hChunksSum] at hAt; refine ⟨by rw [forwardChunksBatchAux_size]; simp [hb], ?_⟩; rw [hAt]; simp [initAcc, forwardSeq]
/-- `Bits Format.binary32` bit-exact corollary comparing ANY two execution configurations `cfg₁, cfg₂`. -/
theorem forwardConfigured_two_configs_eq_bits (w : TransformerWeights) (hw : WeightsShapeOk w)
    (cfg₁ cfg₂ : ExecConfig) (prompts : Array (Array Nat)) (totalLen b : Nat) (hb : b < prompts.size) :
    ∃ (h₁ : b < (forwardConfigured w cfg₁ prompts totalLen).size) (h₂ : b < (forwardConfigured w cfg₂ prompts totalLen).size),
      let o₁ := (forwardConfigured w cfg₁ prompts totalLen)[b]'h₁; let o₂ := (forwardConfigured w cfg₂ prompts totalLen)[b]'h₂
      o₁ = o₂ ∧ o₁.logits.map (Array.map fromBits32) = o₂.logits.map (Array.map fromBits32) ∧
      o₁.probs.map (Array.map fromBits32) = o₂.probs.map (Array.map fromBits32) ∧ o₁.nextTokens = o₂.nextTokens := by
  obtain ⟨h₁, heq₁⟩ := forwardConfigured_eq_forwardSeq w hw cfg₁ prompts totalLen b hb
  obtain ⟨h₂, heq₂⟩ := forwardConfigured_eq_forwardSeq w hw cfg₂ prompts totalLen b hb
  have heq := heq₁.trans heq₂.symm
  exact ⟨h₁, h₂, heq, congrArg (fun o => o.logits.map (Array.map fromBits32)) heq,
    congrArg (fun o => o.probs.map (Array.map fromBits32)) heq, congrArg ForwardOutput.nextTokens heq⟩
/-! ## Track B Quantized Quire Layer Forward (`INT8 → QuireI32` & `FP8 E4M3FN → QuireI64`) -/

structure QuantProjI8 where
  weight : TensorI8
  scale : UInt32
  deriving DecidableEq, Repr
structure QuantProjFP8 where
  weight : TensorFP8
  scale : UInt32
  deriving DecidableEq, Repr
structure QuantLayerWeightsI8 where
  attnNorm : Array UInt32
  actInvScale : UInt32
  wq : QuantProjI8
  wk : QuantProjI8
  wv : QuantProjI8
  wo : QuantProjI8
  ffnNorm : Array UInt32
  wGate : QuantProjI8
  wUp : QuantProjI8
  wDown : QuantProjI8
  deriving DecidableEq, Repr
structure QuantLayerWeightsFP8 where
  wq : QuantProjFP8
  wk : QuantProjFP8
  wv : QuantProjFP8
  wo : TensorF32
  wGate : QuantProjFP8
  wUp : QuantProjFP8
  wDown : TensorF32
  deriving DecidableEq, Repr
inductive QuantLayerWeights where | i8 (lw : QuantLayerWeightsI8) | fp8 (lw : QuantLayerWeightsFP8)
  deriving DecidableEq, Repr
private theorem attnSplitKV_heads_eq (cfg : TransformerConfig) (splitKV pos : Nat) (c' : KvCacheLayer) (qh : Array (Array UInt32)) :
    (Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenSplitKV splitKV (c'.k.getD (kvHeadOf cfg hd.val) #[])
      (c'.v.getD (kvHeadOf cfg hd.val) #[]) (qh.getD hd.val #[]) cfg.attnScale pos cfg.headDim) =
    (Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenSplitKV 1 (c'.k.getD (kvHeadOf cfg hd.val) #[])
      (c'.v.getD (kvHeadOf cfg hd.val) #[]) (qh.getD hd.val #[]) cfg.attnScale pos cfg.headDim) := by
  apply congrArg Array.ofFn; funext hd; unfold Attention.attnTokenSplitKV
  rw [Attention.attnTokenSplitKVWithFetch_eq_seq splitKV, Attention.attnTokenSplitKVWithFetch_eq_seq 1]
def quantizeRowI8? (x : Array UInt32) (invScale : UInt32) : Option (Array UInt8) :=
  x.foldlM (fun acc v => (quantizeI8 v invScale).map acc.push) #[]
def matmulI8LayerProj? (parts? : Option (List (List Nat))) (xRow : Array UInt32) (actInvScale : UInt32) (p : QuantProjI8) (N K : Nat) : Option (Array UInt32) :=
  (quantizeRowI8? xRow actInvScale).map fun xq =>
    (match parts? with | none => matmulI8QuireRow xq p.weight N K | some parts => matmulI8QuireSplitK parts xq p.weight N K).map fun q => mul32v (quireI32ToF32 q) p.scale
theorem matmulI8LayerProj?_splitK_invariant (parts : List (List Nat)) (xRow : Array UInt32) (actInvScale : UInt32) (p : QuantProjI8)
    (N K : Nat) (hPart : parts.flatten.Perm (List.range K)) :
    matmulI8LayerProj? (some parts) xRow actInvScale p N K = matmulI8LayerProj? none xRow actInvScale p N K := by
  unfold matmulI8LayerProj?; congr 1; funext xq; dsimp only; rw [matmulI8Quire_splitK_arbitrary_invariant parts xq p.weight N K hPart]
def forwardQuantLayerI8 (cfg : TransformerConfig) (lw : QuantLayerWeightsI8) (partsD? partsF? : Option (List (List Nat)))
    (splitKV : Nat) (h : Array UInt32) (cache : KvCacheLayer) (pos : Nat) : Option (Array UInt32 × KvCacheLayer) := do
  let hNorm1 := RMSNorm.rmsnormRowF32 h lw.attnNorm cfg.rmsEps
  let qFlat  ← matmulI8LayerProj? partsD? hNorm1 lw.actInvScale lw.wq (cfg.nHeads * cfg.headDim) cfg.dModel
  let kFlat  ← matmulI8LayerProj? partsD? hNorm1 lw.actInvScale lw.wk (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let vFlat  ← matmulI8LayerProj? partsD? hNorm1 lw.actInvScale lw.wv (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let qHeads := RoPE.ropeApplyTokenHeadsF32 cfg.ropeInvFreqs pos (splitHeads qFlat cfg.nHeads cfg.headDim)
  let kHeads := RoPE.ropeApplyTokenHeadsF32 cfg.ropeInvFreqs pos (splitHeads kFlat cfg.nKvHeads cfg.headDim)
  let cache' := appendKvCacheLayer cache kHeads (splitHeads vFlat cfg.nKvHeads cfg.headDim)
  let attnHeads := Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenSplitKV splitKV (cache'.k.getD (kvHeadOf cfg hd.val) #[])
    (cache'.v.getD (kvHeadOf cfg hd.val) #[]) (qHeads.getD hd.val #[]) cfg.attnScale pos cfg.headDim
  let oProj  ← matmulI8LayerProj? partsD? (concatHeads attnHeads) lw.actInvScale lw.wo cfg.dModel (cfg.nHeads * cfg.headDim)
  let h1     := Elemwise.addResidualF32 h oProj
  let hNorm2 := RMSNorm.rmsnormRowF32 h1 lw.ffnNorm cfg.rmsEps
  let gate   ← matmulI8LayerProj? partsD? hNorm2 lw.actInvScale lw.wGate cfg.dFfn cfg.dModel
  let up     ← matmulI8LayerProj? partsD? hNorm2 lw.actInvScale lw.wUp cfg.dFfn cfg.dModel
  let down   ← matmulI8LayerProj? partsF? (Elemwise.swigluRowF32 gate up) lw.actInvScale lw.wDown cfg.dModel cfg.dFfn
  pure (Elemwise.addResidualF32 h1 down, cache')
theorem forwardQuantLayerI8_splitK_invariant (cfg : TransformerConfig) (lw : QuantLayerWeightsI8)
    (partsD partsF : List (List Nat)) (splitKV : Nat) (hDModelEq : cfg.dModel = cfg.nHeads * cfg.headDim)
    (hPartD : partsD.flatten.Perm (List.range cfg.dModel)) (hPartF : partsF.flatten.Perm (List.range cfg.dFfn))
    (h : Array UInt32) (cache : KvCacheLayer) (pos : Nat) :
    forwardQuantLayerI8 cfg lw (some partsD) (some partsF) splitKV h cache pos = forwardQuantLayerI8 cfg lw none none 1 h cache pos := by
  unfold forwardQuantLayerI8
  have hPartO : partsD.flatten.Perm (List.range (cfg.nHeads * cfg.headDim)) := by rw [← hDModelEq]; exact hPartD
  simp only [matmulI8LayerProj?_splitK_invariant partsD _ _ lw.wq _ _ hPartD, matmulI8LayerProj?_splitK_invariant partsD _ _ lw.wk _ _ hPartD,
    matmulI8LayerProj?_splitK_invariant partsD _ _ lw.wv _ _ hPartD, attnSplitKV_heads_eq cfg splitKV pos,
    matmulI8LayerProj?_splitK_invariant partsD _ _ lw.wo _ _ hPartO, matmulI8LayerProj?_splitK_invariant partsD _ _ lw.wGate _ _ hPartD,
    matmulI8LayerProj?_splitK_invariant partsD _ _ lw.wUp _ _ hPartD, matmulI8LayerProj?_splitK_invariant partsF _ _ lw.wDown _ _ hPartF]
def matmulFP8LayerProj? (parts? : Option (List (List Nat))) (xFP8 : Array UInt8) (p : QuantProjFP8) (N K : Nat) : Option (Array UInt32) :=
  let qs : Array (Option QuireI64) := match parts? with | none => matmulFP8QuireRow xFP8 p.weight N K | some parts => matmulFP8QuireSplitK parts xFP8 p.weight N K
  qs.foldlM (fun acc (oq : Option QuireI64) => oq.map fun q => acc.push (mul32v (quireI64ToF32 q) p.scale)) #[]
theorem matmulFP8LayerProj?_splitK_invariant (parts : List (List Nat)) (xFP8 : Array UInt8) (p : QuantProjFP8)
    (N K : Nat) (hPart : parts.flatten.Perm (List.range K)) :
    matmulFP8LayerProj? (some parts) xFP8 p N K = matmulFP8LayerProj? none xFP8 p N K := by
  unfold matmulFP8LayerProj?; dsimp only; rw [matmulFP8Quire_splitK_arbitrary_invariant parts xFP8 p.weight N K hPart]
def forwardQuantLayerFP8 (cfg : TransformerConfig) (lw : QuantLayerWeightsFP8) (partsD? : Option (List (List Nat)))
    (splitKV : Nat) (xAttnFP8 xFfnFP8 : Array UInt8) (hResidual : Array UInt32) (cache : KvCacheLayer) (pos : Nat) : Option (Array UInt32 × KvCacheLayer) := do
  let qFlat  ← matmulFP8LayerProj? partsD? xAttnFP8 lw.wq (cfg.nHeads * cfg.headDim) cfg.dModel
  let kFlat  ← matmulFP8LayerProj? partsD? xAttnFP8 lw.wk (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let vFlat  ← matmulFP8LayerProj? partsD? xAttnFP8 lw.wv (cfg.nKvHeads * cfg.headDim) cfg.dModel
  let qHeads := RoPE.ropeApplyTokenHeadsF32 cfg.ropeInvFreqs pos (splitHeads qFlat cfg.nHeads cfg.headDim)
  let kHeads := RoPE.ropeApplyTokenHeadsF32 cfg.ropeInvFreqs pos (splitHeads kFlat cfg.nKvHeads cfg.headDim)
  let cache' := appendKvCacheLayer cache kHeads (splitHeads vFlat cfg.nKvHeads cfg.headDim)
  let attnHeads := Array.ofFn (n := cfg.nHeads) fun hd => Attention.attnTokenSplitKV splitKV (cache'.k.getD (kvHeadOf cfg hd.val) #[])
    (cache'.v.getD (kvHeadOf cfg hd.val) #[]) (qHeads.getD hd.val #[]) cfg.attnScale pos cfg.headDim
  let h1     := Elemwise.addResidualF32 hResidual (matmulF32Row (concatHeads attnHeads) lw.wo cfg.dModel (cfg.nHeads * cfg.headDim))
  let gate   ← matmulFP8LayerProj? partsD? xFfnFP8 lw.wGate cfg.dFfn cfg.dModel
  let up     ← matmulFP8LayerProj? partsD? xFfnFP8 lw.wUp cfg.dFfn cfg.dModel
  pure (Elemwise.addResidualF32 h1 (matmulF32Row (Elemwise.swigluRowF32 gate up) lw.wDown cfg.dModel cfg.dFfn), cache')
theorem forwardQuantLayerFP8_splitK_invariant (cfg : TransformerConfig) (lw : QuantLayerWeightsFP8)
    (partsD : List (List Nat)) (splitKV : Nat) (hPartD : partsD.flatten.Perm (List.range cfg.dModel))
    (xAttnFP8 xFfnFP8 : Array UInt8) (hResidual : Array UInt32) (cache : KvCacheLayer) (pos : Nat) :
    forwardQuantLayerFP8 cfg lw (some partsD) splitKV xAttnFP8 xFfnFP8 hResidual cache pos =
      forwardQuantLayerFP8 cfg lw none 1 xAttnFP8 xFfnFP8 hResidual cache pos := by
  unfold forwardQuantLayerFP8
  simp only [matmulFP8LayerProj?_splitK_invariant partsD xAttnFP8 lw.wq _ _ hPartD, matmulFP8LayerProj?_splitK_invariant partsD xAttnFP8 lw.wk _ _ hPartD,
    matmulFP8LayerProj?_splitK_invariant partsD xAttnFP8 lw.wv _ _ hPartD, attnSplitKV_heads_eq cfg splitKV pos,
    matmulFP8LayerProj?_splitK_invariant partsD xFfnFP8 lw.wGate _ _ hPartD, matmulFP8LayerProj?_splitK_invariant partsD xFfnFP8 lw.wUp _ _ hPartD]
/-- Unified quantized quire layer entrypoint (`INT8 → QuireI32` or `FP8 E4M3FN → QuireI64`). -/
def forwardQuantLayer (cfg : TransformerConfig) (qlw : QuantLayerWeights) (partsD? partsF? : Option (List (List Nat)))
    (splitKV : Nat) (h : Array UInt32) (xAttnFP8 xFfnFP8 : Array UInt8) (cache : KvCacheLayer) (pos : Nat) : Option (Array UInt32 × KvCacheLayer) :=
  match qlw with | .i8 lw => forwardQuantLayerI8 cfg lw partsD? partsF? splitKV h cache pos | .fp8 lw => forwardQuantLayerFP8 cfg lw partsD? splitKV xAttnFP8 xFfnFP8 h cache pos
end IxNN
