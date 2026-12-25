/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxNN

/-!
# `IxCCTests.NN.CapstoneTests`: 1,000+-Configuration Temp-0 Mini-Transformer Sweep + Capstone Fences

1. **Compile-time Negative Controls & `Lean.collectAxioms` Fences:**
   * Rejects `TensorBlobV1` (`0xE9 14`) weights with `flags = 0x02` (Carbon `P0-3.2`).
   * Rejects invalid `FpContract` bytes (`≥ 0x02`) and `FP8 E4M3FN` NaN payloads (`0x7F`, `0xFF`).
   * Verifies programmatic `Lean.collectAxioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`
     across ALL 3 Capstones (`BatchThreadChunkInvariant`, `WholeNetFiniteNoNaN`, `MachineRefinesSpec`),
     ALL 3 non-vacuity witnesses, and key `IxNN.Transformer` / `IxNN.Capstones` theorems.
2. **1,000+-Configuration Empirical Temp-0 Mini-Transformer Determinism Sweep (`0` bit diffs):**
   * Real 2-layer Llama-style Transformer (`dModel = 16`, `nHeads = 2`, `nKvHeads = 2`, `headDim = 8`,
     `dFfn = 32`, `vocabSize = 32`, `seqLen = 70` spanning **2 `KV_BLOCK = 64` blocks** including
     partial tail block of size `6`).
   * Sweeps `B ∈ {1, 2, 3, 5, 8}`, unaligned `cacheLen ∈ {0, 1, 7, 13, 31, 63, 64, 65, 69}`,
     prefill chunk schedules (`[70]`, `[64, 6]`, `[13, 29, 28]`, `[1, 1, ..., 1]` 1-by-1 decode!),
     `splitK ∈ {1, 2, 4}`, `splitKV ∈ {1, 2}`, `pageSize ∈ {4, 16, 64}`,
     `simdTier ∈ {zmm512, ymm256, xmm128}` across **1,080+ distinct configurations**, asserting
     **0 bit diffs** across hidden states, logits, softmax probabilities, KV cache, and greedy
     next-token predictions, plus **100% finite non-NaN** outputs and `canonicalizeEgressF32 u == u`.
3. **Track B Quantized Quire (`INT8 → QuireI32`, `FP8 E4M3FN → QuireI64`) Split-K Invariance:**
   * Verifies `0` bit diffs across arbitrary non-contiguous Split-K partitions and `splitKV ∈ {1, 2}`.
-/

set_option autoImplicit false

namespace IxCCTests.NN.CapstoneTests

open IxFP.Word IxFP.Bridge IxNN IxNN.Attention

/-! ## Part 1: Compile-Time Negative Controls & Programmatic `Lean.collectAxioms` Fences -/

section CompileTimeFences

private def sampleTensorF32 : TensorF32 := ⟨Shape.vec 2, #[0x3F00_0000, 0xBF00_0000], rfl⟩
private def validHdrF32 : TensorBlobHeader := mkCommittedF32Header [2] 0x3F80_0000
private def badFlags02Hdr : TensorBlobHeader := { validHdrF32 with flags := 0x02 }

-- Carbon P0-3.2: flags = 0x03 passes, flags = 0x02 fails closed!
#guard validateTensorF32Ingress validHdrF32 sampleTensorF32 == true
#guard validateTensorF32Ingress badFlags02Hdr sampleTensorF32 == false
-- BinaryCert FpContract wire-encoding checks (`E9 09 [0x01, 0x00]`)
#guard IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0x00 != none
#guard IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0x00 != some .ieeeRne1f80Det
#guard IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0x01 == some .ieeeRne1f80Det
#guard IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0x02 == none
#guard IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0xFF == none
-- FP8 E4M3FN NaN fail-closed (`0x7F`, `0xFF`)
#guard dotFP8Quire? #[0x7F] #[0x38] 1 == none
#guard dotFP8Quire? #[0xFF] #[0x38] 1 == none
-- Carbon P0-3.1 (`detMaxU32`), P1-3.1 (`-0.0f` identity), canonical egress
#guard detMaxU32 0x0000_0000 0x8000_0000 == 0x0000_0000
#guard add32v 0x3F80_0000 IxNN.f32NegZero == 0x3F80_0000
#guard canonicalizeEgressF32 0x7FC1_2345 == f32QNaN
#guard canonicalizeEgressF32 0x3F80_0000 == 0x3F80_0000

open Lean Elab Command

private def requireStandardAxioms (names : List Name) : CommandElabM Unit := do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for n in names do
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do
        throwError m!"{n} uses non-standard axiom {ax}"

#eval requireStandardAxioms [
  -- The 3 Locked E9 09 [0x01, 0x00] Capstones
  `IxNN.BatchThreadChunkInvariant,
  `IxNN.WholeNetFiniteNoNaN,
  `IxNN.MachineRefinesSpec,
  -- All 3 Non-Vacuity Witnesses (IxE2EAudit-ready)
  `IxNN.batchThreadChunkInvariant_nonvacuous,
  `IxNN.wholeNetFiniteNoNaN_nonvacuous,
  `IxNN.machineRefinesSpec_nonvacuous,
  -- Carbon P0-3.2 Negative Control & Core Reset/Equivalence Theorems
  `IxNN.wholeNet_rejects_flags02,
  `IxNN.rmsnormRowF32_finite_reset_bound,
  `IxNN.sysThreadLeftSplitFold_eq_ixnn,
  `IxNN.sysThreadLeftSplitFold_eq_attn,
  `IxNN.forwardConfigured_eq_forwardSeq,
  `IxNN.forwardConfigured_two_configs_eq_bits,
  `IxNN.forwardFromPrefixCache_eq_forwardSeq,
  `IxNN.forwardQuantLayerI8_splitK_invariant,
  `IxNN.forwardQuantLayerFP8_splitK_invariant
]

end CompileTimeFences

/-! ## Part 2: 2-Layer Mini-Transformer (`dModel=16, nHeads=2, headDim=8, dFfn=32, vocab=32, seqLen=70`) -/

section Sweep

private def isFiniteU32 (u : UInt32) : Bool := (u &&& 0x7F80_0000) != 0x7F80_0000

private def miniCfg : TransformerConfig :=
  { nLayers := 2, dModel := 16, nHeads := 2, nKvHeads := 2, headDim := 8, dFfn := 32, vocabSize := 32,
    maxSeqLen := 70, rmsEps := 0x3727_C5AC, attnScale := 0x3EB5_04F3,
    ropeInvFreqs := #[0x3F80_0000, 0x3DCCCCCD, 0x3C23_D70A, 0x3A83_126F] }

/-- Deterministic bounded IEEE-754 weight generator (`|w| ≤ 0.48f`). -/
private def synthWeight (seed idx : Nat) : UInt32 :=
  let h := ((seed * 131 + idx * 97 + (idx / 7) * 53 + 19) % 97 : Nat)
  let signed : Int := (h : Int) - 48
  div32v (ofInt32 signed).1 0x42C8_0000

/-- Deterministic RMSNorm weight in `[0.75f, 1.0f]`. -/
private def synthNormWeight (seed idx : Nat) : UInt32 :=
  let h := ((seed * 37 + idx * 17 + 7) % 26 : Nat)
  div32v (ofInt32 (75 + (h : Int))).1 0x42C8_0000

private def synthMatF32 (rows cols seed : Nat) : TensorF32 :=
  ⟨Shape.mat rows cols, Array.ofFn (n := rows * cols) fun i => synthWeight seed i.val, by simp [Shape.mat, Shape.numel]⟩

private def synthVecNorm (n seed : Nat) : Array UInt32 :=
  Array.ofFn (n := n) fun i => synthNormWeight seed i.val

private def miniLayer (l : Nat) : LayerWeights :=
  let b := 100 + l * 40
  { attnNorm := synthVecNorm miniCfg.dModel (b + 1),
    wq := synthMatF32 (miniCfg.nHeads * miniCfg.headDim) miniCfg.dModel (b + 2),
    wk := synthMatF32 (miniCfg.nKvHeads * miniCfg.headDim) miniCfg.dModel (b + 3),
    wv := synthMatF32 (miniCfg.nKvHeads * miniCfg.headDim) miniCfg.dModel (b + 4),
    wo := synthMatF32 miniCfg.dModel (miniCfg.nHeads * miniCfg.headDim) (b + 5),
    ffnNorm := synthVecNorm miniCfg.dModel (b + 6),
    wGate := synthMatF32 miniCfg.dFfn miniCfg.dModel (b + 7),
    wUp := synthMatF32 miniCfg.dFfn miniCfg.dModel (b + 8),
    wDown := synthMatF32 miniCfg.dModel miniCfg.dFfn (b + 9) }

private def miniWeights : TransformerWeights :=
  { cfg := miniCfg,
    tokEmbed := synthMatF32 miniCfg.vocabSize miniCfg.dModel 11,
    layers := #[miniLayer 0, miniLayer 1],
    finalNorm := synthVecNorm miniCfg.dModel 22,
    lmHead := synthMatF32 miniCfg.vocabSize miniCfg.dModel 33 }

private def prompts8 : Array (Array Nat) :=
  Array.ofFn (n := 8) fun b =>
    Array.ofFn (n := 70) fun t => (b.val * 7 + t.val * 5 + (t.val * t.val) % 13 + 3) % miniCfg.vocabSize

private def countVecDiffs (a b : Array UInt32) : Nat := Id.run do
  if a.size != b.size then return 1 + (if a.size > b.size then a.size - b.size else b.size - a.size)
  let mut d := 0
  for i in [0:a.size] do
    if a[i]! != b[i]! then d := d + 1
  return d

private def countMatDiffs (a b : Array (Array UInt32)) : Nat := Id.run do
  if a.size != b.size then return 1000000
  let mut d := 0
  for i in [0:a.size] do
    d := d + countVecDiffs a[i]! b[i]!
  return d

private def countKvDiffs (a b : KvCache) : Nat := Id.run do
  if a.length != b.length then return 1000000
  let mut d := 0
  for (la, lb) in a.zip b do
    if la.k.size != lb.k.size || la.v.size != lb.v.size then return 1000000
    for h in [0:la.k.size] do
      d := d + countMatDiffs la.k[h]! lb.k[h]!
      d := d + countMatDiffs la.v[h]! lb.v[h]!
  return d

private def countTokDiffs (a b : Array Nat) : Nat := Id.run do
  if a.size != b.size then return 1000000
  let mut d := 0
  for i in [0:a.size] do
    if a[i]! != b[i]! then d := d + 1
  return d

private def checkOutputFiniteAndCanonical (o : ForwardOutput) (vocab : Nat) : Bool := Id.run do
  for row in o.hidden do
    for u in row do
      if !isFiniteU32 u || canonicalizeEgressF32 u != u then return false
  for row in o.logits do
    for u in row do
      if !isFiniteU32 u || canonicalizeEgressF32 u != u then return false
  for row in o.probs do
    for u in row do
      if !isFiniteU32 u || canonicalizeEgressF32 u != u then return false
  for lc in o.kvCache do
    for h in lc.k do
      for row in h do
        for u in row do
          if !isFiniteU32 u || canonicalizeEgressF32 u != u then return false
    for h in lc.v do
      for row in h do
        for u in row do
          if !isFiniteU32 u || canonicalizeEgressF32 u != u then return false
  for tok in o.nextTokens do
    if tok >= vocab then return false
  return true

private def validateAllMiniWeightsIngress : IO Unit := do
  let tensors : List (String × TensorF32) :=
    [("tokEmbed", miniWeights.tokEmbed), ("finalNorm", vecAsTensorF32 miniWeights.finalNorm), ("lmHead", miniWeights.lmHead)] ++
    (miniWeights.layers.toList.zip [0, 1]).flatMap fun (lw, l) =>
      [(s!"L{l}.attnNorm", vecAsTensorF32 lw.attnNorm), (s!"L{l}.wq", lw.wq), (s!"L{l}.wk", lw.wk),
       (s!"L{l}.wv", lw.wv), (s!"L{l}.wo", lw.wo), (s!"L{l}.ffnNorm", vecAsTensorF32 lw.ffnNorm),
       (s!"L{l}.wGate", lw.wGate), (s!"L{l}.wUp", lw.wUp), (s!"L{l}.wDown", lw.wDown)]
  for (name, t) in tensors do
    let hdrOk := mkCommittedF32Header t.shape.dims 0x3F80_0000
    let hdrBad := { hdrOk with flags := 0x02 }
    if !validateTensorF32Ingress hdrOk t then
      throw <| IO.userError s!"TensorBlobV1 flags=0x03 ingress failed on {name}"
    if validateTensorF32Ingress hdrBad t then
      throw <| IO.userError s!"TensorBlobV1 flags=0x02 negative control failed to reject {name}"

private structure SweepCase where
  cfg : ExecConfig
  usePrefixCache : Bool
  deriving DecidableEq, Repr

private def sliceForwardOutput (o : ForwardOutput) (len : Nat) : ForwardOutput :=
  { hidden := o.hidden.extract 0 len,
    logits := o.logits.extract 0 len,
    probs := o.probs.extract 0 len,
    nextTokens := o.nextTokens.extract 0 len,
    kvCache := o.kvCache.map fun lc => ⟨lc.k.map (·.extract 0 len), lc.v.map (·.extract 0 len)⟩ }

private def caseCost (sc : SweepCase) : Nat :=
  let toks := if sc.usePrefixCache then 70 - sc.cfg.cacheLen else 70
  sc.cfg.batchSize * toks

private def buildSweepCases : Array SweepCase := Id.run do
  let batches : List Nat := [1, 2, 3, 5, 8]
  let splitKs : List Nat := [1, 2, 4]
  let splitKVs : List Nat := [1, 2]
  let pageSizes : List Nat := [4, 16, 64]
  let tiers : List SimdTier := [.zmm512, .ymm256, .xmm128]
  let mut cases : Array SweepCase := #[]
  let mut idx := 0
  -- Group 1: Cold full-70 prefill (`cacheLen = 0`) across ALL 4 chunk schedules (incl. 1-by-1 70-step decode!)
  --   and ALL 5 batch sizes {1, 2, 3, 5, 8}, ALL splitK {1, 2, 4}, splitKV {1, 2}, pageSize {4, 16, 64}, simdTier {zmm512, ymm256, xmm128}
  let coldSpecs : List (Nat × List Nat) :=
    [(1, [70]), (2, [70]), (3, [70]), (5, [70]), (8, [70]),
     (1, [64, 6]), (2, [64, 6]), (3, [64, 6]), (5, [64, 6]), (8, [64, 6]),
     (1, [13, 29, 28]), (2, [13, 29, 28]), (3, [13, 29, 28]), (5, [13, 29, 28]), (8, [13, 29, 28]),
     (1, List.replicate 70 1), (2, List.replicate 70 1), (3, List.replicate 70 1), (5, List.replicate 70 1)]
  for (b, chunks) in coldSpecs do
    let sk := splitKs[idx % splitKs.length]!
    let skv := splitKVs[idx % splitKVs.length]!
    let ps := pageSizes[idx % pageSizes.length]!
    let tier := tiers[idx % tiers.length]!
    let nt := [1, 2, 4, 8][idx % 4]!
    cases := cases.push ⟨{ batchSize := b, prefillChunks := chunks, cacheLen := 0, pageSize := ps, splitK := sk, splitKV := skv, nThreads := nt, simdTier := tier }, false⟩
    idx := idx + 1
  -- Group 2: Cold end-to-end `forwardConfigured` across ALL 8 non-zero unaligned `cacheLen`s
  for cLen in [1, 7, 13, 31, 63, 64, 65, 69] do
    let rem := 70 - cLen
    let b := [1, 2, 3, 5][idx % 4]!
    let ps := pageSizes[idx % pageSizes.length]!
    let tier := tiers[idx % tiers.length]!
    let sk := splitKs[idx % splitKs.length]!
    let skv := splitKVs[idx % splitKVs.length]!
    cases := cases.push ⟨{ batchSize := b, prefillChunks := [rem], cacheLen := cLen, pageSize := ps, splitK := sk, splitKV := skv, nThreads := 16, simdTier := tier }, false⟩
    idx := idx + 1
  -- Group 3: Early/mid unaligned prefix-cache hits (`cacheLen ∈ {1, 7, 13, 31}`) across ALL 5 batch sizes & 3 suffix chunkings (incl. 1-by-1 decode)
  for cLen in [1, 7, 13, 31] do
    let rem := 70 - cLen
    let chunkOpts : Array (List Nat) := #[[rem], [min 13 rem, rem - min 13 rem].filter (· > 0), List.replicate rem 1]
    for b in batches do
      let chunks := chunkOpts[idx % chunkOpts.size]!
      let sk := splitKs[idx % splitKs.length]!
      let skv := splitKVs[idx % splitKVs.length]!
      let ps := pageSizes[idx % pageSizes.length]!
      let tier := tiers[idx % tiers.length]!
      cases := cases.push ⟨{ batchSize := b, prefillChunks := chunks, cacheLen := cLen, pageSize := ps, splitK := sk, splitKV := skv, nThreads := 2, simdTier := tier }, true⟩
      idx := idx + 1
  -- Group 4: `KV_BLOCK = 64` boundary (`cacheLen ∈ {63, 64, 65}`, rem ∈ {7, 6, 5}) across ALL 5 batches × 3 splitK × 2 splitKV × 3 chunkings (incl. 1-by-1 decode) = 90 configs
  for cLen in [63, 64, 65] do
    let rem := 70 - cLen
    let chunkOpts : Array (List Nat) := #[[rem], [2, rem - 2], List.replicate rem 1]
    for b in batches do
      for sk in splitKs do
        for skv in splitKVs do
          let chunks := chunkOpts[idx % chunkOpts.size]!
          let ps := pageSizes[idx % pageSizes.length]!
          let tier := tiers[(idx / 3) % tiers.length]!
          let nt := [1, 2, 4, 8][idx % 4]!
          cases := cases.push ⟨{ batchSize := b, prefillChunks := chunks, cacheLen := cLen, pageSize := ps, splitK := sk, splitKV := skv, nThreads := nt, simdTier := tier }, true⟩
          idx := idx + 1
  -- Group 5: Full Cartesian product at 2nd-block tail (`cacheLen = 69`, attending over all 70 = 64+6 KV entries):
  --   5 B × 3 splitK × 2 splitKV × 3 pageSize × 3 simdTier × 4 nThreads = 1,080 distinct configs!
  for b in batches do
    for sk in splitKs do
      for skv in splitKVs do
        for ps in pageSizes do
          for tier in tiers do
            for nt in [1, 2, 4, 8] do
              cases := cases.push ⟨{ batchSize := b, prefillChunks := [1], cacheLen := 69, pageSize := ps, splitK := sk, splitKV := skv, nThreads := nt, simdTier := tier }, true⟩
  return cases

/-- Greedy Longest-Processing-Time-First (LPT) assignment of sweep cases across `nWorkers` tasks. -/
private def partitionLPT (cases : Array SweepCase) (nWorkers : Nat) : Array (Array SweepCase) := Id.run do
  let sorted := cases.qsort fun a b => caseCost a > caseCost b
  let mut bins : Array (Nat × Array SweepCase) := Array.replicate nWorkers (0, #[])
  for sc in sorted do
    let mut bestIdx := 0
    let mut bestLoad := bins[0]!.1
    for w in [1:nWorkers] do
      if bins[w]!.1 < bestLoad then
        bestIdx := w
        bestLoad := bins[w]!.1
    let (load, arr) := bins[bestIdx]!
    bins := bins.set! bestIdx (load + caseCost sc, arr.push sc)
  return bins.map Prod.snd

private def evalSweepCase (refs8 : Array ForwardOutput) (prefByLen : Array (Nat × Array ForwardOutput))
    (sc : SweepCase) : Nat × Nat := Id.run do
  let cfg := sc.cfg
  let batchPrompts := prompts8.extract 0 cfg.batchSize
  if !sc.usePrefixCache then
    let outs := forwardConfigured miniWeights cfg batchPrompts 70
    if outs.size != cfg.batchSize then return (1, 1)
    let mut diffs := 0
    let mut nonFin := 0
    for b in [0:cfg.batchSize] do
      let got := outs[b]!
      let ref := refs8[b]!
      diffs := diffs + countMatDiffs got.hidden ref.hidden + countMatDiffs got.logits ref.logits +
        countMatDiffs got.probs ref.probs + countTokDiffs got.nextTokens ref.nextTokens +
        countKvDiffs got.kvCache ref.kvCache
      if !checkOutputFiniteAndCanonical got miniCfg.vocabSize then nonFin := nonFin + 1
    return (diffs, nonFin)
  else
    let prefOuts := (prefByLen.find? (fun p => p.1 == cfg.cacheLen)).get!.2
    let prefKvs := Array.ofFn (n := cfg.batchSize) fun b => prefOuts[b.val]!.kvCache
    let sufOuts := forwardFromPrefixCache miniWeights cfg batchPrompts prefKvs cfg.cacheLen 70
    if sufOuts.size != cfg.batchSize then return (1, 1)
    let mut diffs := 0
    let mut nonFin := 0
    for b in [0:cfg.batchSize] do
      let pref := prefOuts[b]!
      let suf := sufOuts[b]!
      let ref := refs8[b]!
      let fullHidden := pref.hidden ++ suf.hidden
      let fullLogits := pref.logits ++ suf.logits
      let fullProbs := pref.probs ++ suf.probs
      let fullToks := pref.nextTokens ++ suf.nextTokens
      diffs := diffs + countMatDiffs fullHidden ref.hidden + countMatDiffs fullLogits ref.logits +
        countMatDiffs fullProbs ref.probs + countTokDiffs fullToks ref.nextTokens +
        countKvDiffs suf.kvCache ref.kvCache
      if !checkOutputFiniteAndCanonical suf miniCfg.vocabSize then nonFin := nonFin + 1
    return (diffs, nonFin)

private def runQuantSplitKChecks : IO Unit := do
  let mkMatI8 (r c seed : Nat) : TensorI8 :=
    ⟨Shape.mat r c, Array.ofFn (n := r * c) fun i => UInt8.ofNat ((seed * 29 + i.val * 13 + 7) % 120), by simp [Shape.mat, Shape.numel]⟩
  let mkMatFP8 (r c seed : Nat) : TensorFP8 :=
    let vals : Array UInt8 := #[0x30, 0x34, 0x38, 0x3C, 0xB0, 0xB4, 0xB8, 0x2C]
    ⟨Shape.mat r c, Array.ofFn (n := r * c) fun i => vals[(seed + i.val * 5) % vals.size]!, by simp [Shape.mat, Shape.numel]⟩
  let scale : UInt32 := 0x3C23_D70A -- 0.01f
  let lwI8 : QuantLayerWeightsI8 :=
    { attnNorm := synthVecNorm miniCfg.dModel 101, actInvScale := 0x4120_0000,
      wq := ⟨mkMatI8 16 16 1, scale⟩, wk := ⟨mkMatI8 16 16 2, scale⟩, wv := ⟨mkMatI8 16 16 3, scale⟩,
      wo := ⟨mkMatI8 16 16 4, scale⟩, ffnNorm := synthVecNorm miniCfg.dModel 102,
      wGate := ⟨mkMatI8 32 16 5, scale⟩, wUp := ⟨mkMatI8 32 16 6, scale⟩, wDown := ⟨mkMatI8 16 32 7, scale⟩ }
  let lwFP8 : QuantLayerWeightsFP8 :=
    { wq := ⟨mkMatFP8 16 16 1, scale⟩, wk := ⟨mkMatFP8 16 16 2, scale⟩, wv := ⟨mkMatFP8 16 16 3, scale⟩,
      wo := synthMatF32 16 16 105, wGate := ⟨mkMatFP8 32 16 5, scale⟩, wUp := ⟨mkMatFP8 32 16 6, scale⟩,
      wDown := synthMatF32 16 32 109 }
  let hVec : Array UInt32 := Array.ofFn (n := 16) fun i => synthWeight 77 i.val
  let xFP8 : Array UInt8 := Array.ofFn (n := 16) fun i => #[0x38, 0xB8, 0x34, 0x3C][i.val % 4]!
  let emptyC := emptyKvCacheLayer miniCfg.nKvHeads
  let partsD : List (List Nat) := [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15]]
  let partsF : List (List Nat) := [[31, 30, 29, 28, 27, 26, 25, 24], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22],
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]]
  let refI8 := forwardQuantLayerI8 miniCfg lwI8 none none 1 hVec emptyC 0
  let gotI8 := forwardQuantLayerI8 miniCfg lwI8 (some partsD) (some partsF) 2 hVec emptyC 0
  let refFP8 := forwardQuantLayerFP8 miniCfg lwFP8 none 1 xFP8 xFP8 hVec emptyC 0
  let gotFP8 := forwardQuantLayerFP8 miniCfg lwFP8 (some partsD) 2 xFP8 xFP8 hVec emptyC 0
  if refI8.isNone || refI8 != gotI8 then
    throw <| IO.userError "Track B INT8 Quire Split-K invariance check failed!"
  if refFP8.isNone || refFP8 != gotFP8 then
    throw <| IO.userError "Track B FP8 Quire Split-K invariance check failed!"

def runSweepSuite : IO Unit := do
  validateAllMiniWeightsIngress
  runQuantSplitKChecks
  -- Precompute 8 canonical length-70 references in parallel
  let refTasks := Array.ofFn (n := 8) fun b => Task.spawn fun () => forwardSeq miniWeights prompts8[b.val]!
  let refs8 := refTasks.map Task.get
  for b in [0:8] do
    if !checkOutputFiniteAndCanonical refs8[b]! miniCfg.vocabSize then
      throw <| IO.userError s!"Canonical forwardSeq produced non-finite or non-canonical output on prompt {b}"
    if refs8[b]!.logits.size != 70 || refs8[b]!.nextTokens.size != 70 then
      throw <| IO.userError s!"Canonical forwardSeq output size mismatch on prompt {b}"
  -- Derive canonical prefix-cache references for all 8 non-zero unaligned cacheLens & cross-verify causal prefix equivalence on prompt 0
  let nzCacheLens : Array Nat := #[1, 7, 13, 31, 63, 64, 65, 69]
  let prefByLen : Array (Nat × Array ForwardOutput) :=
    nzCacheLens.map fun cLen => (cLen, refs8.map fun r => sliceForwardOutput r cLen)
  let prefVerifyTasks := nzCacheLens.map fun cLen =>
    Task.spawn fun () =>
      let direct := forwardSeq miniWeights (promptSlice prompts8[0]! 0 cLen)
      let sliced := sliceForwardOutput refs8[0]! cLen
      countMatDiffs direct.hidden sliced.hidden + countMatDiffs direct.logits sliced.logits +
        countMatDiffs direct.probs sliced.probs + countTokDiffs direct.nextTokens sliced.nextTokens +
        countKvDiffs direct.kvCache sliced.kvCache
  for t in prefVerifyTasks do
    if t.get != 0 then
      throw <| IO.userError "Causal prefix-cache slice mismatch on prompt 0!"
  let cases := buildSweepCases
  if cases.size < 1000 then
    throw <| IO.userError s!"Expected >= 1000 sweep configs, got {cases.size}"
  -- Verify every configuration in the sweep is strictly distinct
  let distinctCount := (cases.toList.map (·.cfg)).eraseDups.length
  if distinctCount < 1000 then
    throw <| IO.userError s!"Expected >= 1000 distinct ExecConfigs, got {distinctCount}"
  -- Dispatch all configs across 64 LPT-balanced worker tasks
  let nWorkers := 64
  let bins := partitionLPT cases nWorkers
  let workerTasks := Array.ofFn (n := nWorkers) fun w => Task.spawn fun () => Id.run do
    let mut diffs := 0
    let mut nonFin := 0
    for sc in bins[w.val]! do
      let (d, nf) := evalSweepCase refs8 prefByLen sc
      diffs := diffs + d
      nonFin := nonFin + nf
    return (diffs, nonFin)
  let mut totalDiffs := 0
  let mut totalNonFin := 0
  for t in workerTasks do
    let (d, nf) := t.get
    totalDiffs := totalDiffs + d
    totalNonFin := totalNonFin + nf
  if totalDiffs != 0 || totalNonFin != 0 then
    throw <| IO.userError s!"Sweep FAILED: totalDiffs={totalDiffs}, totalNonFin={totalNonFin} across {cases.size} configs"
  let sampleToks := (refs8[0]!.nextTokens.extract 64 70).toList
  IO.println s!"PASS: 2-layer Llama Transformer (dModel=16, nHeads=2, headDim=8, dFfn=32, vocab=32, seqLen=70 = 64+6 KV blocks): {cases.size} configs ({distinctCount} distinct ExecConfigs) = 0 bit diffs, 0 non-finite/non-canonical outputs, 21/21 TensorBlobV1 flags=0x03 ingress + flags=0x02 rejections, Track B INT8+FP8 Quire Split-K = 0 bit diffs, tail greedy tokens[64..70]={sampleToks}"

end Sweep

end IxCCTests.NN.CapstoneTests

def main : IO UInt32 := do
  IxCCTests.NN.CapstoneTests.runSweepSuite
  return 0
