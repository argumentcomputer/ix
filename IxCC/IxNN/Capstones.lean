/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxNN.Transformer
import IxCC.Sys.Thread.Model
import IxCC.X86.Spec.TsoReadOnly
import IxCC.X86.Exe.Thread.FpBridge
import IxCC.X86.ELFValidate
import IxCC.X86.Ct.Check
import IxCC.X86.Spec.NoStuck
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.Recheck.BinaryCert

/-!
# `IxNN.Capstones`: The 3 Locked `E9 09 [0x01, 0x00]` (`fpContract = 0x01`) Capstones

1. **`BatchThreadChunkInvariant`:** Bit-exact `Bits Format.binary32` logit/prob/KV/token
   equality across ANY `(B, prefillChunks, cacheLen, pageSize, splitK, splitKV, nThreads,
   simdTier)`, composed with `leftSplit_forkJoin_eq_seq`, `tso_readOnly_leftSplit_lift_soundness`,
   and Track B quantized quire Split-K invariance.
2. **`WholeNetFiniteNoNaN`:** Given committed `0xE9 14` `TensorBlobV1` weights (`flags = 0x03`)
   and layer-independent `FiniteBudget`, proves 100% of hidden states, KV cache, logits, and
   Softmax probs across ALL `L` layers are strictly finite (`¬isNaN`, `¬isInf`, `noSNaN`),
   `canonicalizeEgressF32 u = u` (0 runtime insns), and `quantizeI8`/`toInt64Exact32` `invalid = false`.
3. **`MachineRefinesSpec`:** Bundles `FpContract.ieeeRne1f80Det`, `FpBridge` 92/92 `ThreadShell`
   `MXCSR = 0x1F80`, `ELF.checkTextNoDeniedControl_sound`, `Ct.checkCtHwFpInstr_rejects_secret`,
   `NoStuck.zen5Erratum1625_no_faulting_fp_load`, and `Avx512.LeafKernel`.
4. **Non-Vacuity Witnesses:** `batchThreadChunkInvariant_nonvacuous`,
   `wholeNetFiniteNoNaN_nonvacuous`, `machineRefinesSpec_nonvacuous`.
-/

set_option autoImplicit false

namespace IxNN

open IEEEFloat X86Float IxFP.Spec IxFP.Word IxFP.Bridge
open IxFP.Transcendental IxFP.Transcendental.Domains
open IxNN.Attention

/-! ## Section 1: Capstone 1 — `BatchThreadChunkInvariant` -/

private theorem leftSplitFold_eq_sys {α : Type} (op : α → α → α) (zero : α) (f : List α → α) (mid : Nat → Nat)
    (hNil : f [] = zero) (hSing : ∀ x, f [x] = x) (hMid : ∀ n, 2 ≤ n → mid n = IxCC.Sys.Thread.leftSplitMid n)
    (hSplit : ∀ xs, 2 ≤ xs.length → f xs = op (f (xs.take (mid xs.length))) (f (xs.drop (mid xs.length)))) :
    ∀ xs, IxCC.Sys.Thread.leftSplitFold op zero xs = f xs := by
  have haux : ∀ (n : Nat) (xs : List α), xs.length ≤ n → IxCC.Sys.Thread.leftSplitFold op zero xs = f xs := by
    intro n; induction n with
    | zero => intro xs hx; cases xs with | nil => exact hNil.symm | cons _ _ => simp at hx
    | succ k ih =>
      intro xs hx; cases xs with
      | nil => exact hNil.symm
      | cons a rest => cases rest with
        | nil => exact (hSing a).symm
        | cons b rest' =>
          have h2 : 2 ≤ (a :: b :: rest').length := by simp
          have ⟨_, hlt, _⟩ := IxCC.Sys.Thread.leftSplitMid_spec h2; have hpos := IxCC.Sys.Thread.leftSplitMid_pos (a :: b :: rest').length
          have htLen := List.length_take_of_le (l := a :: b :: rest') (Nat.le_of_lt hlt)
          have hdLen : ((a :: b :: rest').drop (IxCC.Sys.Thread.leftSplitMid (a :: b :: rest').length)).length = (a :: b :: rest').length - IxCC.Sys.Thread.leftSplitMid (a :: b :: rest').length := List.length_drop
          rw [IxCC.Sys.Thread.leftSplitFold_split op zero (a :: b :: rest') h2, hSplit (a :: b :: rest') h2, hMid _ h2, ih _ (by omega), ih _ (by omega)]
  intro xs; exact haux xs.length xs (Nat.le_refl _)
theorem sysThreadLeftSplitFold_eq_ixnn {α : Type} (op : α → α → α) (zero : α) :
    ∀ (xs : List α), IxCC.Sys.Thread.leftSplitFold op zero xs = IxNN.leftSplitFold op zero xs :=
  leftSplitFold_eq_sys op zero (IxNN.leftSplitFold op zero) IxNN.leftSplitMid rfl (fun _ => rfl)
    (fun _ hn => let ⟨hp, hl, he⟩ := IxNN.leftSplitMid_spec hn; IxCC.Sys.Thread.leftSplitMid_unique hn hp hl he) (fun xs h2 => IxNN.leftSplitFold_split op zero xs h2)
theorem sysThreadLeftSplitFold_eq_attn {α : Type} (op : α → α → α) (zero : α) :
    ∀ (xs : List α), IxCC.Sys.Thread.leftSplitFold op zero xs = IxNN.Attention.leftSplitFold op zero xs :=
  leftSplitFold_eq_sys op zero (IxNN.Attention.leftSplitFold op zero) IxNN.Attention.leftSplitMid rfl (fun _ => rfl)
    (fun _ hn => let ⟨hp, hl, he⟩ := IxNN.Attention.leftSplitMid_spec hn; IxCC.Sys.Thread.leftSplitMid_unique hn hp hl he) (fun xs h2 => IxNN.Attention.leftSplitFold_split op zero xs h2)
private theorem sysThreadLeftSplitFold_eq_rmsnorm {α : Type} (op : α → α → α) (zero : α) :
    ∀ (xs : List α), IxCC.Sys.Thread.leftSplitFold op zero xs = RMSNorm.leftSplitFold op zero xs :=
  leftSplitFold_eq_sys op zero (RMSNorm.leftSplitFold op zero) RMSNorm.leftSplitMid rfl (fun _ => rfl)
    (fun _ hn => let ⟨hp, hl, he⟩ := RMSNorm.leftSplitMid_spec hn; IxCC.Sys.Thread.leftSplitMid_unique hn hp hl he) (fun xs h2 => RMSNorm.leftSplitFold_split op zero xs h2)
private theorem sysLeftSplitFold_zero_indep {α : Type} (op : α → α → α) (z₁ z₂ : α) :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → 1 ≤ xs.length → IxCC.Sys.Thread.leftSplitFold op z₁ xs = IxCC.Sys.Thread.leftSplitFold op z₂ xs
  | _, [], _, h1 => by simp at h1
  | _, [_], _, _ => rfl
  | 0, _ :: _ :: _, hn, _ => by simp at hn
  | k + 1, a :: b :: rest, hn, _ => by
    have h2 : 2 ≤ (a :: b :: rest).length := by simp
    have ⟨_, hlt, _⟩ := IxCC.Sys.Thread.leftSplitMid_spec h2; have hpos := IxCC.Sys.Thread.leftSplitMid_pos (a :: b :: rest).length
    have htLen := List.length_take_of_le (l := a :: b :: rest) (Nat.le_of_lt hlt)
    have hdLen : ((a :: b :: rest).drop (IxCC.Sys.Thread.leftSplitMid (a :: b :: rest).length)).length = (a :: b :: rest).length - IxCC.Sys.Thread.leftSplitMid (a :: b :: rest).length := List.length_drop
    rw [IxCC.Sys.Thread.leftSplitFold_split op z₁ _ h2, IxCC.Sys.Thread.leftSplitFold_split op z₂ _ h2,
        sysLeftSplitFold_zero_indep op z₁ z₂ k _ (by omega) (by omega), sysLeftSplitFold_zero_indep op z₁ z₂ k _ (by omega) (by omega)]

/-- **Capstone 1 — `BatchThreadChunkInvariant` (`E9 09 [0x01, 0x00]`):**
Bit-exact `Bits Format.binary32` logit, probability, hidden-state, KV-cache, and greedy next-token
equality across ANY `(B, prefillChunks, cacheLen, pageSize, splitK, splitKV, nThreads, simdTier)`! -/
theorem BatchThreadChunkInvariant (w : TransformerWeights) (hw : WeightsShapeOk w)
    (cfg₁ cfg₂ : ExecConfig) (prompts : Array (Array Nat)) (totalLen b : Nat) (hb : b < prompts.size) :
    (∃ (h₁ : b < (forwardConfigured w cfg₁ prompts totalLen).size) (h₂ : b < (forwardConfigured w cfg₂ prompts totalLen).size),
      let o₁ := (forwardConfigured w cfg₁ prompts totalLen)[b]'h₁; let o₂ := (forwardConfigured w cfg₂ prompts totalLen)[b]'h₂
      let ref := forwardSeq w (promptSlice (prompts[b]'hb) 0 totalLen)
      o₁ = ref ∧ o₂ = ref ∧ o₁ = o₂ ∧ o₁.logits.map (Array.map fromBits32) = o₂.logits.map (Array.map fromBits32) ∧
      o₁.probs.map (Array.map fromBits32) = o₂.probs.map (Array.map fromBits32) ∧ o₁.nextTokens = o₂.nextTokens) ∧
    (∀ (prefixKvs : Array KvCache) (cacheLen : Nat),
      cacheLen ≤ totalLen → (hSz : prefixKvs.size = prompts.size) →
      (∀ b' (hb' : b' < prefixKvs.size), KvCacheValid w.cfg (prefixKvs[b']'hb') w.cfg.nLayers cacheLen) →
      prefixKvs[b]'(by omega) = (forwardSeq w (promptSlice (prompts[b]'hb) 0 cacheLen)).kvCache →
      let prefOut := forwardSeq w (promptSlice (prompts[b]'hb) 0 cacheLen); let fullOut := forwardSeq w (promptSlice (prompts[b]'hb) 0 totalLen)
      ∃ hSize : b < (forwardFromPrefixCache w cfg₁ prompts prefixKvs cacheLen totalLen).size,
        let sufOut := (forwardFromPrefixCache w cfg₁ prompts prefixKvs cacheLen totalLen)[b]'hSize
        prefOut.hidden ++ sufOut.hidden = fullOut.hidden ∧ prefOut.logits ++ sufOut.logits = fullOut.logits ∧
        prefOut.probs ++ sufOut.probs = fullOut.probs ∧ prefOut.nextTokens ++ sufOut.nextTokens = fullOut.nextTokens ∧ sufOut.kvCache = fullOut.kvCache) ∧
    (∀ {n : Nat} {ro : Nat → Prop} {σ : Type} (sys : IxCC.Sys.Thread.ParSystem n ro σ)
      {initMem : IxCC.Sys.Thread.Mem} {steps : Fin n → Nat} (_ : sys.TerminatesIn initMem steps)
      {sched : IxCC.Sys.Thread.Schedule n} (_ : IxCC.Sys.Thread.ParSystem.Completes steps sched)
      (extractF32 : Fin n → σ → IxCC.Sys.Thread.Mem → UInt32)
      (_ : ∀ i s m₁ m₂, IxCC.Sys.Thread.MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ → extractF32 i s m₁ = extractF32 i s m₂)
      (subF32 : Fin n → UInt32) (_ : ∀ i : Fin n, let p := sys.isolatedRun initMem i (steps i); extractF32 i p.1 p.2 = subF32 i),
      let final := sys.runSchedule (sys.initState initMem) sched
      IxCC.Sys.Thread.bottomUpLeftSplit add32v f32NegZero (List.ofFn fun i => extractF32 i (final.locals i) final.mem) = IxNN.leftSplitFold add32v f32NegZero (List.ofFn subF32)) ∧
    (∀ {n : Nat} {ro : Nat → Prop} {σ : Type} (sys : IxCC.X86.Spec.TsoReadOnly.TsoSystem n ro σ)
      {initMem : IxCC.Sys.Thread.Mem} {steps : Fin n → Nat} (_ : sys.toParSystem.TerminatesIn initMem steps)
      {trace : List (IxCC.X86.Spec.TsoReadOnly.TsoEvent n)}
      (_ : IxCC.Sys.Thread.ParSystem.Completes steps (IxCC.X86.Spec.TsoReadOnly.extractSchedule trace))
      (_ : IxCC.X86.Spec.TsoReadOnly.AllDrained (IxCC.X86.Spec.TsoReadOnly.runTso sys (sys.initState initMem) trace))
      (extractF32 : Fin n → σ → IxCC.Sys.Thread.Mem → UInt32)
      (_ : ∀ i s m₁ m₂, IxCC.Sys.Thread.MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ → extractF32 i s m₁ = extractF32 i s m₂)
      (subF32 : Fin n → UInt32) (_ : ∀ i : Fin n, let p := sys.toParSystem.isolatedRun initMem i (steps i); extractF32 i p.1 p.2 = subF32 i)
      (extractAttn : Fin n → σ → IxCC.Sys.Thread.Mem → AttnBlockStats)
      (_ : ∀ i s m₁ m₂, IxCC.Sys.Thread.MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ → extractAttn i s m₁ = extractAttn i s m₂)
      (subAttn : Fin n → AttnBlockStats) (_ : ∀ i : Fin n, let p := sys.toParSystem.isolatedRun initMem i (steps i); extractAttn i p.1 p.2 = subAttn i),
      let final := IxCC.X86.Spec.TsoReadOnly.runTso sys (sys.initState initMem) trace
      IxCC.Sys.Thread.bottomUpLeftSplit add32v f32NegZero (List.ofFn fun i => extractF32 i (final.locals i) final.mem) = IxNN.leftSplitFold add32v f32NegZero (List.ofFn subF32) ∧
      IxCC.Sys.Thread.bottomUpLeftSplit combineSoftmaxPair (emptyAttnBlockStats w.cfg.headDim) (List.ofFn fun i => extractAttn i (final.locals i) final.mem) =
        IxNN.Attention.leftSplitFold combineSoftmaxPair (emptyAttnBlockStats w.cfg.headDim) (List.ofFn subAttn)) ∧
    (∀ (qlw : QuantLayerWeightsI8) (partsD partsF : List (List Nat)) (splitKV : Nat)
      (_ : partsD.flatten.Perm (List.range w.cfg.dModel)) (_ : partsF.flatten.Perm (List.range w.cfg.dFfn)) (h : Array UInt32) (cache : KvCacheLayer) (pos : Nat),
      forwardQuantLayerI8 w.cfg qlw (some partsD) (some partsF) splitKV h cache pos = forwardQuantLayerI8 w.cfg qlw none none 1 h cache pos) ∧
    (∀ (qlw : QuantLayerWeightsFP8) (partsD : List (List Nat)) (splitKV : Nat) (_ : partsD.flatten.Perm (List.range w.cfg.dModel))
      (xA xF : Array UInt8) (hRes : Array UInt32) (cache : KvCacheLayer) (pos : Nat),
      forwardQuantLayerFP8 w.cfg qlw (some partsD) splitKV xA xF hRes cache pos = forwardQuantLayerFP8 w.cfg qlw none 1 xA xF hRes cache pos) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, heq₁⟩ := forwardConfigured_eq_forwardSeq w hw cfg₁ prompts totalLen b hb
    obtain ⟨h₂, heq₂⟩ := forwardConfigured_eq_forwardSeq w hw cfg₂ prompts totalLen b hb
    have heq := heq₁.trans heq₂.symm
    exact ⟨h₁, h₂, heq₁, heq₂, heq, congrArg (fun o => o.logits.map (Array.map fromBits32)) heq, congrArg (fun o => o.probs.map (Array.map fromBits32)) heq, congrArg ForwardOutput.nextTokens heq⟩
  · intro prefixKvs cacheLen hLe hSz hVal hEq; exact forwardFromPrefixCache_eq_forwardSeq w hw cfg₁ prompts prefixKvs cacheLen totalLen b hb hLe hSz hVal hEq
  · intro n ro σ sys initMem steps hterm sched hcomp extractF32 hExt subF32 hSeq
    have h := IxCC.Sys.Thread.leftSplit_forkJoin_eq_seq sys add32v f32NegZero hterm hcomp extractF32 hExt subF32 hSeq; rwa [sysThreadLeftSplitFold_eq_ixnn] at h
  · intro n ro σ sys initMem steps hterm trace hcomp hdrained extractF32 hExtF subF32 hSeqF extractAttn hExtA subAttn hSeqA
    have hF := IxCC.X86.Spec.TsoReadOnly.tso_readOnly_leftSplit_lift_soundness sys add32v f32NegZero hterm hcomp hdrained extractF32 hExtF subF32 hSeqF
    have hA := IxCC.X86.Spec.TsoReadOnly.tso_readOnly_leftSplit_lift_soundness sys combineSoftmaxPair (emptyAttnBlockStats w.cfg.headDim) hterm hcomp hdrained extractAttn hExtA subAttn hSeqA
    rw [sysThreadLeftSplitFold_eq_ixnn] at hF; rw [sysThreadLeftSplitFold_eq_attn] at hA; exact ⟨hF, hA⟩
  · intro qlw partsD partsF splitKV hPD hPF h cache pos; exact forwardQuantLayerI8_splitK_invariant w.cfg qlw partsD partsF splitKV hw.hDModelEq hPD hPF h cache pos
  · intro qlw partsD splitKV hPD xA xF hRes cache pos; exact forwardQuantLayerFP8_splitK_invariant w.cfg qlw partsD splitKV hPD xA xF hRes cache pos

/-! ## Section 2: Exact On-Grid Power-of-2 Finiteness & Layer-Independent `RMSNorm` Reset -/

private abbrev P2B (u : UInt32) (E : Nat) : Prop := isFiniteF32 u ∧ (ratOf u).abs ≤ (2 : Rat) ^ (E : Int)
private abbrev VecP2B (v : Array UInt32) (E : Nat) : Prop := ∀ x ∈ v.toList, P2B x E
private abbrev VecNatP2B (v : Array UInt32) (m E : Nat) : Prop := ∀ x ∈ v.toList, isFiniteF32 x ∧ (ratOf x).abs ≤ (m : Rat) * (2 : Rat) ^ (E : Int)

private theorem two_zpow_pos (k : Int) : (0 : Rat) < (2 : Rat) ^ k := RatPow.two_zpow_pos k
private theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := RatPow.two_zpow_le_iff.mpr h
private theorem two_mul_zpow (k : Int) : (2 : Rat) * (2 : Rat) ^ k = (2 : Rat) ^ (1 + k) := by have h := two_zpow_mul 1 k; rwa [show (2 : Rat) ^ (1 : Int) = 2 from rfl] at h
private theorem zpow_add_self (k : Int) : (2 : Rat) ^ k + (2 : Rat) ^ k = (2 : Rat) ^ (1 + k) := by have := two_mul_zpow k; grind
private theorem nat_le_two_zpow {n k : Nat} (h : n ≤ 2 ^ k) : (n : Rat) ≤ (2 : Rat) ^ (k : Int) := by rw [← RatPow.natCast_two_pow k]; exact Rat.natCast_le_natCast.mpr h
private theorem ratOf_posZero : ratOf 0x0000_0000 = 0 := by have hd : decode (fromBits32 0x0000_0000) = .finite false 0 0 := (by decide); unfold ratOf; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
private theorem ratOf_negZero : ratOf 0x8000_0000 = 0 := by have hd : decode (fromBits32 0x8000_0000) = .finite true 0 0 := (by decide); unfold ratOf; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
private theorem natMul_zpow_abs_le_pow127 {m : Nat} {Q : Int} (hSum : (m : Rat) * (2 : Rat) ^ Q ≤ (2 : Rat) ^ (127 : Int)) :
    ((m : Rat) * (2 : Rat) ^ Q).abs ≤ (2 : Rat) ^ (127 : Int) := by rw [Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (two_zpow_pos Q)))]; exact hSum
private theorem p2b_mono {u : UInt32} {A B : Nat} (h : P2B u A) (hAB : A ≤ B) : P2B u B := ⟨h.1, Rat.le_trans h.2 (two_zpow_le (by omega))⟩
private theorem p2b_negZero (E : Nat) : P2B Attention.f32NegZero E := ⟨by decide, by change (ratOf 0x8000_0000).abs ≤ _; rw [ratOf_negZero, Rat.abs_zero]; exact Rat.le_of_lt (two_zpow_pos E)⟩
private theorem vecP2B_get {v : Array UInt32} {E : Nat} (hv : VecP2B v E) (i : Nat) (hi : i < v.size) : P2B (v[i]'hi) E := hv _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
private theorem vecP2B_extract {v : Array UInt32} {E : Nat} (hv : VecP2B v E) (lo hi : Nat) : VecP2B (v.extract lo hi) E := by
  intro x hx; obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hx
  have hlt : i < (v.extract lo hi).size := by rw [← Array.length_toList]; exact hi'
  rw [Array.getElem_toList, Array.getElem_extract]; exact vecP2B_get hv _ (by rw [Array.size_extract] at hlt; omega)
private theorem vecP2B_ofFn {n E : Nat} {f : Fin n → UInt32} (hf : ∀ i : Fin n, P2B (f i) E) : VecP2B (Array.ofFn f) E := by
  intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; rw [Array.getElem_toList, Array.getElem_ofFn]; exact hf ⟨i, by simpa using hi⟩
private theorem vecP2B_concatRows {rows : Array (Array UInt32)} {E : Nat} (h : ∀ r ∈ rows.toList, VecP2B r E) : VecP2B (Elemwise.concatRowsF32 rows) E := by
  have hFold : ∀ (ls : List (Array UInt32)) (acc : Array UInt32), VecP2B acc E → (∀ r ∈ ls, VecP2B r E) → VecP2B (ls.foldl (· ++ ·) acc) E := by
    intro ls; induction ls with
    | nil => intro acc ha _; exact ha
    | cons r rest ih =>
      intro acc ha hr; simp only [List.foldl_cons]
      refine ih (acc ++ r) (fun x hx => ?_) (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr'))
      rw [Array.toList_append, List.mem_append] at hx; rcases hx with h1 | h2
      · exact ha x h1
      · exact hr r List.mem_cons_self x h2
  unfold Elemwise.concatRowsF32; rw [← Array.foldl_toList]; exact hFold rows.toList #[] (fun _ hx => by simp at hx) h
private theorem exists_pow2_bracket {q : Rat} (h1 : (1 : Rat) < q) :
    ∀ (N : Nat), q ≤ (2 : Rat) ^ (N : Int) → ∃ k : Nat, k ≤ N ∧ (2 : Rat) ^ (k : Int) ≤ q ∧ q ≤ (2 : Rat) ^ ((k + 1 : Nat) : Int)
  | 0, hle => by exfalso; rw [show (2 : Rat) ^ ((0 : Nat) : Int) = 1 from rfl] at hle; grind
  | m + 1, hle => by
    by_cases hM : q ≤ (2 : Rat) ^ (m : Int)
    · obtain ⟨k, hk, hlo, hhi⟩ := exists_pow2_bracket h1 m hM; exact ⟨k, by omega, hlo, hhi⟩
    · exact ⟨m, by omega, by grind, hle⟩
private theorem rat_abs_le_of_sq_le {x b : Rat} (hb : 0 ≤ b) (hsq : x * x ≤ b * b) : x.abs ≤ b := by
  have hxa : x.abs * x.abs = x * x := by
    by_cases h : 0 ≤ x
    · rw [Rat.abs_of_nonneg h]
    · rw [rat_abs_of_neg (by grind)]; grind
  by_cases hlt : b < x.abs
  · exfalso; have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hb; have h2 : 0 < (x.abs - b) * x.abs := Rat.mul_pos (by grind) (by grind); grind
  · grind
private theorem fromBits32_div32v (a b : UInt32) :
    fromBits32 (div32v a b) = (IEEEFloat.Spec.div x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  simpa [div32v, toBits32_fromBits32, fromBits32_toBits32] using congrArg (fun p => fromBits32 p.1) (div32_eq_spec (fromBits32 a) (fromBits32 b))
private theorem div32v_interval {a b : UInt32} {A B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hbNe : ratOf b ≠ 0)
    (hAg : OnGrid Format.binary32 A) (hBg : OnGrid Format.binary32 B) (hAmax : A.abs ≤ (2 : Rat) ^ (127 : Int)) (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int))
    (hLo : A ≤ ratOf a / ratOf b) (hHi : ratOf a / ratOf b ≤ B) : isFiniteF32 (div32v a b) ∧ A ≤ ratOf (div32v a b) ∧ ratOf (div32v a b) ≤ B := by
  have hb0 : (fromBits32 b).isZero = false := by
    cases hz : (fromBits32 b).isZero
    · rfl
    · exfalso; unfold Bits.isZero at hz; unfold ratOf at hbNe
      cases hd : decode (fromBits32 b) with
      | nan _ _ => rw [hd] at hz; simp [Value.isZero, Value.cls] at hz; split at hz <;> cases hz
      | inf _ => rw [hd] at hz; simp [Value.isZero, Value.cls] at hz
      | finite s be m =>
        rw [hd] at hz hbNe
        by_cases hbe : be = 0 <;> by_cases hm : m = 0 <;> simp [Value.isZero, Value.cls, hbe, hm] at hz
        simp [hbe, hm, Value.rat, Value.toRat?, Value.sig, Value.signRat] at hbNe
  unfold isFiniteF32 ratOf; rw [fromBits32_div32v, SSE.div_finite ha hb hb0]; exact spec_finite_interval hAg hBg hAmax hBmax hLo hHi _
private theorem ofInt32_nat_exact {n : Nat} (hnMax : n ≤ 2 ^ 24) : isFiniteF32 (ofInt32 (Int.ofNat n)).1 ∧ ratOf (ofInt32 (Int.ofNat n)).1 = (n : Rat) := by
  have hbits : fromBits32 (ofInt32 (Int.ofNat n)).1 = (IEEEFloat.Spec.finite Format.binary32 .nearestEven (n : Rat) false).1 := by
    unfold ofInt32 constsF32; have h := congrArg Prod.fst (X86Float.Fast.ofIntU_eq good_f32 .nearestEven (Int.ofNat n))
    rw [IEEEFloat.Ref.ofInt_eq_spec, SSE.ofInt_eq_finite] at h; apply BitVec.eq_of_toNat_eq
    have htn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at htn
    change ((X86Float.Fast.ofIntU Format.binary32 (IEEEFloat.Fast.Consts.of Format.binary32) .nearestEven (Int.ofNat n)).1.toUInt32).toNat = _
    rw [UInt64.toNat_toUInt32]; exact htn
  have hGrid : OnGrid Format.binary32 (n : Rat) := by
    by_cases hlt : n < 2 ^ 24
    · exact onGrid_nat_le_pow24 hlt
    · have : n = 2 ^ 24 := by omega
      subst this; rw [RatPow.natCast_two_pow 24]; exact onGrid_two_zpow 24 (by decide)
  have hMax : ((n : Rat)).abs ≤ (2 : Rat) ^ (127 : Int) := by rw [Rat.abs_of_nonneg Rat.natCast_nonneg]; exact Rat.le_trans (nat_le_two_zpow hnMax) (two_zpow_le (by decide))
  have hInt := spec_finite_interval hGrid hGrid hMax hMax Rat.le_refl Rat.le_refl false
  unfold isFiniteF32 ratOf; rw [hbits]; exact ⟨hInt.1, by grind⟩

private theorem add32v_abs_bound {a b : UInt32} {B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hBg : OnGrid Format.binary32 B)
    (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int)) (hLe : (ratOf a + ratOf b).abs ≤ B) : isFiniteF32 (add32v a b) ∧ (ratOf (add32v a b)).abs ≤ B :=
  let ⟨hLo, hHi⟩ := rat_abs_le_iff.mp hLe; let h := add32v_interval ha hb (Grid.onGrid_neg.mpr hBg) hBg (by rw [Rat.abs_neg]; exact hBmax) hBmax hLo hHi; ⟨h.1, rat_abs_le_iff.mpr h.2⟩
private theorem sub32v_abs_bound {a b : UInt32} {B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hBg : OnGrid Format.binary32 B)
    (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int)) (hLe : (ratOf a - ratOf b).abs ≤ B) : isFiniteF32 (sub32v a b) ∧ (ratOf (sub32v a b)).abs ≤ B :=
  let ⟨hLo, hHi⟩ := rat_abs_le_iff.mp hLe; let h := sub32v_interval ha hb (Grid.onGrid_neg.mpr hBg) hBg (by rw [Rat.abs_neg]; exact hBmax) hBmax hLo hHi; ⟨h.1, rat_abs_le_iff.mpr h.2⟩
private theorem mul32v_abs_bound {a b : UInt32} {B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hBg : OnGrid Format.binary32 B)
    (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int)) (hLe : (ratOf a * ratOf b).abs ≤ B) : isFiniteF32 (mul32v a b) ∧ (ratOf (mul32v a b)).abs ≤ B :=
  let ⟨hLo, hHi⟩ := rat_abs_le_iff.mp hLe; let h := mul32v_interval ha hb (Grid.onGrid_neg.mpr hBg) hBg (by rw [Rat.abs_neg]; exact hBmax) hBmax hLo hHi; ⟨h.1, rat_abs_le_iff.mpr h.2⟩
private theorem fma32v_abs_bound {a b c : UInt32} {B : Rat} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hc : isFiniteF32 c) (hBg : OnGrid Format.binary32 B)
    (hBmax : B.abs ≤ (2 : Rat) ^ (127 : Int)) (hLe : (ratOf a * ratOf b + ratOf c).abs ≤ B) : isFiniteF32 (fma32v a b c) ∧ (ratOf (fma32v a b c)).abs ≤ B :=
  let ⟨hLo, hHi⟩ := rat_abs_le_iff.mp hLe; let h := fma32v_interval ha hb hc (Grid.onGrid_neg.mpr hBg) hBg (by rw [Rat.abs_neg]; exact hBmax) hBmax hLo hHi; ⟨h.1, rat_abs_le_iff.mpr h.2⟩
private theorem mulPow2 {a b : UInt32} {A B C : Nat} (ha : P2B a A) (hb : P2B b B) (hAB : A + B ≤ C) (hC : C ≤ 127) : P2B (mul32v a b) C :=
  mul32v_abs_bound ha.1 hb.1 (onGrid_two_zpow (C : Int) (by omega)) (zpow_abs_le_pow127 (by omega))
    (by rw [rat_abs_mul]; exact Rat.le_trans (rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg ha.2 hb.2) (by rw [two_zpow_mul]; exact two_zpow_le (by omega)))
private theorem addPow2 {a b : UInt32} {A : Nat} (ha : P2B a A) (hb : P2B b A) (hA : A + 1 ≤ 127) : P2B (add32v a b) (A + 1) :=
  add32v_abs_bound ha.1 hb.1 (onGrid_two_zpow ((A + 1 : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by omega))
    (Rat.le_trans (rat_abs_add_le _ _) (by have h2 := zpow_add_self (A : Int); rw [show (1 : Int) + (A : Int) = ((A + 1 : Nat) : Int) by omega] at h2; have := ha.2; have := hb.2; grind))
private theorem subPow2 {a b : UInt32} {A : Nat} (ha : P2B a A) (hb : P2B b A) (hA : A + 1 ≤ 127) : P2B (sub32v a b) (A + 1) :=
  sub32v_abs_bound ha.1 hb.1 (onGrid_two_zpow ((A + 1 : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by omega))
    (Rat.le_trans (by have := rat_abs_add_le (ratOf a) (-ratOf b); rw [Rat.abs_neg] at this; simpa [Rat.sub_eq_add_neg] using this)
      (by have h2 := zpow_add_self (A : Int); rw [show (1 : Int) + (A : Int) = ((A + 1 : Nat) : Int) by omega] at h2; have := ha.2; have := hb.2; grind))
private theorem fmaNatStep {x y acc : UInt32} {a b m : Nat} (hm24 : m + 1 < 2 ^ 24)
    (hMax : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) ≤ (2 : Rat) ^ (127 : Int))
    (hx : P2B x a) (hy : P2B y b) (haccF : isFiniteF32 acc) (haccA : (ratOf acc).abs ≤ (m : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int))) :
    isFiniteF32 (fma32v x y acc) ∧ (ratOf (fma32v x y acc)).abs ≤ ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) := by
  have hP : (ratOf x * ratOf y).abs ≤ (2 : Rat) ^ (((a + b : Nat) : Int)) := by
    rw [rat_abs_mul]; exact Rat.le_trans (rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hx.2 hy.2) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
  exact fma32v_abs_bound hx.1 hy.1 haccF (onGrid_natMul_zpow (m + 1) ((a + b : Nat) : Int) hm24 (by omega)) (natMul_zpow_abs_le_pow127 hMax)
    (Rat.le_trans (rat_abs_add_le _ _) (by rw [Rat.natCast_add]; grind))

private theorem leftSplitFold_sys_nonneg_ge {Q : Int} {L : Rat} (hQ : -149 ≤ Q) (hLg : OnGrid Format.binary32 L) (hLmax : L.abs ≤ (2 : Rat) ^ (127 : Int)) :
    ∀ (n : Nat) (xs : List UInt32), xs.length ≤ n → xs.length < 2 ^ 24 → ((xs.length : Rat) * (2 : Rat) ^ Q ≤ (2 : Rat) ^ (127 : Int)) →
      (∀ u ∈ xs, isFiniteF32 u ∧ 0 ≤ ratOf u ∧ ratOf u ≤ (2 : Rat) ^ Q) →
      let s := IxCC.Sys.Thread.leftSplitFold add32v 0x0000_0000 xs
      isFiniteF32 s ∧ 0 ≤ ratOf s ∧ ratOf s ≤ (xs.length : Rat) * (2 : Rat) ^ Q ∧ ((∃ u ∈ xs, L ≤ ratOf u) → L ≤ ratOf s)
  | _, [], _, _, _, _ => by simp only [IxCC.Sys.Thread.leftSplitFold_nil]; exact ⟨by decide, by rw [ratOf_posZero]; exact Rat.le_refl, by rw [ratOf_posZero]; simp, fun ⟨_, h, _⟩ => by cases h⟩
  | _, [u], _, _, _, hall => by have ⟨hf, h0, hB⟩ := hall u List.mem_cons_self; simp only [IxCC.Sys.Thread.leftSplitFold_singleton]; exact ⟨hf, h0, by simpa using hB, fun ⟨v, hv, hL⟩ => by simp at hv; subst hv; exact hL⟩
  | 0, _ :: _ :: _, hn, _, _, _ => by simp at hn
  | k + 1, a :: b :: rest, hn, hlt24, hMax, hall => by
    have h2 : 2 ≤ (a :: b :: rest).length := by simp
    have ⟨_, hmidLt, _⟩ := IxCC.Sys.Thread.leftSplitMid_spec h2; have hmidPos := IxCC.Sys.Thread.leftSplitMid_pos (a :: b :: rest).length
    let mid := IxCC.Sys.Thread.leftSplitMid (a :: b :: rest).length
    have htLen : ((a :: b :: rest).take mid).length = mid := List.length_take_of_le (Nat.le_of_lt hmidLt)
    have hdLen : ((a :: b :: rest).drop mid).length = (a :: b :: rest).length - mid := List.length_drop
    have hPosB := Rat.le_of_lt (two_zpow_pos Q)
    have hL := leftSplitFold_sys_nonneg_ge hQ hLg hLmax k ((a :: b :: rest).take mid) (by omega) (by omega)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hPosB) hMax) (fun u hu => hall u (List.mem_of_mem_take hu))
    have hR := leftSplitFold_sys_nonneg_ge hQ hLg hLmax k ((a :: b :: rest).drop mid) (by omega) (by omega)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hPosB) hMax) (fun u hu => hall u (List.mem_of_mem_drop hu))
    dsimp only at hL hR ⊢; rw [IxCC.Sys.Thread.leftSplitFold_split add32v 0x0000_0000 (a :: b :: rest) h2]
    have hcast : (((a :: b :: rest).take mid).length : Rat) + (((a :: b :: rest).drop mid).length : Rat) = ((a :: b :: rest).length : Rat) := by
      rw [← Rat.natCast_add, htLen, hdLen, Nat.add_sub_of_le (Nat.le_of_lt hmidLt)]
    have hSumLe : ratOf (IxCC.Sys.Thread.leftSplitFold add32v 0x0000_0000 ((a :: b :: rest).take mid)) +
        ratOf (IxCC.Sys.Thread.leftSplitFold add32v 0x0000_0000 ((a :: b :: rest).drop mid)) ≤ ((a :: b :: rest).length : Rat) * (2 : Rat) ^ Q := by
      dsimp only [mid] at hL hR hcast; rw [← hcast, Rat.add_mul]; have := hL.2.2.1; have := hR.2.2.1; grind
    have hAdd := add32v_interval hL.1 hR.1 Grid.onGrid_zero (onGrid_natMul_zpow (a :: b :: rest).length Q hlt24 hQ)
      zero_abs_le_pow127 (natMul_zpow_abs_le_pow127 hMax) (by have := hL.2.1; have := hR.2.1; grind) hSumLe
    refine ⟨hAdd.1, hAdd.2.1, hAdd.2.2, fun ⟨u, hu, huL⟩ => ?_⟩
    have hu' : u ∈ (a :: b :: rest).take mid ∨ u ∈ (a :: b :: rest).drop mid := by rw [← List.mem_append, List.take_append_drop]; exact hu
    have hSumGe : L ≤ ratOf (IxCC.Sys.Thread.leftSplitFold add32v 0x0000_0000 ((a :: b :: rest).take mid)) +
        ratOf (IxCC.Sys.Thread.leftSplitFold add32v 0x0000_0000 ((a :: b :: rest).drop mid)) := by
      rcases hu' with hmL | hmR
      · have := hL.2.2.2 ⟨u, hmL, huL⟩; have := hR.2.1; grind
      · have := hR.2.2.2 ⟨u, hmR, huL⟩; have := hL.2.1; grind
    exact (add32v_interval hL.1 hR.1 hLg (onGrid_natMul_zpow (a :: b :: rest).length Q hlt24 hQ) hLmax (natMul_zpow_abs_le_pow127 hMax) hSumGe hSumLe).2.1
private theorem leftSplitFold_sys_abs_bound {Q : Int} (hQ : -149 ≤ Q) :
    ∀ (n : Nat) (xs : List UInt32), xs.length ≤ n → xs.length < 2 ^ 24 → ((xs.length : Rat) * (2 : Rat) ^ Q ≤ (2 : Rat) ^ (127 : Int)) →
      (∀ u ∈ xs, isFiniteF32 u ∧ (ratOf u).abs ≤ (2 : Rat) ^ Q) →
      isFiniteF32 (IxCC.Sys.Thread.leftSplitFold add32v f32NegZero xs) ∧ (ratOf (IxCC.Sys.Thread.leftSplitFold add32v f32NegZero xs)).abs ≤ (xs.length : Rat) * (2 : Rat) ^ Q
  | _, [], _, _, _, _ => by simp only [IxCC.Sys.Thread.leftSplitFold_nil]; exact ⟨by decide, by change (ratOf 0x8000_0000).abs ≤ _; rw [ratOf_negZero]; simp⟩
  | _, [u], _, _, _, hall => by have ⟨hf, ha⟩ := hall u List.mem_cons_self; simp only [IxCC.Sys.Thread.leftSplitFold_singleton]; exact ⟨hf, by simpa using ha⟩
  | 0, _ :: _ :: _, hn, _, _, _ => by simp at hn
  | k + 1, a :: b :: rest, hn, hlt24, hMax, hall => by
    have h2 : 2 ≤ (a :: b :: rest).length := by simp
    have ⟨_, hmidLt, _⟩ := IxCC.Sys.Thread.leftSplitMid_spec h2; have hmidPos := IxCC.Sys.Thread.leftSplitMid_pos (a :: b :: rest).length
    let mid := IxCC.Sys.Thread.leftSplitMid (a :: b :: rest).length
    have htLen : ((a :: b :: rest).take mid).length = mid := List.length_take_of_le (Nat.le_of_lt hmidLt)
    have hdLen : ((a :: b :: rest).drop mid).length = (a :: b :: rest).length - mid := List.length_drop
    have hPosQ := Rat.le_of_lt (two_zpow_pos Q)
    have hL := leftSplitFold_sys_abs_bound hQ k ((a :: b :: rest).take mid) (by omega) (by omega) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hPosQ) hMax) (fun u hu => hall u (List.mem_of_mem_take hu))
    have hR := leftSplitFold_sys_abs_bound hQ k ((a :: b :: rest).drop mid) (by omega) (by omega) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hPosQ) hMax) (fun u hu => hall u (List.mem_of_mem_drop hu))
    rw [IxCC.Sys.Thread.leftSplitFold_split add32v f32NegZero (a :: b :: rest) h2]
    have hcast : (((a :: b :: rest).take mid).length : Rat) + (((a :: b :: rest).drop mid).length : Rat) = ((a :: b :: rest).length : Rat) := by
      rw [← Rat.natCast_add, htLen, hdLen, Nat.add_sub_of_le (Nat.le_of_lt hmidLt)]
    exact add32v_abs_bound hL.1 hR.1 (onGrid_natMul_zpow (a :: b :: rest).length Q hlt24 hQ) (natMul_zpow_abs_le_pow127 hMax)
      (Rat.le_trans (rat_abs_add_le _ _) (by dsimp only [mid] at hL hR hcast; rw [← hcast, Rat.add_mul]; have := hL.2; have := hR.2; grind))

private theorem sumSqLaneAux_bounds (chunk : Array UInt32) (lane k : Nat) (hk : k ≤ 50) (hx : VecP2B chunk 50) :
    ∀ (m : Nat), m ≤ 16 →
      let s := RMSNorm.sumSqLaneAux chunk lane m 0x0000_0000
      isFiniteF32 s ∧ 0 ≤ ratOf s ∧ ratOf s ≤ (m : Rat) * (2 : Rat) ^ (100 : Int) ∧
      ((∃ t < m, ∃ hidx : lane + t * RMSNorm.K_TILE < chunk.size, (2 : Rat) ^ (k : Int) ≤ (ratOf (chunk[lane + t * RMSNorm.K_TILE]'hidx)).abs) → (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ ratOf s) := by
  intro m; induction m with
  | zero => intro _; simp only [RMSNorm.sumSqLaneAux]; exact ⟨by decide, by rw [ratOf_posZero]; exact Rat.le_refl, by rw [ratOf_posZero]; simp, fun ⟨_, ht, _⟩ => by omega⟩
  | succ m ih =>
    intro hm; have ih' := ih (by omega); dsimp only [RMSNorm.sumSqLaneAux]; split
    · rename_i hidx; have ⟨hxf, hxa⟩ := vecP2B_get hx _ hidx; let xv := ratOf (chunk[lane + m * RMSNorm.K_TILE]'hidx)
      have hsqEq : xv * xv = xv.abs * xv.abs := by
        rw [← rat_abs_mul, Rat.abs_of_nonneg (by
          by_cases h : 0 ≤ xv
          · exact Rat.mul_nonneg h h
          · have h2 := Rat.mul_nonneg (show 0 ≤ -xv by grind) (show 0 ≤ -xv by grind); rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h2)]
      have hSqLe : xv * xv ≤ (2 : Rat) ^ (100 : Int) := by rw [hsqEq]; have h1 := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hxa hxa; rwa [two_zpow_mul] at h1
      have hSq := mul32v_interval hxf hxf Grid.onGrid_zero (onGrid_two_zpow 100 (by decide)) zero_abs_le_pow127 (zpow_abs_le_pow127 (by decide)) (hsqEq ▸ Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg) hSqLe
      have hSumLe : ratOf (RMSNorm.sumSqLaneAux chunk lane m 0x0000_0000) + ratOf (mul32v (chunk[lane + m * RMSNorm.K_TILE]'hidx) (chunk[lane + m * RMSNorm.K_TILE]'hidx)) ≤ ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (100 : Int) := by
        rw [Rat.natCast_add]; have := ih'.2.2.1; have := hSq.2.2; grind
      have hMax : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (100 : Int) ≤ (2 : Rat) ^ (127 : Int) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 5) (by omega)) (Rat.le_of_lt (two_zpow_pos 100))) (by rw [two_zpow_mul]; exact two_zpow_le (by decide))
      have hAdd := add32v_interval ih'.1 hSq.1 Grid.onGrid_zero (onGrid_natMul_zpow (m + 1) 100 (by omega) (by decide))
        zero_abs_le_pow127 (natMul_zpow_abs_le_pow127 hMax) (by have := ih'.2.1; have := hSq.2.1; grind) hSumLe
      refine ⟨hAdd.1, hAdd.2.1, hAdd.2.2, fun ⟨t, ht, hti, hge⟩ => ?_⟩
      have hSumGe : (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ ratOf (RMSNorm.sumSqLaneAux chunk lane m 0x0000_0000) + ratOf (mul32v (chunk[lane + m * RMSNorm.K_TILE]'hidx) (chunk[lane + m * RMSNorm.K_TILE]'hidx)) := by
        by_cases htm : t < m
        · have := ih'.2.2.2 ⟨t, htm, hti, hge⟩; have := hSq.2.1; grind
        · have hteq : t = m := (by omega); subst hteq
          have hSqGe : (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ xv * xv := by rw [hsqEq]; have h1 := rat_mul_le_mul_nonneg (Rat.le_of_lt (two_zpow_pos k)) (Rat.le_of_lt (two_zpow_pos k)) hge hge; rwa [two_zpow_mul, show (k : Int) + (k : Int) = ((2 * k : Nat) : Int) by omega] at h1
          have hSq2 := mul32v_interval hxf hxf (onGrid_two_zpow ((2 * k : Nat) : Int) (by omega)) (onGrid_two_zpow 100 (by decide)) (zpow_abs_le_pow127 (by omega)) (zpow_abs_le_pow127 (by decide)) hSqGe hSqLe
          have := ih'.2.1; grind
      exact (add32v_interval ih'.1 hSq.1 (onGrid_two_zpow ((2 * k : Nat) : Int) (by omega)) (onGrid_natMul_zpow (m + 1) 100 (by omega) (by decide)) (zpow_abs_le_pow127 (by omega)) (natMul_zpow_abs_le_pow127 hMax) hSumGe hSumLe).2.1
    · rename_i hOut
      refine ⟨ih'.1, ih'.2.1, Rat.le_trans ih'.2.2.1 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (Rat.le_of_lt (two_zpow_pos 100))), fun ⟨t, ht, hti, hge⟩ => ?_⟩
      exact ih'.2.2.2 ⟨t, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (fun h => hOut (h ▸ hti)), hti, hge⟩
private theorem sumSqKTile16C256F32_ge_sq (x : Array UInt32) (hdMax : x.size ≤ 2 ^ 24) (hx : VecP2B x 50)
    (i : Nat) (hi : i < x.size) (k : Nat) (hk : k ≤ 50) (hge : (2 : Rat) ^ (k : Int) ≤ (ratOf (x[i]'hi)).abs) :
    let ss := RMSNorm.sumSqKTile16C256F32 x
    isFiniteF32 ss ∧ (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ ratOf ss ∧ ratOf ss ≤ (2 : Rat) ^ (124 : Int) := by
  have hChSpec : ∀ (ch : Array UInt32), ch.size ≤ 256 → VecP2B ch 50 →
      let s := RMSNorm.sumSqChunkKTile16F32 ch
      isFiniteF32 s ∧ 0 ≤ ratOf s ∧ ratOf s ≤ (2 : Rat) ^ (108 : Int) ∧
      ((∃ l < min RMSNorm.K_TILE ch.size, (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ ratOf (RMSNorm.sumSqLaneF32 ch l)) → (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ ratOf s) := by
    intro ch hChSz hChX; unfold RMSNorm.sumSqChunkKTile16F32; rw [← sysThreadLeftSplitFold_eq_rmsnorm]
    let lanes := (List.range (min RMSNorm.K_TILE ch.size)).map (RMSNorm.sumSqLaneF32 ch)
    have hLen : lanes.length ≤ 16 := by simp only [lanes, List.length_map, List.length_range, RMSNorm.K_TILE]; exact Nat.min_le_left 16 ch.size
    have hMax : (lanes.length : Rat) * (2 : Rat) ^ (104 : Int) ≤ (2 : Rat) ^ (108 : Int) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 4) hLen) (Rat.le_of_lt (two_zpow_pos 104))) (by rw [two_zpow_mul]; exact Rat.le_refl)
    have hF := leftSplitFold_sys_nonneg_ge (Q := 104) (by decide) (onGrid_two_zpow ((2 * k : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by omega))
      lanes.length lanes (Nat.le_refl _) (by omega) (Rat.le_trans hMax (two_zpow_le (by decide))) (fun u hu => by
        simp only [lanes, List.mem_map, List.mem_range] at hu; obtain ⟨l, _, rfl⟩ := hu
        have hlc : RMSNorm.laneCount ch.size l ≤ 16 := by unfold RMSNorm.laneCount RMSNorm.K_TILE; split <;> omega
        have hb := sumSqLaneAux_bounds ch l k hk hChX _ hlc
        exact ⟨hb.1, hb.2.1, Rat.le_trans hb.2.2.1 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 4) hlc) (Rat.le_of_lt (two_zpow_pos 100))) (by rw [two_zpow_mul]; exact Rat.le_refl))⟩)
    exact ⟨hF.1, hF.2.1, Rat.le_trans hF.2.2.1 hMax, fun ⟨l, hl, hlg⟩ => hF.2.2.2 ⟨RMSNorm.sumSqLaneF32 ch l, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩, hlg⟩⟩
  unfold RMSNorm.sumSqKTile16C256F32; rw [← sysThreadLeftSplitFold_eq_rmsnorm]
  let cs := (RMSNorm.chunkArrayF32 x RMSNorm.C).map RMSNorm.sumSqChunkKTile16F32
  have hCsLen : cs.length ≤ 2 ^ 16 := by simp only [cs, List.length_map, RMSNorm.chunkArrayF32, show (RMSNorm.C == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, List.length_range]; unfold RMSNorm.C; omega
  have hCsMax : (cs.length : Rat) * (2 : Rat) ^ (108 : Int) ≤ (2 : Rat) ^ (124 : Int) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 16) hCsLen) (Rat.le_of_lt (two_zpow_pos 108))) (by rw [two_zpow_mul]; exact Rat.le_refl)
  have hFold := leftSplitFold_sys_nonneg_ge (Q := 108) (by decide) (onGrid_two_zpow ((2 * k : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by omega))
    cs.length cs (Nat.le_refl _) (by omega) (Rat.le_trans hCsMax (two_zpow_le (by decide))) (fun u hu => by
      simp only [cs, List.mem_map, RMSNorm.chunkArrayF32, show (RMSNorm.C == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, List.mem_range] at hu; obtain ⟨_, ⟨c, _, rfl⟩, rfl⟩ := hu
      have hb := hChSpec (x.extract (c * RMSNorm.C) (min x.size ((c + 1) * RMSNorm.C))) (by rw [Array.size_extract]; unfold RMSNorm.C; omega) (vecP2B_extract hx _ _); exact ⟨hb.1, hb.2.1, hb.2.2.1⟩)
  let c := i / 256; let off := i % 256; let lane := off % 16; let step := off / 16; let ch := x.extract (c * RMSNorm.C) (min x.size ((c + 1) * RMSNorm.C))
  have hChSz : ch.size ≤ 256 := by simp only [ch, Array.size_extract, RMSNorm.C]; omega
  have hOffLt : off < ch.size := by simp only [ch, Array.size_extract, RMSNorm.C, c, off]; omega
  have hChMem : ch ∈ RMSNorm.chunkArrayF32 x RMSNorm.C := by
    unfold RMSNorm.chunkArrayF32; simp only [show (RMSNorm.C == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]; exact ⟨c, by dsimp only [c]; unfold RMSNorm.C; omega, rfl⟩
  have hLaneGe : (2 : Rat) ^ ((2 * k : Nat) : Int) ≤ ratOf (RMSNorm.sumSqLaneF32 ch lane) := by
    have hlc : RMSNorm.laneCount ch.size lane ≤ 16 := by unfold RMSNorm.laneCount RMSNorm.K_TILE; split <;> omega
    have hStepLt : step < RMSNorm.laneCount ch.size lane := by unfold RMSNorm.laneCount RMSNorm.K_TILE; dsimp only [lane, step]; simp only [show off % 16 < ch.size by omega, ↓reduceIte]; omega
    have hIdx : lane + step * RMSNorm.K_TILE < ch.size := by unfold RMSNorm.K_TILE; dsimp only [lane, step]; omega
    refine (sumSqLaneAux_bounds ch lane k hk (vecP2B_extract hx _ _) _ hlc).2.2.2 ⟨step, hStepLt, hIdx, ?_⟩
    have hEqX : ch[lane + step * RMSNorm.K_TILE]'hIdx = x[i]'hi := by simp only [ch, Array.getElem_extract]; congr 1; dsimp only [c, off, lane, step]; unfold RMSNorm.C RMSNorm.K_TILE; omega
    rw [hEqX]; exact hge
  exact ⟨hFold.1, hFold.2.2.2 ⟨RMSNorm.sumSqChunkKTile16F32 ch, List.mem_map.mpr ⟨ch, hChMem, rfl⟩,
    (hChSpec ch hChSz (vecP2B_extract hx _ _)).2.2.2 ⟨lane, by dsimp only [lane]; unfold RMSNorm.K_TILE; omega, hLaneGe⟩⟩, Rat.le_trans hFold.2.2.1 hCsMax⟩

/-- **Layer-Independent `RMSNorm` Reset Bound (`rmsnormRowF32_finite_reset_bound`):**
for ANY finite vector `x` with `|x[j]| ≤ 2^50` (`1 ≤ d ≤ 2^E_d ≤ 2^24`), weights `|w[j]| ≤ 2^E_w`,
and `2^(1 - 2*E_inv) ≤ eps ≤ 2^120`, every output coordinate of `rmsnormRowF32 x w eps` is strictly
finite and bounded by **`2 ^ (max E_inv (E_d + 2) + E_w)`** — completely independent of layer depth `L`! -/
theorem rmsnormRowF32_finite_reset_bound (x w : Array UInt32) (eps : UInt32)
    (E_d E_inv E_w : Nat) (hEqSz : x.size = w.size) (hd1 : 1 ≤ x.size) (hdPow : x.size ≤ 2 ^ E_d) (hEdMax : E_d ≤ 24)
    (hx : VecP2B x 50) (hw : VecP2B w E_w) (hepsF : isFiniteF32 eps)
    (hepsLo : (2 : Rat) ^ ((1 : Int) - 2 * (E_inv : Int)) ≤ ratOf eps) (hepsMax : ratOf eps ≤ (2 : Rat) ^ (120 : Int))
    (hOutMax : max E_inv (E_d + 2) + E_w ≤ 126) : VecP2B (RMSNorm.rmsnormRowF32 x w eps) (max E_inv (E_d + 2) + E_w) := by
  have hdMax : x.size ≤ 2 ^ 24 := Nat.le_trans hdPow (Nat.pow_le_pow_right (by decide) hEdMax)
  have hepsPos : 0 < ratOf eps := by have := two_zpow_pos ((1 : Int) - 2 * (E_inv : Int)); grind
  have ⟨hArgF, hArgGeEps, hArgPos, _, _, _⟩ := RMSNorm.rmsnorm_arg_ge_eps x eps hd1 hdMax 50 (Nat.le_refl _) (fun i hi => vecP2B_get hx i hi) hepsF hepsPos hepsMax
  have ⟨hInvF, hInvPos, _, hInvSqLe⟩ := RMSNorm.rsqrtf_pos_finite_bounds _ hArgF hArgPos
  have hStep : ∀ (inv : UInt32), isFiniteF32 inv → 0 < ratOf inv → ratOf inv * ratOf inv * ratOf (RMSNorm.rmsnormArgF32 x eps) ≤ 2 →
      ∀ i (hiX : i < x.size) (hiW : i < w.size), P2B (mul32v (mul32v (x[i]'hiX) inv) (w[i]'hiW)) (max E_inv (E_d + 2) + E_w) := by
    intro inv hIF hIP hISq i hiX hiW
    have hInvLe : ratOf inv ≤ (2 : Rat) ^ (E_inv : Int) := by
      have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hepsLo hArgGeEps) (Rat.mul_nonneg (Rat.le_of_lt hIP) (Rat.le_of_lt hIP))) hISq
      have hmul := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (two_zpow_pos (2 * (E_inv : Int) - 1)))
      rw [Rat.mul_assoc, two_zpow_mul, show (1 : Int) - 2 * (E_inv : Int) + (2 * (E_inv : Int) - 1) = 0 by omega,
          show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, two_mul_zpow,
          show (1 : Int) + (2 * (E_inv : Int) - 1) = (E_inv : Int) + (E_inv : Int) by omega, ← two_zpow_mul] at hmul
      have habs := rat_abs_le_of_sq_le (Rat.le_of_lt (two_zpow_pos (E_inv : Int))) hmul
      rwa [Rat.abs_of_nonneg (Rat.le_of_lt hIP)] at habs
    have ⟨hxf, hxa⟩ := vecP2B_get hx i hiX; have hw' := vecP2B_get hw i hiW
    have hNormProd : (ratOf (x[i]'hiX) * ratOf inv).abs ≤ (2 : Rat) ^ ((max E_inv (E_d + 2) : Nat) : Int) := by
      rw [rat_abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hIP)]
      by_cases hx1 : (ratOf (x[i]'hiX)).abs ≤ 1
      · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx1 (Rat.le_of_lt hIP)) (by rw [Rat.one_mul]; exact Rat.le_trans hInvLe (two_zpow_le (by omega)))
      · obtain ⟨k, hk50, h2kLo, h2kHi⟩ := exists_pow2_bracket (by grind) 50 hxa
        have ⟨hSsF, hSsGe, hSsLe⟩ := sumSqKTile16C256F32_ge_sq x hdMax hx i hiX k hk50 h2kLo
        have ⟨hDF, hDRat⟩ := ofInt32_nat_exact hdMax
        have hXGe1 : (1 : Rat) ≤ (x.size : Rat) := Rat.natCast_le_natCast.mpr hd1
        have hXPos : (0 : Rat) < (x.size : Rat) := by grind
        have hXNe : (x.size : Rat) ≠ 0 := by grind
        have hDivLo : (2 : Rat) ^ (((2 * k : Nat) : Int) - (E_d : Int)) ≤ ratOf (RMSNorm.sumSqKTile16C256F32 x) / ratOf (ofInt32 (Int.ofNat x.size)).1 := by
          rw [hDRat, Rat.div_def]
          have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (nat_le_two_zpow hdPow) (Rat.le_of_lt (two_zpow_pos (((2 * k : Nat) : Int) - (E_d : Int))))) (by rw [two_zpow_mul, show ((2 * k : Nat) : Int) - (E_d : Int) + (E_d : Int) = ((2 * k : Nat) : Int) by omega]; exact Rat.le_refl)
          have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 hSsGe) (Rat.le_of_lt (Rat.inv_pos.mpr hXPos)); rwa [Rat.mul_assoc, Rat.mul_inv_cancel (x.size : Rat) hXNe, Rat.mul_one] at h2
        have hDivHi : ratOf (RMSNorm.sumSqKTile16C256F32 x) / ratOf (ofInt32 (Int.ofNat x.size)).1 ≤ (2 : Rat) ^ (124 : Int) := by
          rw [hDRat, Rat.div_def]; have h1 : (x.size : Rat)⁻¹ ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_right hXGe1 (Rat.le_of_lt (Rat.inv_pos.mpr hXPos)); rwa [Rat.one_mul, Rat.mul_inv_cancel (x.size : Rat) hXNe] at this
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_trans (Rat.le_of_lt (two_zpow_pos _)) hSsGe)) (by rw [Rat.mul_one]; exact hSsLe)
        have hMean := div32v_interval hSsF hDF (by rw [hDRat]; exact hXNe) (onGrid_two_zpow (((2 * k : Nat) : Int) - (E_d : Int)) (by omega)) (onGrid_two_zpow 124 (by decide)) (zpow_abs_le_pow127 (by omega)) (zpow_abs_le_pow127 (by decide)) hDivLo hDivHi
        have hArgSumHi : ratOf (div32v (RMSNorm.sumSqKTile16C256F32 x) (ofInt32 (Int.ofNat x.size)).1) + ratOf eps ≤ (2 : Rat) ^ (125 : Int) := by have := two_zpow_le (show (120 : Int) ≤ 124 by decide); have := zpow_add_self 124; have := hMean.2.2; grind
        have hArgGe : (2 : Rat) ^ (((2 * k : Nat) : Int) - (E_d : Int)) ≤ ratOf (RMSNorm.rmsnormArgF32 x eps) := (add32v_interval hMean.1 hepsF (onGrid_two_zpow (((2 * k : Nat) : Int) - (E_d : Int)) (by omega)) (onGrid_two_zpow 125 (by decide)) (zpow_abs_le_pow127 (by omega)) (zpow_abs_le_pow127 (by decide)) (by have := hMean.2.1; grind) hArgSumHi).2.1
        have hInvSq : ratOf inv * ratOf inv ≤ (2 : Rat) ^ ((E_d : Int) + 1 - ((2 * k : Nat) : Int)) := by
          have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hArgGe (Rat.mul_nonneg (Rat.le_of_lt hIP) (Rat.le_of_lt hIP))) hISq
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (two_zpow_pos ((E_d : Int) - ((2 * k : Nat) : Int))))
          rw [Rat.mul_assoc, two_zpow_mul, show ((2 * k : Nat) : Int) - (E_d : Int) + ((E_d : Int) - ((2 * k : Nat) : Int)) = 0 by omega, show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, two_mul_zpow, show (1 : Int) + ((E_d : Int) - ((2 * k : Nat) : Int)) = (E_d : Int) + 1 - ((2 * k : Nat) : Int) by omega] at h2; exact h2
        have hXSq : (ratOf (x[i]'hiX)).abs * (ratOf (x[i]'hiX)).abs ≤ (2 : Rat) ^ (((2 * k + 2 : Nat) : Int)) := by have h1 := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg h2kHi h2kHi; rwa [two_zpow_mul, show ((k + 1 : Nat) : Int) + ((k + 1 : Nat) : Int) = ((2 * k + 2 : Nat) : Int) by omega] at h1
        have hProd := rat_mul_le_mul_nonneg (Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg) (Rat.mul_nonneg (Rat.le_of_lt hIP) (Rat.le_of_lt hIP)) hXSq hInvSq
        rw [two_zpow_mul, show ((2 * k + 2 : Nat) : Int) + ((E_d : Int) + 1 - ((2 * k : Nat) : Int)) = (E_d : Int) + 3 by omega] at hProd
        have hSq : ((ratOf (x[i]'hiX)).abs * ratOf inv) * ((ratOf (x[i]'hiX)).abs * ratOf inv) ≤ (2 : Rat) ^ ((E_d + 2 : Nat) : Int) * (2 : Rat) ^ ((E_d + 2 : Nat) : Int) := by
          have hR : ((ratOf (x[i]'hiX)).abs * ratOf inv) * ((ratOf (x[i]'hiX)).abs * ratOf inv) = ((ratOf (x[i]'hiX)).abs * (ratOf (x[i]'hiX)).abs) * (ratOf inv * ratOf inv) := by grind
          rw [hR, two_zpow_mul]; exact Rat.le_trans hProd (two_zpow_le (by omega))
        have habs := rat_abs_le_of_sq_le (Rat.le_of_lt (two_zpow_pos ((E_d + 2 : Nat) : Int))) hSq
        rw [Rat.abs_of_nonneg (Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt hIP))] at habs; exact Rat.le_trans habs (two_zpow_le (by omega))
    have hM1 : P2B (mul32v (x[i]'hiX) inv) (max E_inv (E_d + 2)) := mul32v_abs_bound hxf hIF (onGrid_two_zpow ((max E_inv (E_d + 2) : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by omega)) hNormProd
    exact mulPow2 hM1 hw' (Nat.le_refl _) (by omega)
  intro u hu; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu; rw [Array.getElem_toList]
  have hi' : i < (RMSNorm.rmsnormRowF32 x w eps).size := by simpa using hi
  have hiX : i < x.size := by rw [RMSNorm.rmsnormRowF32_size, ← hEqSz, Nat.min_self] at hi'; exact hi'
  have hElem : (RMSNorm.rmsnormRowF32 x w eps)[i]'hi' = mul32v (mul32v (x[i]'hiX) (rsqrtf (RMSNorm.rmsnormArgF32 x eps))) (w[i]'(by omega)) := by
    unfold RMSNorm.rmsnormRowF32; simp only [beq_eq_false_iff_ne.mpr (show min x.size w.size ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr (show x.size = min x.size w.size by omega), Array.getElem_ofFn]
  rw [hElem]; exact hStep (rsqrtf (RMSNorm.rmsnormArgF32 x eps)) hInvF hInvPos hInvSqLe i hiX (by omega)
private theorem dotF32_finite_pow2_bound (xRow wCol : Array UInt32) (K a b eDot : Nat)
    (he8 : 8 ≤ eDot) (hnc : numChunks K ≤ 2 ^ (eDot - 8)) (hncLt : numChunks K < 2 ^ 24) (hCap : a + b + eDot ≤ 126)
    (hx : VecP2B xRow a) (hw : VecP2B wCol b) : P2B (dotF32 xRow wCol K) (a + b + eDot) := by
  have hChunk : ∀ xC wC : Array UInt32, VecP2B xC a → VecP2B wC b → P2B (chunkDotF32 xC wC) (a + b + 8) := fun xC wC hxC hwC => by
    have hLane : ∀ lane : Nat, P2B (fmaLaneChunk xC wC lane) (a + b + 4) := fun lane => by
      have hFold : ∀ (ts : List Nat) (acc : UInt32) (m : Nat), m + ts.length ≤ 16 → isFiniteF32 acc → (ratOf acc).abs ≤ (m : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) →
          let r := ts.foldl (fun acc t => if h : t * K_TILE + lane < xC.size ∧ t * K_TILE + lane < wC.size then fma32v (xC[t * K_TILE + lane]'h.1) (wC[t * K_TILE + lane]'h.2) acc else acc) acc
          isFiniteF32 r ∧ (ratOf r).abs ≤ ((m + ts.length : Nat) : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) := by
        intro ts; induction ts with
        | nil => intro acc m _ hf ha; exact ⟨hf, by simpa using ha⟩
        | cons t rest ih =>
          intro acc m hle hf ha; simp only [List.foldl_cons, List.length_cons] at hle ⊢; split
          · rename_i h
            have hMax : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) ≤ (2 : Rat) ^ (127 : Int) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 4) (by omega)) (Rat.le_of_lt (two_zpow_pos _))) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
            have hFma := fmaNatStep (by omega) hMax (vecP2B_get hxC _ h.1) (vecP2B_get hwC _ h.2) hf ha
            simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using ih _ (m + 1) (by omega) hFma.1 hFma.2
          · simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using ih acc (m + 1) (by omega) hf (Rat.le_trans ha (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (Rat.le_of_lt (two_zpow_pos _))))
      have h16 := hFold (List.range 16) f32NegZero 0 (by simp) (by decide) (by change (ratOf 0x8000_0000).abs ≤ _; rw [ratOf_negZero]; simp)
      refine ⟨h16.1, Rat.le_trans h16.2 ?_⟩; simp only [List.length_range, Nat.zero_add]; rw [show ((16 : Nat) : Rat) = (2 : Rat) ^ (4 : Int) from RatPow.natCast_two_pow 4, two_zpow_mul]; exact two_zpow_le (by omega)
    unfold chunkDotF32; rw [← sysThreadLeftSplitFold_eq_ixnn]
    have hMax : ((chunkLanesF32 xC wC).length : Rat) * (2 : Rat) ^ (((a + b + 4 : Nat) : Int)) ≤ (2 : Rat) ^ (((a + b + 8 : Nat) : Int)) := by rw [chunkLanesF32_length, show ((16 : Nat) : Rat) = (2 : Rat) ^ (4 : Int) from RatPow.natCast_two_pow 4, two_zpow_mul]; exact two_zpow_le (by omega)
    have hF := leftSplitFold_sys_abs_bound (Q := ((a + b + 4 : Nat) : Int)) (by omega) 16 (chunkLanesF32 xC wC) (by rw [chunkLanesF32_length]; exact Nat.le_refl 16) (by rw [chunkLanesF32_length]; decide) (Rat.le_trans hMax (two_zpow_le (by omega))) (fun u hu => by simp only [chunkLanesF32, List.mem_map] at hu; obtain ⟨l, _, rfl⟩ := hu; exact hLane l)
    exact ⟨hF.1, Rat.le_trans hF.2 hMax⟩
  unfold dotF32; rw [← sysThreadLeftSplitFold_eq_ixnn]
  let parts := dotChunkPartialsF32 xRow wCol K; have hLen : parts.length = numChunks K := by simp [parts, dotChunkPartialsF32]
  have hMax : (parts.length : Rat) * (2 : Rat) ^ (((a + b + 8 : Nat) : Int)) ≤ (2 : Rat) ^ (((a + b + eDot : Nat) : Int)) := by rw [hLen]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow hnc) (Rat.le_of_lt (two_zpow_pos _))) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
  have hF := leftSplitFold_sys_abs_bound (Q := ((a + b + 8 : Nat) : Int)) (by omega) parts.length parts (Nat.le_refl _) (by omega) (Rat.le_trans hMax (two_zpow_le (by omega))) (fun u hu => by simp only [parts, dotChunkPartialsF32, List.mem_map] at hu; obtain ⟨c, _, rfl⟩ := hu; exact hChunk _ _ (vecP2B_extract hx _ _) (vecP2B_extract hw _ _))
  exact ⟨hF.1, Rat.le_trans hF.2 hMax⟩
private theorem matmulF32Row_finite_pow2_bound (xRow : Array UInt32) (W : TensorF32) (N K a b eDot : Nat)
    (he8 : 8 ≤ eDot) (hnc : numChunks K ≤ 2 ^ (eDot - 8)) (hncLt : numChunks K < 2 ^ 24) (hCap : a + b + eDot ≤ 126)
    (hx : VecP2B xRow a) (hW : VecP2B W.data b) : VecP2B (matmulF32Row xRow W N K) (a + b + eDot) :=
  vecP2B_ofFn fun n => dotF32_finite_pow2_bound xRow (W.row K n.val) K a b eDot he8 hnc hncLt hCap hx (vecP2B_extract hW _ _)
private theorem dotF32KTile16_finite_pow2_bound (q k : Array UInt32) (headDim a b eHead : Nat)
    (he4 : 4 ≤ eHead) (hDim : headDim ≤ 2 ^ eHead) (hDim24 : headDim < 2 ^ 24) (hCap : a + b + eHead ≤ 126)
    (hq : VecP2B q a) (hk : VecP2B k b) : P2B (dotF32KTile16 q k headDim) (a + b + eHead) := by
  have hAux : ∀ (fuel idx m : Nat) (acc : UInt32), m + fuel ≤ 2 ^ (eHead - 4) → m + fuel < 2 ^ 24 →
      isFiniteF32 acc → (ratOf acc).abs ≤ (m : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) →
      let r := dotLaneAux q k headDim fuel idx acc; isFiniteF32 r ∧ (ratOf r).abs ≤ ((m + fuel : Nat) : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) := by
    intro fuel; induction fuel with
    | zero => intro idx m acc _ _ hf ha; exact ⟨hf, by simpa [dotLaneAux] using ha⟩
    | succ f ih =>
      intro idx m acc hle hlt hf ha; dsimp only [dotLaneAux]; split
      · split
        · rename_i _ hIn
          have hMax : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (((a + b : Nat) : Int)) ≤ (2 : Rat) ^ (127 : Int) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := eHead - 4) (by omega)) (Rat.le_of_lt (two_zpow_pos _))) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
          have hFma := fmaNatStep (by omega) hMax (vecP2B_get hq idx hIn.1) (vecP2B_get hk idx hIn.2) hf ha
          have hNext := ih (idx + Attention.K_TILE) (m + 1) _ (by omega) (by omega) hFma.1 hFma.2; exact ⟨hNext.1, by rw [show m + (f + 1) = m + 1 + f by omega]; exact hNext.2⟩
        · have hNext := ih (idx + Attention.K_TILE) (m + 1) acc (by omega) (by omega) hf (Rat.le_trans ha (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (Rat.le_of_lt (two_zpow_pos _))))
          exact ⟨hNext.1, by rw [show m + (f + 1) = m + 1 + f by omega]; exact hNext.2⟩
      · exact ⟨hf, Rat.le_trans ha (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (Rat.le_of_lt (two_zpow_pos _)))⟩
  have hLane : ∀ l : Nat, P2B (dotLaneF32 q k headDim l) (a + b + (eHead - 4)) := fun l => by
    unfold dotLaneF32; split
    · have hSteps : (headDim - 1 - l) / Attention.K_TILE + 1 ≤ 2 ^ (eHead - 4) := by have hpow : 16 * 2 ^ (eHead - 4) = 2 ^ eHead := (by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le he4]); unfold Attention.K_TILE; omega
      have hr := hAux ((headDim - 1 - l) / Attention.K_TILE + 1) l 0 Attention.f32NegZero (by omega) (by unfold Attention.K_TILE; omega) (by decide) (by change (ratOf 0x8000_0000).abs ≤ _; rw [ratOf_negZero]; simp)
      refine ⟨hr.1, Rat.le_trans hr.2 ?_⟩; simp only [Nat.zero_add]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow hSteps) (Rat.le_of_lt (two_zpow_pos _))) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
    · exact p2b_negZero _
  unfold dotF32KTile16; change P2B (IxNN.Attention.leftSplitFold add32v f32NegZero _) _; rw [← sysThreadLeftSplitFold_eq_attn]
  let lanes := List.ofFn (n := Attention.K_TILE) fun l => dotLaneF32 q k headDim l.val
  have hMax : (lanes.length : Rat) * (2 : Rat) ^ (((a + b + (eHead - 4) : Nat) : Int)) ≤ (2 : Rat) ^ (((a + b + eHead : Nat) : Int)) := by simp only [lanes, List.length_ofFn, Attention.K_TILE, show ((16 : Nat) : Rat) = (2 : Rat) ^ (4 : Int) from RatPow.natCast_two_pow 4, two_zpow_mul]; exact two_zpow_le (by omega)
  have hF := leftSplitFold_sys_abs_bound (Q := ((a + b + (eHead - 4) : Nat) : Int)) (by omega) lanes.length lanes (Nat.le_refl _) (by simp [lanes, Attention.K_TILE]) (Rat.le_trans hMax (two_zpow_le (by omega))) (fun u hu => by simp only [lanes, List.mem_ofFn] at hu; obtain ⟨l, rfl⟩ := hu; exact hLane l.val)
  exact ⟨hF.1, Rat.le_trans hF.2 hMax⟩
private theorem ropeApplyHeadF32_finite_pow2_bound (invFreqs headVec : Array UInt32) (pos E : Nat) (hCap : E + 23 ≤ 126)
    (hDom : ∀ j (hj : j < invFreqs.size), ropeAngleInDomain (RoPE.ropeAngleF32 pos (invFreqs[j]'hj)) = true) (hx : VecP2B headVec E) :
    VecP2B (RoPE.ropeApplyHeadF32 invFreqs pos headVec) (E + 23) := by
  unfold RoPE.ropeApplyHeadF32; apply vecP2B_ofFn; intro d; split
  · rename_i h1; have ⟨hsf, hsa, hcf, hca⟩ := RoPE.rope_sinCos_finite_of_inDomain _ (hDom d.val (Nat.lt_of_lt_of_le h1 (Nat.min_le_right _ _)))
    simp only [Array.getElem_ofFn, RoPE.ropeSinCosGuarded_eq, RoPE.ropeRotatePairF32]
    exact subPow2 (mulPow2 (vecP2B_get hx d.val d.isLt) ⟨hcf, hca⟩ (Nat.le_refl _) (by omega)) (mulPow2 (vecP2B_get hx (d.val + min (headVec.size / 2) invFreqs.size) (by omega)) ⟨hsf, hsa⟩ (Nat.le_refl _) (by omega)) (by omega)
  · split
    · rename_i h1 h2; let j := d.val - min (headVec.size / 2) invFreqs.size
      have ⟨hsf, hsa, hcf, hca⟩ := RoPE.rope_sinCos_finite_of_inDomain _ (hDom j (Nat.lt_of_lt_of_le (show j < min (headVec.size / 2) invFreqs.size by omega) (Nat.min_le_right _ _)))
      simp only [Array.getElem_ofFn, RoPE.ropeSinCosGuarded_eq, RoPE.ropeRotatePairF32]
      exact addPow2 (mulPow2 (vecP2B_get hx j (by omega)) ⟨hsf, hsa⟩ (Nat.le_refl _) (by omega)) (mulPow2 (vecP2B_get hx d.val d.isLt) ⟨hcf, hca⟩ (Nat.le_refl _) (by omega)) (by omega)
    · exact p2b_mono (vecP2B_get hx d.val d.isLt) (by omega)

private theorem sub32v_self_zero_or_negZero {a b : UInt32} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hr : ratOf a = ratOf b) :
    sub32v a b = 0x0000_0000 ∨ sub32v a b = 0x8000_0000 := by
  have hsub : fromBits32 (sub32v a b) = encode (Value.zero (IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven
      (decode (fromBits32 a)) (decode (IEEEFloat.Spec.neg Format.binary32 (fromBits32 b))))) := by
    rw [fromBits32_sub32v, SSE.sub_finite ha hb]; unfold IEEEFloat.Spec.finite
    have h0 : (decode (fromBits32 a)).rat - (decode (fromBits32 b)).rat = 0 := by unfold ratOf at hr; grind
    simp [h0]
  cases hzs : IEEEFloat.Spec.sumZeroSign Format.binary32 .nearestEven (decode (fromBits32 a)) (decode (IEEEFloat.Spec.neg Format.binary32 (fromBits32 b)))
  · left; rw [hzs] at hsub; have h0 : encode (Value.zero false : Value Format.binary32) = fromBits32 0x0000_0000 := (by decide); rw [h0] at hsub; exact congrArg toBits32 hsub
  · right; rw [hzs] at hsub; have h0 : encode (Value.zero true : Value Format.binary32) = fromBits32 0x8000_0000 := (by decide); rw [h0] at hsub; exact congrArg toBits32 hsub
private theorem expf_shift_le2 {a b : UInt32} {E_s : Nat} (hEs : E_s ≤ 126) (ha : P2B a E_s) (hb : P2B b E_s) (hle : ratOf a ≤ ratOf b) :
    isFiniteF32 (expf (sub32v a b)) ∧ 0 ≤ ratOf (expf (sub32v a b)) ∧ ratOf (expf (sub32v a b)) ≤ (2 : Rat) ^ (1 : Int) := by
  have h2 := zpow_add_self (E_s : Int); rw [show (1 : Int) + (E_s : Int) = ((E_s + 1 : Nat) : Int) by omega] at h2
  have hLo : -((2 : Rat) ^ (((E_s + 1 : Nat) : Int))) ≤ ratOf a - ratOf b := by have := rat_abs_le_iff.mp ha.2; have := rat_abs_le_iff.mp hb.2; grind
  have hSub := sub32v_interval ha.1 hb.1 (Grid.onGrid_neg.mpr (onGrid_two_zpow ((E_s + 1 : Nat) : Int) (by omega))) Grid.onGrid_zero
    (by rw [Rat.abs_neg]; exact zpow_abs_le_pow127 (by omega)) zero_abs_le_pow127 hLo (by grind)
  exact Softmax.expf_nonpos_finite_bounds _ hSub.1 hSub.2.2
private def StatsBounded (st : AttnBlockStats) (headDim E_s E_v eL : Nat) : Prop :=
  P2B st.m E_s ∧ isFiniteF32 st.l ∧ (1 : Rat) ≤ ratOf st.l ∧ ratOf st.l ≤ (2 : Rat) ^ (eL : Int) ∧ st.acc.size = headDim ∧ VecP2B st.acc (E_v + eL)
private theorem attnBlockStats_finite_bounds (fetchK fetchV : Nat → Array UInt32) (q : Array UInt32) (scale : UInt32)
    (kStart kEnd headDim E_q E_v E_scale eHead : Nat) (he4 : 4 ≤ eHead) (hDim : headDim ≤ 2 ^ eHead) (hDim24 : headDim < 2 ^ 24)
    (hCnt1 : 1 ≤ kEnd - kStart) (hCnt64 : kEnd - kStart ≤ KV_BLOCK) (hScoreCap : 2 * E_q + eHead + E_scale ≤ 126) (hVCap : E_v + 7 ≤ 126)
    (hq : VecP2B q E_q) (hSc : P2B scale E_scale) (hK : ∀ k, kStart ≤ k → k < kEnd → VecP2B (fetchK k) E_q) (hV : ∀ k, kStart ≤ k → k < kEnd → VecP2B (fetchV k) E_v) :
    StatsBounded (computeAttnBlockStats fetchK fetchV q scale kStart kEnd headDim) headDim (2 * E_q + eHead + E_scale) E_v 7 := by
  dsimp only [computeAttnBlockStats]; let E_s := 2 * E_q + eHead + E_scale; let count := kEnd - kStart
  let scores := Array.ofFn (n := count) fun i => mul32v (dotF32KTile16 q (fetchK (kStart + i.val)) headDim) scale
  have hScores : ∀ i (hi : i < count), P2B (scores[i]'(by simp [scores, hi])) E_s := fun i hi => by
    simp only [scores, Array.getElem_ofFn]
    exact mulPow2 (dotF32KTile16_finite_pow2_bound q (fetchK (kStart + i)) headDim E_q E_q eHead he4 hDim hDim24 (by omega) hq (hK _ (by omega) (by omega))) hSc (by omega) (by omega)
  have hMaxSpec : ∀ (n : Nat) (xs : List UInt32), xs.length ≤ n → 1 ≤ xs.length → (∀ x ∈ xs, P2B x E_s) →
      let m := IxNN.Attention.leftSplitFold detMaxU32 f32NegInf xs; m ∈ xs ∧ P2B m E_s ∧ ∀ x ∈ xs, ratOf x ≤ ratOf m := by
    intro n; induction n with
    | zero => intro xs hx h1 _; cases xs <;> simp at hx h1
    | succ f ih =>
      intro xs hx h1 hall; cases xs with
      | nil => simp at h1
      | cons a rest => cases rest with
        | nil => exact ⟨List.mem_cons_self, hall a List.mem_cons_self, fun y hy => by simp at hy; subst hy; exact Rat.le_refl⟩
        | cons b rest' =>
          have h2 : 2 ≤ (a :: b :: rest').length := by simp
          have ⟨_, hlt, _⟩ := IxNN.Attention.leftSplitMid_spec h2; have hpos := IxNN.Attention.leftSplitMid_pos (a :: b :: rest').length
          let mid := IxNN.Attention.leftSplitMid (a :: b :: rest').length
          have htLen : ((a :: b :: rest').take mid).length = mid := List.length_take_of_le (Nat.le_of_lt hlt)
          have hdLen : ((a :: b :: rest').drop mid).length = (a :: b :: rest').length - mid := List.length_drop
          have hL := ih ((a :: b :: rest').take mid) (by omega) (by omega) (fun x hx' => hall x (List.mem_of_mem_take hx'))
          have hR := ih ((a :: b :: rest').drop mid) (by omega) (by omega) (fun x hx' => hall x (List.mem_of_mem_drop hx'))
          dsimp only at hL hR ⊢; rw [IxNN.Attention.leftSplitFold_split detMaxU32 f32NegInf (a :: b :: rest') h2]
          have hM := detMaxU32_finite hL.2.1.1 hR.2.1.1
          have hMem : detMaxU32 (IxNN.Attention.leftSplitFold detMaxU32 f32NegInf ((a :: b :: rest').take mid)) (IxNN.Attention.leftSplitFold detMaxU32 f32NegInf ((a :: b :: rest').drop mid)) ∈ a :: b :: rest' := by
            rcases hM.1 with heq | heq <;> rw [heq]
            · exact List.mem_of_mem_take hL.1
            · exact List.mem_of_mem_drop hR.1
          refine ⟨hMem, hall _ hMem, fun x hx' => ?_⟩
          have hx'' : x ∈ (a :: b :: rest').take mid ∨ x ∈ (a :: b :: rest').drop mid := by rw [← List.mem_append, List.take_append_drop]; exact hx'
          rcases hx'' with h1' | h2'
          · exact Rat.le_trans (hL.2.2 x h1') hM.2.2.1
          · exact Rat.le_trans (hR.2.2 x h2') hM.2.2.2
  let mBlock := IxNN.Attention.leftSplitFold detMaxU32 f32NegInf scores.toList
  have hM := hMaxSpec scores.toList.length scores.toList (Nat.le_refl _) (by simp [scores, count]; omega)
    (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; rw [Array.getElem_toList]; exact hScores i (by simp [scores] at hi; exact hi))
  let weights := Array.ofFn (n := count) fun i => expf (sub32v (scores[i.val]'(by simp [scores])) mBlock)
  have hWts : ∀ i (hi : i < count), isFiniteF32 (weights[i]'(by simp [weights, hi])) ∧ 0 ≤ ratOf (weights[i]'(by simp [weights, hi])) ∧ ratOf (weights[i]'(by simp [weights, hi])) ≤ (2 : Rat) ^ (1 : Int) := fun i hi => by
    simp only [weights, Array.getElem_ofFn]; exact expf_shift_le2 hScoreCap (hScores i hi) hM.2.1 (hM.2.2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
  have hWMem1 : ∃ u ∈ weights.toList, (1 : Rat) ≤ ratOf u := by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hM.1; have hjC : j < count := by simp [scores] at hj; exact hj
    refine ⟨weights[j]'(by simp [weights, hjC]), Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
    simp only [weights, Array.getElem_ofFn]; rw [show scores[j]'(by simp [scores, hjC]) = mBlock by simpa [Array.getElem_toList] using hjeq]
    rcases sub32v_self_zero_or_negZero hM.2.1.1 hM.2.1.1 rfl with h0 | h0 <;> rw [h0]
    · rw [expf_zero_eq_one.1, ratOf_one_eq]; exact Rat.le_refl
    · rw [expf_zero_eq_one.2, ratOf_one_eq]; exact Rat.le_refl
  have hLBound : isFiniteF32 (IxNN.Attention.leftSplitFold add32v Attention.f32NegZero weights.toList) ∧
      (1 : Rat) ≤ ratOf (IxNN.Attention.leftSplitFold add32v Attention.f32NegZero weights.toList) ∧
      ratOf (IxNN.Attention.leftSplitFold add32v Attention.f32NegZero weights.toList) ≤ (2 : Rat) ^ (7 : Int) := by
    rw [← sysThreadLeftSplitFold_eq_attn, sysLeftSplitFold_zero_indep add32v Attention.f32NegZero 0x0000_0000 _ _ (Nat.le_refl _) (by simp [weights, count]; omega)]
    have hMax7 : (weights.toList.length : Rat) * (2 : Rat) ^ (1 : Int) ≤ (2 : Rat) ^ (7 : Int) := by simp only [weights, Array.length_toList, Array.size_ofFn]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 6) (by unfold KV_BLOCK at hCnt64; exact hCnt64)) (Rat.le_of_lt (two_zpow_pos 1))) (by rw [two_zpow_mul]; exact Rat.le_refl)
    have hF := leftSplitFold_sys_nonneg_ge (Q := 1) (by decide) (onGrid_two_zpow 0 (by decide)) (zpow_abs_le_pow127 (by decide)) weights.toList.length weights.toList (Nat.le_refl _) (by simp [weights, count]; unfold KV_BLOCK at hCnt64; omega) (Rat.le_trans hMax7 (two_zpow_le (by decide))) (fun u hu => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu; rw [Array.getElem_toList]; exact hWts i (by simp [weights] at hi; exact hi))
    exact ⟨hF.1, by simpa [show (2 : Rat) ^ (0 : Int) = 1 from rfl] using hF.2.2.2 hWMem1, Rat.le_trans hF.2.2.1 hMax7⟩
  refine ⟨hM.2.1, hLBound.1, hLBound.2.1, hLBound.2.2, by simp, vecP2B_ofFn fun d => ?_⟩
  change P2B (IxNN.Attention.leftSplitFold add32v f32NegZero _) _; rw [← sysThreadLeftSplitFold_eq_attn]
  let terms := List.ofFn (n := count) fun i =>
    let vRow := fetchV (kStart + i.val)
    if h : d.val < vRow.size then mul32v (weights[i.val]'(by simp [weights])) (vRow[d.val]'h) else Attention.f32NegZero
  have hMaxAcc : (terms.length : Rat) * (2 : Rat) ^ (((E_v + 1 : Nat) : Int)) ≤ (2 : Rat) ^ (((E_v + 7 : Nat) : Int)) := by simp only [terms, List.length_ofFn]; exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 6) (by unfold KV_BLOCK at hCnt64; exact hCnt64)) (Rat.le_of_lt (two_zpow_pos _))) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
  have hF := leftSplitFold_sys_abs_bound (Q := ((E_v + 1 : Nat) : Int)) (by omega) terms.length terms (Nat.le_refl _) (by simp [terms]; unfold KV_BLOCK at hCnt64; omega) (Rat.le_trans hMaxAcc (two_zpow_le (by omega))) (fun u hu => by
    simp only [terms, List.mem_ofFn] at hu; obtain ⟨i, rfl⟩ := hu
    have hiLt : kStart + i.val < kEnd := (by have := i.isLt; unfold count at this; omega)
    have ⟨hwf, hw0, hw2⟩ := hWts i.val i.isLt
    split
    · rename_i hIn
      exact mulPow2 (A := 1) (B := E_v) (C := E_v + 1) ⟨hwf, by rw [Rat.abs_of_nonneg hw0]; exact hw2⟩ (vecP2B_get (hV _ (by omega) hiLt) d.val hIn) (by omega) (by omega)
    · exact p2b_negZero (E_v + 1))
  exact ⟨hF.1, Rat.le_trans hF.2 hMaxAcc⟩
private theorem combineSoftmaxPair_finite_bounds (L R : AttnBlockStats) (headDim E_s E_v eL : Nat)
    (hEs : E_s ≤ 126) (hCapL : eL + 2 ≤ 126) (hCapA : E_v + eL + 2 ≤ 126) (hL : StatsBounded L headDim E_s E_v eL) (hR : StatsBounded R headDim E_s E_v eL) :
    StatsBounded (combineSoftmaxPair L R) headDim E_s E_v (eL + 2) := by
  dsimp only [combineSoftmaxPair]; have hM := detMaxU32_finite hL.1.1 hR.1.1
  have hMB : P2B (detMaxU32 L.m R.m) E_s := by rcases hM.1 with h | h <;> rw [h] <;> first | exact hL.1 | exact hR.1
  let aL := expf (sub32v L.m (detMaxU32 L.m R.m)); let aR := expf (sub32v R.m (detMaxU32 L.m R.m))
  have hAL := expf_shift_le2 hEs hL.1 hMB hM.2.2.1; have hAR := expf_shift_le2 hEs hR.1 hMB hM.2.2.2
  have hOne : ratOf aL = 1 ∨ ratOf aR = 1 := by
    rcases hM.1 with h | h
    · left; dsimp only [aL]; rw [h]; rcases sub32v_self_zero_or_negZero hL.1.1 hL.1.1 rfl with hz | hz <;> rw [hz] <;> first | rw [expf_zero_eq_one.1, ratOf_one_eq] | rw [expf_zero_eq_one.2, ratOf_one_eq]
    · right; dsimp only [aR]; rw [h]; rcases sub32v_self_zero_or_negZero hR.1.1 hR.1.1 rfl with hz | hz <;> rw [hz] <;> first | rw [expf_zero_eq_one.1, ratOf_one_eq] | rw [expf_zero_eq_one.2, ratOf_one_eq]
  have hScaleL : ∀ (a l : UInt32), isFiniteF32 a → 0 ≤ ratOf a → ratOf a ≤ (2 : Rat) ^ (1 : Int) → isFiniteF32 l → (1 : Rat) ≤ ratOf l → ratOf l ≤ (2 : Rat) ^ (eL : Int) →
      isFiniteF32 (mul32v a l) ∧ 0 ≤ ratOf (mul32v a l) ∧ ratOf (mul32v a l) ≤ (2 : Rat) ^ (((eL + 1 : Nat) : Int)) ∧ (ratOf a = 1 → (1 : Rat) ≤ ratOf (mul32v a l)) := fun a l haf ha0 ha2 hlf hl1 hle => by
    have hHi : ratOf a * ratOf l ≤ (2 : Rat) ^ (((eL + 1 : Nat) : Int)) := Rat.le_trans (rat_mul_le_mul_nonneg ha0 (by grind) ha2 hle) (by rw [two_zpow_mul]; exact two_zpow_le (by omega))
    have hI := mul32v_interval haf hlf Grid.onGrid_zero (onGrid_two_zpow ((eL + 1 : Nat) : Int) (by omega)) zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega)) (Rat.mul_nonneg ha0 (by grind)) hHi
    exact ⟨hI.1, hI.2.1, hI.2.2, fun h1 => (mul32v_interval haf hlf (onGrid_two_zpow 0 (by decide)) (onGrid_two_zpow ((eL + 1 : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by decide)) (zpow_abs_le_pow127 (by omega)) (by rw [h1, Rat.one_mul, show (2 : Rat) ^ (0 : Int) = 1 from rfl]; exact hl1) hHi).2.1⟩
  have hML := hScaleL aL L.l hAL.1 hAL.2.1 hAL.2.2 hL.2.1 hL.2.2.1 hL.2.2.2.1; have hMR := hScaleL aR R.l hAR.1 hAR.2.1 hAR.2.2 hR.2.1 hR.2.2.1 hR.2.2.2.1
  have hSumLHi : ratOf (mul32v aL L.l) + ratOf (mul32v aR R.l) ≤ (2 : Rat) ^ (((eL + 2 : Nat) : Int)) := by have h2 := zpow_add_self ((eL + 1 : Nat) : Int); rw [show (1 : Int) + ((eL + 1 : Nat) : Int) = ((eL + 2 : Nat) : Int) by omega] at h2; have := hML.2.2.1; have := hMR.2.2.1; grind
  have hSumLLo : (1 : Rat) ≤ ratOf (mul32v aL L.l) + ratOf (mul32v aR R.l) := by
    rcases hOne with h1 | h1
    · have := hML.2.2.2 h1; have := hMR.2.1; grind
    · have := hMR.2.2.2 h1; have := hML.2.1; grind
  have hLNew := add32v_interval hML.1 hMR.1 (onGrid_two_zpow 0 (by decide)) (onGrid_two_zpow ((eL + 2 : Nat) : Int) (by omega)) (zpow_abs_le_pow127 (by decide)) (zpow_abs_le_pow127 (by omega)) (by simpa [show (2 : Rat) ^ (0 : Int) = 1 from rfl] using hSumLLo) hSumLHi
  refine ⟨hMB, hLNew.1, by simpa [show (2 : Rat) ^ (0 : Int) = 1 from rfl] using hLNew.2.1, hLNew.2.2, by simp [hL.2.2.2.2.1], vecP2B_ofFn fun d => ?_⟩
  have hRd : P2B (R.acc.getD d.val Attention.f32NegZero) (E_v + eL) := by
    by_cases h : d.val < R.acc.size <;> simp only [Array.getD, h, ↓reduceDIte]
    · exact vecP2B_get hR.2.2.2.2.2 d.val h
    · exact p2b_negZero _
  exact p2b_mono (addPow2 (mulPow2 (A := 1) (B := E_v + eL) (C := E_v + eL + 1) ⟨hAL.1, by rw [Rat.abs_of_nonneg hAL.2.1]; exact hAL.2.2⟩ (vecP2B_get hL.2.2.2.2.2 d.val d.isLt) (by omega) (by omega)) (mulPow2 (A := 1) (B := E_v + eL) (C := E_v + eL + 1) ⟨hAR.1, by rw [Rat.abs_of_nonneg hAR.2.1]; exact hAR.2.2⟩ hRd (by omega) (by omega)) (by omega)) (by omega)
private theorem attnTokenFull_finite_pow2_bound (fullK fullV : Array (Array UInt32)) (q : Array UInt32) (scale : UInt32)
    (pos headDim E_q E_v E_scale eHead hAttn : Nat) (he4 : 4 ≤ eHead) (hDim : headDim ≤ 2 ^ eHead) (hDim24 : headDim < 2 ^ 24)
    (hBlocks : numCausalBlocks pos ≤ 2 ^ hAttn) (hScoreCap : 2 * E_q + eHead + E_scale ≤ 126) (hOutCap : E_v + 7 + 2 * hAttn ≤ 126)
    (hq : VecP2B q E_q) (hSc : P2B scale E_scale) (hK : ∀ k ≤ pos, VecP2B (fullKvFetch fullK k) E_q) (hV : ∀ k ≤ pos, VecP2B (fullKvFetch fullV k) E_v) :
    VecP2B (attnTokenFull fullK fullV q scale pos headDim) (E_v + 7 + 2 * hAttn) := by
  let E_s := 2 * E_q + eHead + E_scale
  have hTree : ∀ (h : Nat) (xs : List AttnBlockStats), 1 ≤ xs.length → xs.length ≤ 2 ^ h → E_v + 7 + 2 * h ≤ 126 →
      (∀ st ∈ xs, StatsBounded st headDim E_s E_v 7) → StatsBounded (reduceAttnBlocksLeftSplit headDim xs) headDim E_s E_v (7 + 2 * h) := by
    intro h; induction h with
    | zero => intro xs h1 hle _ hall; cases xs with | nil => simp at h1 | cons a rest => cases rest with | nil => exact hall a List.mem_cons_self | cons _ _ => simp at hle
    | succ h' ih =>
      intro xs h1 hle hcap hall; by_cases hlen1 : xs.length ≤ 1
      · have hb := ih xs h1 (by have : 1 ≤ 2 ^ h' := Nat.one_le_pow _ _ (by decide); omega) (by omega) hall
        exact ⟨hb.1, hb.2.1, hb.2.2.1, Rat.le_trans hb.2.2.2.1 (two_zpow_le (by omega)), hb.2.2.2.2.1, fun x hx => p2b_mono (hb.2.2.2.2.2 x hx) (by omega)⟩
      · have h2 : 2 ≤ xs.length := by omega
        have ⟨⟨k, hk⟩, hlt, _⟩ := IxNN.Attention.leftSplitMid_spec h2; have hpos := IxNN.Attention.leftSplitMid_pos xs.length
        have hle2 : xs.length ≤ 2 * 2 ^ h' := by rwa [Nat.pow_succ, Nat.mul_comm] at hle
        let mid := IxNN.Attention.leftSplitMid xs.length
        have hMidLe : mid ≤ 2 ^ h' := by
          by_cases hgt : 2 ^ h' < mid
          · exfalso; have hkgt : h' < k := Nat.lt_of_not_ge fun hle' => by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle'; omega
            have hpow : 2 ^ (h' + 1) ≤ mid := by dsimp only [mid]; rw [hk]; exact Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.pow_succ, Nat.mul_comm] at hpow; omega
          · omega
        have htLen : (xs.take mid).length = mid := List.length_take_of_le (Nat.le_of_lt hlt); have hdLen : (xs.drop mid).length = xs.length - mid := List.length_drop
        have hL := ih (xs.take mid) (by omega) (by omega) (by omega) (fun st hst => hall st (List.mem_of_mem_take hst))
        have hR := ih (xs.drop mid) (by omega) (by omega) (by omega) (fun st hst => hall st (List.mem_of_mem_drop hst))
        dsimp only [reduceAttnBlocksLeftSplit] at hL hR ⊢; rw [IxNN.Attention.leftSplitFold_split combineSoftmaxPair (emptyAttnBlockStats headDim) xs h2]
        simpa [Nat.mul_succ, Nat.add_assoc] using combineSoftmaxPair_finite_bounds _ _ headDim E_s E_v (7 + 2 * h') hScoreCap (by omega) (by omega) hL hR
  let blocks := buildCausalBlockStats (fullKvFetch fullK) (fullKvFetch fullV) q scale pos headDim
  have hRed := hTree hAttn blocks.toList (by simp [blocks, buildCausalBlockStats, numCausalBlocks, KV_BLOCK]) (by simpa [blocks, buildCausalBlockStats] using hBlocks) hOutCap
    (fun st hst => by
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hst; have hbLt : b < numCausalBlocks pos := by simpa [blocks, buildCausalBlockStats] using hb
      rw [Array.getElem_toList]; simp only [blocks, buildCausalBlockStats, Array.getElem_ofFn]
      have hLoLt : b * KV_BLOCK < pos + 1 := by unfold numCausalBlocks KV_BLOCK at hbLt; unfold KV_BLOCK; omega
      exact attnBlockStats_finite_bounds (fullKvFetch fullK) (fullKvFetch fullV) q scale (b * KV_BLOCK) (min (pos + 1) ((b + 1) * KV_BLOCK))
        headDim E_q E_v E_scale eHead he4 hDim hDim24 (by unfold KV_BLOCK at hLoLt ⊢; omega) (by unfold KV_BLOCK; omega) hScoreCap (by omega) hq hSc (fun k _ hk => hK k (by omega)) (fun k _ hk => hV k (by omega)))
  unfold attnTokenFull attnTokenWithFetch finalizeAttnStats; intro x hx; rw [Array.toList_map, List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
  have ⟨haf, haa⟩ := hRed.2.2.2.2.2 a ha; let lVal := ratOf (reduceAttnBlocksLeftSplit headDim blocks.toList).l
  have hLPos : 0 < lVal := by have := hRed.2.2.1; grind
  have hLNe : lVal ≠ 0 := by grind
  have hDivAbs : (ratOf a / lVal).abs ≤ (2 : Rat) ^ (((E_v + 7 + 2 * hAttn : Nat) : Int)) := by
    rw [Rat.div_def, rat_abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hLPos))]
    have hinv : lVal⁻¹ ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_right hRed.2.2.1 (Rat.le_of_lt (Rat.inv_pos.mpr hLPos)); rwa [Rat.one_mul, Rat.mul_inv_cancel lVal hLNe] at this
    exact Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hinv Rat.abs_nonneg) (by rw [Rat.mul_one]; exact Rat.le_refl)) (by simpa [Nat.add_assoc] using haa)
  have ⟨hLo, hHi⟩ := rat_abs_le_iff.mp hDivAbs
  have hD := div32v_interval haf hRed.2.1 hLNe (Grid.onGrid_neg.mpr (onGrid_two_zpow ((E_v + 7 + 2 * hAttn : Nat) : Int) (by omega))) (onGrid_two_zpow ((E_v + 7 + 2 * hAttn : Nat) : Int) (by omega)) (by rw [Rat.abs_neg]; exact zpow_abs_le_pow127 (by omega)) (zpow_abs_le_pow127 (by omega)) hLo hHi
  exact ⟨hD.1, rat_abs_le_iff.mpr hD.2⟩
private theorem swigluRowF32_finite_pow2_bound (gate up : Array UInt32) (E : Nat) (hCap : 2 * E + 1 ≤ 126) (hg : VecP2B gate E) (hu : VecP2B up E) :
    VecP2B (Elemwise.swigluRowF32 gate up) (2 * E + 1) := by
  unfold Elemwise.swigluRowF32; apply vecP2B_ofFn; intro i
  have hgi := vecP2B_get hg i.val (Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)); have hui := vecP2B_get hu i.val (Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))
  have ⟨hsf, hsa⟩ := Elemwise.siluf_finite_bound _ hgi.1
  exact mulPow2 (A := E + 1) ⟨hsf, Rat.le_trans hsa (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hgi.2 (by decide)) (by rw [two_mul_zpow]; exact two_zpow_le (by omega)))⟩ hui (by omega) (by omega)

/-! ## Section 3: Capstone 2 — `WholeNetFiniteNoNaN` (`TensorBlobV1` `0xE9 14` + `flags = 0x03`) -/

structure LayerWeightHeaders where
  attnNorm : TensorBlobHeader
  wq : TensorBlobHeader
  wk : TensorBlobHeader
  wv : TensorBlobHeader
  wo : TensorBlobHeader
  ffnNorm : TensorBlobHeader
  wGate : TensorBlobHeader
  wUp : TensorBlobHeader
  wDown : TensorBlobHeader
  deriving DecidableEq, Repr

structure TransformerWeightHeaders where
  tokEmbed : TensorBlobHeader
  layers : Array LayerWeightHeaders
  finalNorm : TensorBlobHeader
  lmHead : TensorBlobHeader
  deriving DecidableEq, Repr

def vecAsTensorF32 (v : Array UInt32) : TensorF32 := ⟨Shape.vec v.size, v, by simp [Shape.vec, Shape.numel]⟩

structure LayerWeightsCommittedValid (lw : LayerWeights) (lh : LayerWeightHeaders) (maxWBits : UInt64) : Prop where
  hAttnNorm : validateTensorF32Ingress lh.attnNorm (vecAsTensorF32 lw.attnNorm) = true ∧ lh.attnNorm.maxAbsBits ≤ maxWBits
  hWq       : validateTensorF32Ingress lh.wq lw.wq = true ∧ lh.wq.maxAbsBits ≤ maxWBits
  hWk       : validateTensorF32Ingress lh.wk lw.wk = true ∧ lh.wk.maxAbsBits ≤ maxWBits
  hWv       : validateTensorF32Ingress lh.wv lw.wv = true ∧ lh.wv.maxAbsBits ≤ maxWBits
  hWo       : validateTensorF32Ingress lh.wo lw.wo = true ∧ lh.wo.maxAbsBits ≤ maxWBits
  hFfnNorm  : validateTensorF32Ingress lh.ffnNorm (vecAsTensorF32 lw.ffnNorm) = true ∧ lh.ffnNorm.maxAbsBits ≤ maxWBits
  hWGate    : validateTensorF32Ingress lh.wGate lw.wGate = true ∧ lh.wGate.maxAbsBits ≤ maxWBits
  hWUp      : validateTensorF32Ingress lh.wUp lw.wUp = true ∧ lh.wUp.maxAbsBits ≤ maxWBits
  hWDown    : validateTensorF32Ingress lh.wDown lw.wDown = true ∧ lh.wDown.maxAbsBits ≤ maxWBits

structure CommittedWeightsValid (w : TransformerWeights) (hdrs : TransformerWeightHeaders) (maxWBits : UInt64) : Prop where
  hTokEmbed  : validateTensorF32Ingress hdrs.tokEmbed w.tokEmbed = true ∧ hdrs.tokEmbed.maxAbsBits ≤ maxWBits
  hFinalNorm : validateTensorF32Ingress hdrs.finalNorm (vecAsTensorF32 w.finalNorm) = true ∧ hdrs.finalNorm.maxAbsBits ≤ maxWBits
  hLmHead    : validateTensorF32Ingress hdrs.lmHead w.lmHead = true ∧ hdrs.lmHead.maxAbsBits ≤ maxWBits
  hLayerSz   : hdrs.layers.size = w.layers.size
  hLayers    : ∀ i (hi : i < w.layers.size), LayerWeightsCommittedValid (w.layers[i]'hi) (hdrs.layers[i]'(by omega)) maxWBits

/-- **Carbon `P0-3.2` Negative Control (`wholeNet_rejects_flags02`):** `flags = 0x02` fails closed. -/
theorem wholeNet_rejects_flags02 (hdr : TensorBlobHeader) (t : TensorF32) (hf : hdr.flags = 0x02) : validateTensorF32Ingress hdr t = false := by
  unfold validateTensorF32Ingress; rw [checkTensorBlobHeaderFinite_rejects_flags02 hdr .f32 hf]; rfl

private theorem tensorIngress_all_pow2 (hdr : TensorBlobHeader) (t : TensorF32) (maxWBits : UInt64) (E_w : Nat)
    (hVal : validateTensorF32Ingress hdr t = true) (hLeB : hdr.maxAbsBits ≤ maxWBits) (hBoundNN : maxWBits.toUInt32.toNat < 2 ^ 31)
    (hBoundFin : isFiniteF32 maxWBits.toUInt32) (hBoundFit : maxWBits.toNat < 2 ^ 32) (hBoundPow : ratOf maxWBits.toUInt32 ≤ (2 : Rat) ^ (E_w : Int)) : VecP2B t.data E_w := by
  intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; rw [Array.getElem_toList]
  have hi' : i < t.data.size := by simpa using hi
  have ⟨_, _, hAbsLe⟩ := validateTensorF32Ingress_all_finite hdr t hVal i hi'
  have hLeU : ((t.data[i]'hi') &&& 0x7FFF_FFFF) ≤ maxWBits.toUInt32 := by
    have h1 := UInt64.le_iff_toNat_le.mp (UInt64.le_trans hAbsLe hLeB)
    rw [UInt32.le_iff_toNat_le, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hBoundFit]; simpa [UInt32.toNat_toUInt64] using h1
  have ⟨hf, hra⟩ := RoPE.f32_finite_and_rat_le_of_absBitsLe hBoundNN hBoundFin hLeU; exact ⟨hf, Rat.le_trans hra hBoundPow⟩

/-- Sharp layer-independent power-of-2 budget for `WholeNetFiniteNoNaN` (linear growth `(1 + 2*L) * 2^E_base ≤ 2^50`). -/
structure FiniteBudget (w : TransformerWeights) (maxWBits : UInt64) where
  E_w : Nat
  E_inv : Nat
  E_d : Nat
  eDotD : Nat
  eDotF : Nat
  eHead : Nat
  eScale : Nat
  hAttn : Nat
  eLayers : Nat
  hMaxWFit  : maxWBits.toNat < 2 ^ 32
  hMaxWNN   : maxWBits.toUInt32.toNat < 2 ^ 31
  hMaxWFin  : isFiniteF32 maxWBits.toUInt32
  hMaxWPow  : ratOf maxWBits.toUInt32 ≤ (2 : Rat) ^ (E_w : Int)
  hEdMax    : E_d ≤ 24
  hDPow     : w.cfg.dModel ≤ 2 ^ E_d
  hEpsF     : isFiniteF32 w.cfg.rmsEps
  hEpsLo    : (2 : Rat) ^ ((1 : Int) - 2 * (E_inv : Int)) ≤ ratOf w.cfg.rmsEps
  hEpsMax   : ratOf w.cfg.rmsEps ≤ (2 : Rat) ^ (120 : Int)
  hScaleF   : isFiniteF32 w.cfg.attnScale
  hScalePow : (ratOf w.cfg.attnScale).abs ≤ (2 : Rat) ^ (eScale : Int)
  heDotD8   : 8 ≤ eDotD
  hNcD      : numChunks w.cfg.dModel ≤ 2 ^ (eDotD - 8)
  hNcDLt    : numChunks w.cfg.dModel < 2 ^ 24
  heDotF8   : 8 ≤ eDotF
  hNcF      : numChunks w.cfg.dFfn ≤ 2 ^ (eDotF - 8)
  hNcFLt    : numChunks w.cfg.dFfn < 2 ^ 24
  heHead4   : 4 ≤ eHead
  hHeadPow  : w.cfg.headDim ≤ 2 ^ eHead
  hHeadLt24 : w.cfg.headDim < 2 ^ 24
  hVocab24  : w.cfg.vocabSize ≤ 2 ^ 24
  hAttnBlk  : ∀ pos < w.cfg.maxSeqLen, numCausalBlocks pos ≤ 2 ^ hAttn
  hRoPEDom  : ∀ pos < w.cfg.maxSeqLen, ∀ j (hj : j < w.cfg.ropeInvFreqs.size), ropeAngleInDomain (RoPE.ropeAngleF32 pos (w.cfg.ropeInvFreqs[j]'hj)) = true
  hLayerCap : 1 + 2 * w.cfg.nLayers ≤ 2 ^ eLayers
  hLayer24  : 1 + 2 * w.cfg.nLayers < 2 ^ 24
  hScoreCap : 2 * (max E_inv (E_d + 2) + 2 * E_w + eDotD + 23) + eHead + eScale ≤ 126
  hAttnCap  : (max E_inv (E_d + 2) + 2 * E_w + eDotD) + 7 + 2 * hAttn + E_w + eDotD ≤ 126
  hDownCap  : 2 * (max E_inv (E_d + 2) + 2 * E_w + eDotD) + 1 + E_w + eDotF ≤ 126
  hHidden50 : max ((max E_inv (E_d + 2) + 2 * E_w + eDotD) + 7 + 2 * hAttn + E_w + eDotD) (2 * (max E_inv (E_d + 2) + 2 * E_w + eDotD) + 1 + E_w + eDotF) + eLayers ≤ 50

def FiniteBudget.eNorm {w : TransformerWeights} {m : UInt64} (B : FiniteBudget w m) : Nat := max B.E_inv (B.E_d + 2)
def FiniteBudget.eQkv {w : TransformerWeights} {m : UInt64} (B : FiniteBudget w m) : Nat := B.eNorm + 2 * B.E_w + B.eDotD
def FiniteBudget.eRope {w : TransformerWeights} {m : UInt64} (B : FiniteBudget w m) : Nat := B.eQkv + 23
def FiniteBudget.eBase {w : TransformerWeights} {m : UInt64} (B : FiniteBudget w m) : Nat := max (B.eQkv + 7 + 2 * B.hAttn + B.E_w + B.eDotD) (2 * B.eQkv + 1 + B.E_w + B.eDotF)

private def KvLayerBounded (lc : KvCacheLayer) (E_k E_v : Nat) : Prop := (∀ h ∈ lc.k.toList, ∀ v ∈ h.toList, VecP2B v E_k) ∧ (∀ h ∈ lc.v.toList, ∀ v ∈ h.toList, VecP2B v E_v)
private theorem vecNatP2B_addResidual {a b : Array UInt32} {m E : Nat} (hm24 : m + 1 < 2 ^ 24)
    (hMax : ((m + 1 : Nat) : Rat) * (2 : Rat) ^ (E : Int) ≤ (2 : Rat) ^ (127 : Int)) (ha : VecNatP2B a m E) (hb : VecP2B b E) :
    VecNatP2B (Elemwise.addResidualF32 a b) (m + 1) E := by
  intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; rw [Array.getElem_toList]
  have hlt : i < min a.size b.size := by simpa [Elemwise.addResidualF32] using hi
  simp only [Elemwise.addResidualF32, Array.getElem_ofFn]
  have ha' := ha _ (Array.mem_toList_iff.mpr (Array.getElem_mem (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))))
  have hb' := vecP2B_get hb i (Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _))
  exact add32v_abs_bound ha'.1 hb'.1 (onGrid_natMul_zpow (m + 1) (E : Int) hm24 (by omega)) (natMul_zpow_abs_le_pow127 hMax) (Rat.le_trans (rat_abs_add_le _ _) (by rw [Rat.natCast_add]; have := ha'.2; have := hb'.2; grind))
private theorem list_drop_eq_cons {α : Type} : ∀ (i : Nat) (xs : List α) (hi : i < xs.length), xs.drop i = xs[i]'hi :: xs.drop (i + 1)
  | 0, _ :: _, _ => rfl
  | _ + 1, _ :: rest, hi => list_drop_eq_cons _ rest (by simp at hi; omega)

private theorem forwardTokenLayerSeq_finite_bound (w : TransformerWeights) (hw : WeightsShapeOk w)
    (maxWBits : UInt64) (B : FiniteBudget w maxWBits) (lw : LayerWeights) (lh : LayerWeightHeaders)
    (hShape : LayerShapeOk w.cfg lw) (hComm : LayerWeightsCommittedValid lw lh maxWBits)
    (h : Array UInt32) (cache : KvCacheLayer) (pos lIdx : Nat) (hPos : pos < w.cfg.maxSeqLen) (hLIdx : lIdx < w.cfg.nLayers)
    (hSz : h.size = w.cfg.dModel) (hH : VecNatP2B h (1 + 2 * lIdx) B.eBase) (hCache : KvLayerBounded cache B.eRope B.eQkv) :
    let step := forwardTokenLayerSeq w.cfg lw h cache pos
    step.1.size = w.cfg.dModel ∧ VecNatP2B step.1 (1 + 2 * (lIdx + 1)) B.eBase ∧ KvLayerBounded step.2 B.eRope B.eQkv := by
  have hW := fun hdr t hV hL => tensorIngress_all_pow2 hdr t maxWBits B.E_w hV hL B.hMaxWNN B.hMaxWFin B.hMaxWFit B.hMaxWPow
  have h50 : ∀ (m : Nat) (x : Array UInt32), m ≤ 1 + 2 * w.cfg.nLayers → VecNatP2B x m B.eBase → VecP2B x 50 := fun m x hm hx u hu =>
    ⟨(hx u hu).1, Rat.le_trans (hx u hu).2 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (Nat.le_trans hm B.hLayerCap)) (Rat.le_of_lt (two_zpow_pos _)))
      (by rw [two_zpow_mul]; exact two_zpow_le (by have := B.hHidden50; unfold FiniteBudget.eBase FiniteBudget.eQkv FiniteBudget.eNorm at *; omega)))⟩
  have hStepMax : ∀ (m : Nat), m ≤ 1 + 2 * w.cfg.nLayers → (m : Rat) * (2 : Rat) ^ (B.eBase : Int) ≤ (2 : Rat) ^ (127 : Int) := fun m hm =>
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (Nat.le_trans hm B.hLayerCap)) (Rat.le_of_lt (two_zpow_pos _)))
      (by rw [two_zpow_mul]; exact two_zpow_le (by have := B.hHidden50; unfold FiniteBudget.eBase FiniteBudget.eQkv FiniteBudget.eNorm at *; omega))
  have hN1 := rmsnormRowF32_finite_reset_bound h lw.attnNorm w.cfg.rmsEps B.E_d B.E_inv B.E_w (by rw [hSz, hShape.1]) (by rw [hSz]; exact hw.hDModelPos) (by rw [hSz]; exact B.hDPow) B.hEdMax
    (h50 (1 + 2 * lIdx) h (by omega) hH) (hW _ _ hComm.hAttnNorm.1 hComm.hAttnNorm.2) B.hEpsF B.hEpsLo B.hEpsMax (by have := B.hScoreCap; omega)
  have hProjQkv : ∀ (M : TensorF32) (N : Nat) (x : Array UInt32), VecP2B x (B.eNorm + B.E_w) → VecP2B M.data B.E_w → VecP2B (matmulF32Row x M N w.cfg.dModel) B.eQkv := fun M N x hx hM u hu =>
    p2b_mono (matmulF32Row_finite_pow2_bound x M N w.cfg.dModel (B.eNorm + B.E_w) B.E_w B.eDotD B.heDotD8 B.hNcD B.hNcDLt (by have := B.hScoreCap; unfold FiniteBudget.eNorm; omega) hx hM u hu) (by unfold FiniteBudget.eQkv; omega)
  have hQFlat := hProjQkv lw.wq (w.cfg.nHeads * w.cfg.headDim) _ hN1 (hW _ _ hComm.hWq.1 hComm.hWq.2)
  have hKFlat := hProjQkv lw.wk (w.cfg.nKvHeads * w.cfg.headDim) _ hN1 (hW _ _ hComm.hWk.1 hComm.hWk.2)
  have hVFlat := hProjQkv lw.wv (w.cfg.nKvHeads * w.cfg.headDim) _ hN1 (hW _ _ hComm.hWv.1 hComm.hWv.2)
  have hSplitB : ∀ (v : Array UInt32) (nH hd E : Nat), VecP2B v E → ∀ r ∈ (splitHeads v nH hd).toList, VecP2B r E := fun v nH hd E hv r hr => by
    obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp hr; rw [Array.getElem_toList]; simp only [splitHeads, Array.getElem_ofFn, Elemwise.extractRowF32]; exact vecP2B_extract hv _ _
  have hRopeCap : B.eQkv + 23 ≤ 126 := by have := B.hScoreCap; unfold FiniteBudget.eQkv FiniteBudget.eNorm; omega
  have hQHeads : ∀ r ∈ (tokenQHeads w.cfg lw h pos).toList, VecP2B r B.eRope := fun r hr => by
    unfold tokenQHeads RoPE.ropeApplyTokenHeadsF32 at hr; rw [Array.toList_map, List.mem_map] at hr; obtain ⟨v, hv, rfl⟩ := hr
    exact ropeApplyHeadF32_finite_pow2_bound _ v pos B.eQkv hRopeCap (B.hRoPEDom pos hPos) (hSplitB _ _ _ _ hQFlat v hv)
  have hKHeads : ∀ r ∈ (tokenKHeads w.cfg lw h pos).toList, VecP2B r B.eRope := fun r hr => by
    unfold tokenKHeads RoPE.ropeApplyTokenHeadsF32 at hr; rw [Array.toList_map, List.mem_map] at hr; obtain ⟨v, hv, rfl⟩ := hr
    exact ropeApplyHeadF32_finite_pow2_bound _ v pos B.eQkv hRopeCap (B.hRoPEDom pos hPos) (hSplitB _ _ _ _ hKFlat v hv)
  have hVHeads : ∀ r ∈ (tokenVHeads w.cfg lw h).toList, VecP2B r B.eQkv := hSplitB _ _ _ _ hVFlat
  let cache' := appendKvCacheLayer cache (tokenKHeads w.cfg lw h pos) (tokenVHeads w.cfg lw h)
  have hAppendB : ∀ (arr : Array (Array (Array UInt32))) (newH : Array (Array UInt32)) (E : Nat),
      (∀ a ∈ arr.toList, ∀ v ∈ a.toList, VecP2B v E) → (∀ v ∈ newH.toList, VecP2B v E) →
      ∀ a ∈ (Array.ofFn (n := arr.size) fun i => (arr[i.val]).push (newH.getD i.val #[])).toList, ∀ v ∈ a.toList, VecP2B v E := fun arr newH E ha hn a haM v hvM => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haM; rw [Array.getElem_toList] at hvM; have hi' : i < arr.size := by simpa using hi
    simp only [Array.getElem_ofFn, Array.toList_push, List.mem_append, List.mem_singleton] at hvM
    rcases hvM with hOld | rfl
    · exact ha _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi')) v hOld
    · by_cases hlt : i < newH.size
      · simp only [Array.getD, hlt, ↓reduceDIte]; exact hn _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
      · simp only [Array.getD, hlt, ↓reduceDIte]; intro _ hx; simp at hx
  have hCache' : KvLayerBounded cache' B.eRope B.eQkv := ⟨hAppendB _ _ _ hCache.1 hKHeads, hAppendB _ _ _ hCache.2 hVHeads⟩
  let attnHeads := Array.ofFn (n := w.cfg.nHeads) fun hd => attnTokenFull (cache'.k.getD (kvHeadOf w.cfg hd.val) #[]) (cache'.v.getD (kvHeadOf w.cfg hd.val) #[]) ((tokenQHeads w.cfg lw h pos).getD hd.val #[]) w.cfg.attnScale pos w.cfg.headDim
  have hFetchB : ∀ (arr : Array (Array (Array UInt32))) (E : Nat), (∀ a ∈ arr.toList, ∀ v ∈ a.toList, VecP2B v E) → ∀ (kvh k : Nat), VecP2B (fullKvFetch (arr.getD kvh #[]) k) E := fun arr E hA kvh k => by
    unfold fullKvFetch; by_cases h1 : kvh < arr.size
    · rw [show arr.getD kvh #[] = arr[kvh]'h1 by simp [Array.getD, h1]]
      by_cases h2 : k < (arr[kvh]'h1).size
      · rw [show (arr[kvh]'h1).getD k #[] = (arr[kvh]'h1)[k]'h2 by simp [Array.getD, h2]]
        exact hA _ (Array.mem_toList_iff.mpr (Array.getElem_mem h1)) _ (Array.mem_toList_iff.mpr (Array.getElem_mem h2))
      · rw [show (arr[kvh]'h1).getD k #[] = #[] by simp [Array.getD, h2]]; intro _ hx; simp at hx
    · rw [show arr.getD kvh #[] = #[] by simp [Array.getD, h1]]; intro _ hx; simp [Array.getD] at hx
  have hAttnConcat : VecP2B (concatHeads attnHeads) (B.eQkv + 7 + 2 * B.hAttn) := by
    apply vecP2B_concatRows; intro r hr; obtain ⟨hd, _, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [Array.getElem_toList]; simp only [attnHeads, Array.getElem_ofFn]
    have hQGet : VecP2B ((tokenQHeads w.cfg lw h pos).getD hd #[]) B.eRope := by
      by_cases hq' : hd < (tokenQHeads w.cfg lw h pos).size <;> simp only [Array.getD, hq', ↓reduceDIte]
      · exact hQHeads _ (Array.mem_toList_iff.mpr (Array.getElem_mem hq'))
      · intro _ hx; simp at hx
    exact attnTokenFull_finite_pow2_bound _ _ _ w.cfg.attnScale pos w.cfg.headDim B.eRope B.eQkv B.eScale B.eHead B.hAttn
      B.heHead4 B.hHeadPow B.hHeadLt24 (B.hAttnBlk pos hPos) B.hScoreCap (by have := B.hAttnCap; unfold FiniteBudget.eQkv FiniteBudget.eNorm; omega)
      hQGet ⟨B.hScaleF, B.hScalePow⟩ (fun k _ => hFetchB cache'.k B.eRope hCache'.1 _ k) (fun k _ => hFetchB cache'.v B.eQkv hCache'.2 _ k)
  have hOProj : VecP2B _ B.eBase := fun x hx => p2b_mono
    (matmulF32Row_finite_pow2_bound (concatHeads attnHeads) lw.wo w.cfg.dModel (w.cfg.nHeads * w.cfg.headDim) (B.eQkv + 7 + 2 * B.hAttn) B.E_w B.eDotD B.heDotD8 (by rw [← hw.hDModelEq]; exact B.hNcD) (by rw [← hw.hDModelEq]; exact B.hNcDLt) (by have := B.hAttnCap; unfold FiniteBudget.eQkv FiniteBudget.eNorm; omega) hAttnConcat (hW _ _ hComm.hWo.1 hComm.hWo.2) x hx)
    (by unfold FiniteBudget.eBase; omega)
  let h1 := Elemwise.addResidualF32 h (matmulF32Row (concatHeads attnHeads) lw.wo w.cfg.dModel (w.cfg.nHeads * w.cfg.headDim))
  have h1Sz : h1.size = w.cfg.dModel := by simp [h1, Elemwise.addResidualF32_size, matmulF32Row, hSz]
  have hH1 : VecNatP2B h1 (1 + 2 * lIdx + 1) B.eBase := vecNatP2B_addResidual (by have := B.hLayer24; omega) (hStepMax _ (by omega)) hH hOProj
  have hN2 := rmsnormRowF32_finite_reset_bound h1 lw.ffnNorm w.cfg.rmsEps B.E_d B.E_inv B.E_w (by rw [h1Sz, hShape.2.2.2.2.2.1]) (by rw [h1Sz]; exact hw.hDModelPos) (by rw [h1Sz]; exact B.hDPow) B.hEdMax
    (h50 (1 + 2 * lIdx + 1) h1 (by omega) hH1) (hW _ _ hComm.hFfnNorm.1 hComm.hFfnNorm.2) B.hEpsF B.hEpsLo B.hEpsMax (by have := B.hScoreCap; omega)
  let swig := Elemwise.swigluRowF32 (matmulF32Row (RMSNorm.rmsnormRowF32 h1 lw.ffnNorm w.cfg.rmsEps) lw.wGate w.cfg.dFfn w.cfg.dModel)
    (matmulF32Row (RMSNorm.rmsnormRowF32 h1 lw.ffnNorm w.cfg.rmsEps) lw.wUp w.cfg.dFfn w.cfg.dModel)
  have hSwig : VecP2B swig (2 * B.eQkv + 1) := swigluRowF32_finite_pow2_bound _ _ B.eQkv (by have := B.hDownCap; unfold FiniteBudget.eQkv FiniteBudget.eNorm; omega)
    (hProjQkv lw.wGate w.cfg.dFfn _ hN2 (hW _ _ hComm.hWGate.1 hComm.hWGate.2)) (hProjQkv lw.wUp w.cfg.dFfn _ hN2 (hW _ _ hComm.hWUp.1 hComm.hWUp.2))
  have hDown : VecP2B (matmulF32Row swig lw.wDown w.cfg.dModel w.cfg.dFfn) B.eBase := fun x hx => p2b_mono
    (matmulF32Row_finite_pow2_bound swig lw.wDown w.cfg.dModel w.cfg.dFfn (2 * B.eQkv + 1) B.E_w B.eDotF B.heDotF8 B.hNcF B.hNcFLt (by have := B.hDownCap; unfold FiniteBudget.eQkv FiniteBudget.eNorm; omega) hSwig (hW _ _ hComm.hWDown.1 hComm.hWDown.2) x hx)
    (by unfold FiniteBudget.eBase; omega)
  have hRes : VecNatP2B (Elemwise.addResidualF32 h1 (matmulF32Row swig lw.wDown w.cfg.dModel w.cfg.dFfn)) (1 + 2 * (lIdx + 1)) B.eBase := by
    rw [show 1 + 2 * (lIdx + 1) = (1 + 2 * lIdx + 1) + 1 by omega]; exact vecNatP2B_addResidual (by have := B.hLayer24; omega) (hStepMax _ (by omega)) hH1 hDown
  dsimp only [forwardTokenLayerSeq, tokenPostQkvWithKv, tokenFfnSublayer]
  exact ⟨by rw [Elemwise.addResidualF32_size, h1Sz, matmulF32Row, Array.size_ofFn, Nat.min_self], hRes, hCache'⟩

/-- Egress & clamp-discharge guarantee: strictly finite (`¬isNaN`, `¬isInf`, `noSNaN`),
`canonicalizeEgressF32 u = u` (0 runtime insns), and `quantizeI8` / `toInt64Exact32` `invalid = false`! -/
def F32WholeNetSafe (u : UInt32) : Prop :=
  isFiniteF32 u ∧ (fromBits32 u).isNaN = false ∧ (fromBits32 u).isInf = false ∧ noSNaN (fromBits32 u) ∧
  canonicalizeEgressF32 u = u ∧ (∃ q : UInt8, quantizeI8 u f32One = some q ∧ (toInt64Exact32 (clampSymmetricI8F32 (mul32v u f32One))).2.invalid = false)

private theorem f32WholeNetSafe_of_finite {u : UInt32} (hf : isFiniteF32 u) : F32WholeNetSafe u := by
  have hnn : (fromBits32 u).isNaN = false := Bits.isNaN_eq_false_of_isFinite hf
  have hni : (fromBits32 u).isInf = false := Bits.isInf_eq_false_of_isFinite hf
  have hMul1 : isFiniteF32 (mul32v u f32One) := by
    have h1f : isFiniteF32 f32One := by decide
    have hRat : (decode (fromBits32 u)).rat * (decode (fromBits32 f32One)).rat = ratOf u := by change ratOf u * ratOf 0x3F80_0000 = ratOf u; rw [ratOf_one_eq, Rat.mul_one]
    unfold isFiniteF32; rw [fromBits32_mul32v, SSE.mul_finite hf h1f, hRat]; unfold IEEEFloat.Spec.finite
    by_cases h0 : ratOf u = 0
    · simp only [h0, ↓reduceIte]; unfold Bits.isFinite; cases ((fromBits32 u).sign != (fromBits32 f32One).sign) <;> decide
    · simp only [h0, ↓reduceIte]
      have hrep : Representable Format.binary32 (ratOf u) := by
        have hfin : (decode (fromBits32 u)).isFinite = true := hf
        cases hd : decode (fromBits32 u) with | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin | finite s be m => unfold ratOf; rw [hd]; exact ⟨.finite s be m, hd ▸ decode_valid _, rfl⟩
      obtain ⟨be, m, h1, h2, -, -⟩ := round_of_representable Format.binary32_wf .nearestEven hrep h0
      unfold Bits.isFinite; rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]; rfl
  obtain ⟨q, hq, hinv, _, _⟩ := quantizeI8_finite_noNaN u f32One hf (by decide) hMul1
  exact ⟨hf, hnn, hni, Bits.isSNaN_of_not_isNaN hnn, canonicalizeEgressF32_eq_of_not_isNaN u hnn, q, hq, hinv⟩

/-- **Capstone 2 — `WholeNetFiniteNoNaN` (`E9 09 [0x01, 0x00]` + `0xE9 14` `flags = 0x03`):**
Proves **100%** of hidden states, KV-cache entries across all `L` layers, output logits, and Softmax
probabilities satisfy `F32WholeNetSafe` (strictly finite, `¬isNaN`, `¬isInf`, `noSNaN`,
`canonicalizeEgressF32 u = u`, and `quantizeI8`/`toInt64Exact32` clamp discharge), PLUS direct
`quantizeI8Exact_eq_spec` on every Softmax probability! -/
theorem WholeNetFiniteNoNaN (w : TransformerWeights) (hw : WeightsShapeOk w)
    (hdrs : TransformerWeightHeaders) (maxWBits : UInt64) (hComm : CommittedWeightsValid w hdrs maxWBits)
    (B : FiniteBudget w maxWBits) (tokens : Array Nat) (hLen : tokens.size ≤ w.cfg.maxSeqLen) :
    let out := forwardSeq w tokens
    (∀ t (ht : t < out.hidden.size) i (hi : i < (out.hidden[t]'ht).size), F32WholeNetSafe ((out.hidden[t]'ht)[i]'hi)) ∧
    (∀ lc ∈ out.kvCache,
      (∀ kvh (hk : kvh < lc.k.size) p (hp : p < (lc.k[kvh]'hk).size) d (hd : d < ((lc.k[kvh]'hk)[p]'hp).size), F32WholeNetSafe (((lc.k[kvh]'hk)[p]'hp)[d]'hd)) ∧
      (∀ kvh (hk : kvh < lc.v.size) p (hp : p < (lc.v[kvh]'hk).size) d (hd : d < ((lc.v[kvh]'hk)[p]'hp).size), F32WholeNetSafe (((lc.v[kvh]'hk)[p]'hp)[d]'hd))) ∧
    (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size), F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
    (∀ t (ht : t < out.probs.size) i (hi : i < (out.probs[t]'ht).size),
      let p := (out.probs[t]'ht)[i]'hi
      F32WholeNetSafe p ∧ (toInt64Exact32 p).2.invalid = false ∧ i8ToInt (quantizeI8Exact p) = IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 p))) ∧
    (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < w.cfg.vocabSize) := by
  have hW := fun hdr t hV hL => tensorIngress_all_pow2 hdr t maxWBits B.E_w hV hL B.hMaxWNN B.hMaxWFin B.hMaxWFit B.hMaxWPow
  have hEmbData := hW _ _ hComm.hTokEmbed.1 hComm.hTokEmbed.2; have hFN := hW _ _ hComm.hFinalNorm.1 hComm.hFinalNorm.2; have hLM := hW _ _ hComm.hLmHead.1 hComm.hLmHead.2
  have hInitHs : ∀ v ∈ (tokens.map (tokenEmbedding w)).toList, v.size = w.cfg.dModel ∧ VecNatP2B v (1 + 2 * 0) B.eBase := by
    intro v hv; rw [Array.toList_map, List.mem_map] at hv; obtain ⟨tok, _, rfl⟩ := hv
    refine ⟨tokenEmbedding_size w hw tok, fun x hx => ?_⟩
    have hE := vecP2B_extract hEmbData _ _ x hx
    exact ⟨hE.1, Rat.le_trans hE.2 (by simp only [Nat.mul_zero, Nat.add_zero]; rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]; exact two_zpow_le (by unfold FiniteBudget.eBase FiniteBudget.eQkv FiniteBudget.eNorm; omega))⟩
  have hLayerAux : ∀ (rem lIdx : Nat), rem = w.layers.size - lIdx → lIdx ≤ w.layers.size → ∀ (hs : Array (Array UInt32)) (kvs : KvCache), hs.size ≤ w.cfg.maxSeqLen →
      (∀ v ∈ hs.toList, v.size = w.cfg.dModel ∧ VecNatP2B v (1 + 2 * lIdx) B.eBase) → (∀ lc ∈ kvs, KvLayerBounded lc B.eRope B.eQkv) →
      let res := forwardLayersListSeq w.cfg 0 (w.layers.toList.drop lIdx) hs kvs
      res.1.size = hs.size ∧ (∀ v ∈ res.1.toList, v.size = w.cfg.dModel ∧ VecNatP2B v (1 + 2 * w.cfg.nLayers) B.eBase) ∧ (∀ lc ∈ res.2, KvLayerBounded lc B.eRope B.eQkv) := by
    intro rem; induction rem with
    | zero =>
      intro lIdx hrem hLe hs kvs _ hHs _
      rw [List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; omega)]; dsimp only [forwardLayersListSeq]
      refine ⟨rfl, fun v hv => ⟨(hHs v hv).1, fun x hx => ⟨((hHs v hv).2 x hx).1,
        Rat.le_trans ((hHs v hv).2 x hx).2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by have := hw.hLayersSize; omega)) (Rat.le_of_lt (two_zpow_pos _)))⟩⟩, fun _ h => by cases h⟩
    | succ r ih =>
      intro lIdx hrem hLe hs kvs hHsMax hHs hKvs
      have hLt : lIdx < w.layers.size := by omega
      have hDrop : w.layers.toList.drop lIdx = (w.layers[lIdx]'hLt) :: w.layers.toList.drop (lIdx + 1) := by
        rw [list_drop_eq_cons lIdx w.layers.toList (by rw [Array.length_toList]; exact hLt), Array.getElem_toList]
      rw [hDrop]; dsimp only [forwardLayersListSeq]
      have hLwShape : LayerShapeOk w.cfg (w.layers[lIdx]'hLt) := hw.hLayers _ (Array.mem_toList_iff.mpr (Array.getElem_mem hLt))
      have hC0 : KvLayerBounded (kvs.headD (emptyKvCacheLayer w.cfg.nKvHeads)) B.eRope B.eQkv := by
        cases kvs with
        | nil => exact ⟨fun a ha v hv => by simp [emptyKvCacheLayer] at ha; obtain ⟨_, rfl⟩ := ha; simp at hv,
                        fun a ha v hv => by simp [emptyKvCacheLayer] at ha; obtain ⟨_, rfl⟩ := ha; simp at hv⟩
        | cons c _ => exact hKvs c List.mem_cons_self
      have hTokList : ∀ (ls : List (Array UInt32)) (pos : Nat) (c : KvCacheLayer), pos + ls.length ≤ w.cfg.maxSeqLen →
          (∀ x ∈ ls, x.size = w.cfg.dModel ∧ VecNatP2B x (1 + 2 * lIdx) B.eBase) → KvLayerBounded c B.eRope B.eQkv →
          let p := forwardLayerListSeq w.cfg (w.layers[lIdx]'hLt) pos ls c
          p.1.length = ls.length ∧ (∀ x ∈ p.1, x.size = w.cfg.dModel ∧ VecNatP2B x (1 + 2 * (lIdx + 1)) B.eBase) ∧ KvLayerBounded p.2 B.eRope B.eQkv := by
        intro ls; induction ls with
        | nil => intro _ c _ _ hC; exact ⟨rfl, (fun _ h => by cases h), hC⟩
        | cons x rest ihL =>
          intro pos c hPL hLs hC; dsimp only [forwardLayerListSeq]
          have hSt := forwardTokenLayerSeq_finite_bound w hw maxWBits B (w.layers[lIdx]'hLt) (hdrs.layers[lIdx]'(by have := hComm.hLayerSz; omega))
            hLwShape (hComm.hLayers lIdx hLt) x c pos lIdx (by simp at hPL; omega) (by rw [← hw.hLayersSize]; exact hLt) (hLs x List.mem_cons_self).1 (hLs x List.mem_cons_self).2 hC
          have hR := ihL (pos + 1) _ (by simp at hPL; omega) (fun y hy => hLs y (List.mem_cons_of_mem _ hy)) hSt.2.2
          refine ⟨by simp [hR.1], fun y hy => ?_, hR.2.2⟩
          rcases List.mem_cons.mp hy with rfl | hm
          · exact ⟨hSt.1, hSt.2.1⟩
          · exact hR.2.1 y hm
      have hOne := hTokList hs.toList 0 (kvs.headD (emptyKvCacheLayer w.cfg.nKvHeads)) (by simp [hHsMax]) hHs hC0
      have hNext := ih (lIdx + 1) (by omega) (by omega) (forwardLayerSeqFrom w.cfg (w.layers[lIdx]'hLt) hs (kvs.headD (emptyKvCacheLayer w.cfg.nKvHeads)) 0).1 kvs.tail
        (by rw [(forwardLayerSeqFrom_size _ _ _ _ _).1]; exact hHsMax) (fun v hv => hOne.2.1 v (by simpa [forwardLayerSeqFrom] using hv))
        (fun lc hlc => hKvs lc (by cases kvs with | nil => cases hlc | cons _ _ => exact List.mem_cons_of_mem _ hlc))
      refine ⟨by rw [hNext.1, (forwardLayerSeqFrom_size _ _ _ _ _).1], hNext.2.1, fun lc hlc => ?_⟩
      rcases List.mem_cons.mp hlc with rfl | hm
      · exact hOne.2.2
      · exact hNext.2.2 lc hm
  have hLayers := hLayerAux w.layers.size 0 (by omega) (Nat.zero_le _) (tokens.map (tokenEmbedding w)) (emptyKvCache w.cfg) (by simpa using hLen) hInitHs
    (fun lc hlc => by rw [emptyKvCache, List.mem_replicate] at hlc; rw [hlc.2]
                      exact ⟨fun a ha v hv => by simp [emptyKvCacheLayer] at ha; obtain ⟨_, rfl⟩ := ha; simp at hv,
                             fun a ha v hv => by simp [emptyKvCacheLayer] at ha; obtain ⟨_, rfl⟩ := ha; simp at hv⟩)
  simp only [List.drop_zero] at hLayers
  let finalHs := (forwardLayersListSeq w.cfg 0 w.layers.toList (tokens.map (tokenEmbedding w)) (emptyKvCache w.cfg)).1
  have hLogits : ∀ v ∈ finalHs.toList, VecP2B (matmulF32Row (RMSNorm.rmsnormRowF32 v w.finalNorm w.cfg.rmsEps) w.lmHead w.cfg.vocabSize w.cfg.dModel) (B.eNorm + B.E_w + B.E_w + B.eDotD) := by
    intro v hv; have ⟨hvSz, hvB⟩ := hLayers.2.1 v hv
    have hV50 : VecP2B v 50 := fun x hx => ⟨(hvB x hx).1, Rat.le_trans (hvB x hx).2
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow B.hLayerCap) (Rat.le_of_lt (two_zpow_pos _)))
        (by rw [two_zpow_mul]; exact two_zpow_le (by have := B.hHidden50; unfold FiniteBudget.eBase FiniteBudget.eQkv FiniteBudget.eNorm at *; omega)))⟩
    have hN := rmsnormRowF32_finite_reset_bound v w.finalNorm w.cfg.rmsEps B.E_d B.E_inv B.E_w (by rw [hvSz, hw.hFinalNorm]) (by rw [hvSz]; exact hw.hDModelPos) (by rw [hvSz]; exact B.hDPow) B.hEdMax
      hV50 hFN B.hEpsF B.hEpsLo B.hEpsMax (by have := B.hScoreCap; omega)
    exact matmulF32Row_finite_pow2_bound _ w.lmHead w.cfg.vocabSize w.cfg.dModel (B.eNorm + B.E_w) B.E_w B.eDotD B.heDotD8 B.hNcD B.hNcDLt (by have := B.hScoreCap; unfold FiniteBudget.eNorm; omega) hN hLM
  dsimp only [forwardSeq, forwardSeqFrom, finalizeHeadSeq]
  refine ⟨fun t ht i hi => f32WholeNetSafe_of_finite (((hLayers.2.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem ht))).2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))).1),
    fun lc hlc => ⟨fun kvh hk p hp d hd => f32WholeNetSafe_of_finite (((hLayers.2.2 lc hlc).1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hk)) _ (Array.mem_toList_iff.mpr (Array.getElem_mem hp)) _ (Array.mem_toList_iff.mpr (Array.getElem_mem hd))).1),
      fun kvh hk p hp d hd => f32WholeNetSafe_of_finite (((hLayers.2.2 lc hlc).2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hk)) _ (Array.mem_toList_iff.mpr (Array.getElem_mem hp)) _ (Array.mem_toList_iff.mpr (Array.getElem_mem hd))).1)⟩,
    fun t ht i hi => by simp only [Array.getElem_map] at hi ⊢; exact f32WholeNetSafe_of_finite (vecP2B_get (hLogits _ (Array.mem_toList_iff.mpr (Array.getElem_mem (by simp at ht; exact ht)))) i hi).1,
    fun t ht i hi => by
      simp only [Array.getElem_map] at hi ⊢; have ht' : t < finalHs.size := by simp at ht; exact ht
      have hSm := Softmax.softmax_finite_noNaN (matmulF32Row (RMSNorm.rmsnormRowF32 (finalHs[t]'ht') w.finalNorm w.cfg.rmsEps) w.lmHead w.cfg.vocabSize w.cfg.dModel)
        (by simp [matmulF32Row, hw.hVocabPos]) (by simp [matmulF32Row, B.hVocab24]) (fun j hj => (vecP2B_get (hLogits _ (Array.mem_toList_iff.mpr (Array.getElem_mem ht'))) j hj).1) i hi
      have hQEx := quantizeI8Exact_eq_spec _ hSm.1 (by have := hSm.2.1; grind) (by have := hSm.2.2.1; grind)
      exact ⟨f32WholeNetSafe_of_finite hSm.1, hQEx.1, hQEx.2.1⟩,
    fun t ht => by
      simp only [Array.getElem_map]; have ht' : t < finalHs.size := by simp at ht; exact ht
      simpa [matmulF32Row] using greedyArgmaxF32_lt (matmulF32Row (RMSNorm.rmsnormRowF32 (finalHs[t]'ht') w.finalNorm w.cfg.rmsEps) w.lmHead w.cfg.vocabSize w.cfg.dModel) (by simp [matmulF32Row, hw.hVocabPos])⟩

/-! ## Section 4: Capstone 3 — `MachineRefinesSpec` (`E9 09 [0x01, 0x00]`) -/

/-- **Capstone 3 — `MachineRefinesSpec` (`E9 09 [0x01, 0x00]` / `fpContract = 0x01`):**
bundles `FpContract.ieeeRne1f80Det`, `FpBridge.certified_threadShell_fpState_invariant` (92/92
blocks `MXCSR = 0x1F80`), `ELF.checkTextNoDeniedControl_sound`, `Ct.checkCtHwFpInstr_rejects_secret`,
`NoStuck.zen5Erratum1625_no_faulting_fp_load`, and `Avx512.LeafKernel`! -/
theorem MachineRefinesSpec :
    (IxCC.Recheck.BinaryCert.FpContract.ieeeRne1f80Det.toUInt8 = 0x01 ∧ IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0x01 = some .ieeeRne1f80Det ∧
     (∀ b : UInt8, b.toNat ≥ 2 → IxCC.Recheck.BinaryCert.FpContract.ofUInt8? b = none)) ∧
    (UInt32.ofNat IxCC.X86.Exe.ThreadShell.defaultMxcsr = IxCC.X86.ByteEval.defaultMxcsr ∧
     ∀ {input : IxCC.X86.Exe.ThreadShell.ThreadInput} (cert : IxCC.X86.Exe.ThreadShell.Certified input),
       IxCC.X86.Exe.fileBase + cert.checked.bytes.size < 2 ^ 64 →
       let pl := cert.checked.plan.placement
       let spec : IxCC.X86.Exe.ThreadShell.ThreadSpec :=
         { arity := input.arity, root := input.root, reduce := input.reduce, reduceMode := input.reduceMode,
           layout := input.layout, data := IxCC.X86.Exe.fileBase + pl.dataOffset, sharedInputSize := input.sharedInputSize }
       IxCC.X86.ELFRead.slice cert.checked.bytes (IxCC.X86.Exe.ThreadShell.mxcsrStubOffset pl) IxCC.X86.Exe.ThreadShell.ldmxcsrStubBytes.size = some IxCC.X86.Exe.ThreadShell.ldmxcsrStubBytes ∧
       (∀ b : Fin 92, IxCC.X86.Exe.Thread.FpBridge.BlockFpByteEvalCovered spec b.val)) ∧
    (∀ {allowedRanges : List (Nat × Nat)} {text : ByteArray}, IxCC.X86.ELF.checkTextNoDeniedControl allowedRanges text = .ok () →
      ∀ {off : Nat}, off ∈ IxCC.X86.ELF.scanTextOffsets text →
        match IxCC.X86.Fp.isDeniedControlAt (text.toList.drop off) with
        | none => True | some (_, len) => IxCC.X86.ELF.inAllowedRanges allowedRanges off len = true) ∧
    (∀ {off : Nat} {rip : IxCC.X86.Word} {abs : IxCC.X86.Ct.AbsState} {instr : IxCC.X86.Fp.FpInstr},
      IxCC.X86.Ct.absHasSecret abs = true → IxCC.X86.Ct.checkCtHwFpInstr off rip abs instr = .error { offset := off, rip, operation := none, kind := .secretHwFpOp }) ∧
    ((∀ {st : IxCC.X86.Spec.SpecState} {addr : IxCC.X86.Word} {width : Nat}, IxCC.X86.Spec.zen5Erratum1625Safe st addr width → ∃ bs, IxCC.X86.Spec.readFp? st addr width = .ok bs ∧ bs.size = width) ∧
     (∀ {st : IxCC.X86.Spec.SpecState} {addr : IxCC.X86.Word} {width : Nat}, IxCC.X86.Spec.isPageCrossing addr width = true → IxCC.X86.Spec.readFp? st addr width = .error { access := .read, address := addr, bytes := width }) ∧
     (∀ {st : IxCC.X86.Spec.SpecState} {addr : IxCC.X86.Word} {width : Nat}, IxCC.X86.Memory.rangeAllowed st.mem.readable addr width = false → IxCC.X86.Spec.readFp? st addr width = .error { access := .read, address := addr, bytes := width })) ∧
    (IxCC.X86.ELF.checkTextNoDeniedControl [] IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.emitBytes = .ok () ∧
     (IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.fpSeq.countP IxCC.X86.Fp.FpInstr.isFma) = 4 ∧
     (IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.fpSeq.all fun i => !i.isMxcsrControl) = true ∧
     (IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.fpSeq.any fun | .vmulps512 .. => true | _ => false) = false ∧
     IxCC.X86.Avx2.Avx512.LeafKernel.blake2b512_g_8way_zmm.fpSeq = [] ∧
     IxCC.X86.Avx2.Avx512.LeafKernel.blake2b512_compress_8way_zmm.fpSeq = [] ∧
     IxCC.X86.Avx2.Avx512.LeafKernel.goldilocks_butterfly_8way_zmm.fpSeq = []) := by
  refine ⟨⟨rfl, rfl, fun b hb => IxCC.Recheck.BinaryCert.FpContract.ofUInt8?_none_of_ge_two b hb⟩,
    ⟨IxCC.X86.Exe.Thread.FpBridge.defaultMxcsr_eq_byteEval, fun cert hfit => let h := IxCC.X86.Exe.Thread.FpBridge.certified_threadShell_fpState_invariant cert hfit; ⟨h.1, h.2.2.2⟩⟩,
    fun hok _ hvis => IxCC.X86.ELF.checkTextNoDeniedControl_sound hok hvis, fun hsec => IxCC.X86.Ct.checkCtHwFpInstr_rejects_secret hsec,
    ⟨fun hsafe => IxCC.X86.Spec.zen5Erratum1625_no_faulting_fp_load hsafe, fun hcross => IxCC.X86.Spec.zen5Erratum1625_rejects_page_crossing hcross, fun hunmap => IxCC.X86.Spec.zen5Erratum1625_rejects_unmapped hunmap⟩,
    ⟨IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_elf_no_denied_control, IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_explicit_fma.1,
     IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_explicit_fma.2.1, IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_explicit_fma.2.2,
     IxCC.X86.Avx2.Avx512.LeafKernel.crypto_ntt_leafKernels_zero_hwfp.1, IxCC.X86.Avx2.Avx512.LeafKernel.crypto_ntt_leafKernels_zero_hwfp.2.1,
     IxCC.X86.Avx2.Avx512.LeafKernel.crypto_ntt_leafKernels_zero_hwfp.2.2⟩⟩

/-! ## Section 5: Non-Vacuity Witnesses (`IxE2EAudit`-Ready) -/

/-- Construct a valid `0xE9 14` `TensorBlobHeader` with `flags = 0x03` (`FLAG_FINITE_ONLY` + `FLAG_CANONICAL_QNAN`). -/
def mkCommittedF32Header (dims : List Nat) (maxAbsBits : UInt64) : TensorBlobHeader :=
  { tag0 := TENSOR_BLOB_TAG_0, tag1 := TENSOR_BLOB_TAG_1, verMajor := 1, verMinor := 0, dtypeCode := 0x01,
    flags := TensorBlobFlags.wholeNetFiniteFlags, rank := UInt8.ofNat dims.length, dims := dims,
    maxAbsBits := maxAbsBits, payloadLen := UInt64.ofNat (expectedPayloadLen .f32 (Shape.numel ⟨dims⟩)) }

private def witnessCfg : TransformerConfig :=
  { nLayers := 1, dModel := 2, nHeads := 1, nKvHeads := 1, headDim := 2, dFfn := 2, vocabSize := 2, maxSeqLen := 4,
    rmsEps := 0x3727_C5AC, attnScale := f32One, ropeInvFreqs := #[f32One] }
private def mkConstMat (r c : Nat) (val : UInt32) : TensorF32 := ⟨Shape.mat r c, Array.replicate (r * c) val, by simp [Shape.mat, Shape.numel]⟩
private def witnessLayer : LayerWeights :=
  { attnNorm := #[0x3F00_0000, 0x3F00_0000], wq := mkConstMat 2 2 0x3F00_0000, wk := mkConstMat 2 2 0x3F00_0000,
    wv := mkConstMat 2 2 0x3F00_0000, wo := mkConstMat 2 2 0x3F00_0000, ffnNorm := #[0x3F00_0000, 0x3F00_0000],
    wGate := mkConstMat 2 2 0x3F00_0000, wUp := mkConstMat 2 2 0x3F00_0000, wDown := mkConstMat 2 2 0x3F00_0000 }
private def witnessWeights : TransformerWeights :=
  { cfg := witnessCfg, tokEmbed := mkConstMat 2 2 0x3F00_0000, layers := #[witnessLayer],
    finalNorm := #[0x3F00_0000, 0x3F00_0000], lmHead := mkConstMat 2 2 0x3F00_0000 }
private theorem witnessShapeOk : WeightsShapeOk witnessWeights :=
  { hLayersSize := rfl, hDModelPos := by decide, hHeadsPos := by decide, hKvHeadsPos := by decide,
    hHeadDimPos := by decide, hDModelEq := rfl, hDFfnPos := by decide, hVocabPos := by decide,
    hEmbed := rfl, hFinalNorm := rfl, hLmHead := rfl,
    hLayers := fun lw hlw => by simp [witnessWeights] at hlw; subst hlw; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
private def witnessLayerHdr : LayerWeightHeaders :=
  { attnNorm := mkCommittedF32Header [2] 0x3F80_0000, wq := mkCommittedF32Header [2, 2] 0x3F80_0000,
    wk := mkCommittedF32Header [2, 2] 0x3F80_0000, wv := mkCommittedF32Header [2, 2] 0x3F80_0000,
    wo := mkCommittedF32Header [2, 2] 0x3F80_0000, ffnNorm := mkCommittedF32Header [2] 0x3F80_0000,
    wGate := mkCommittedF32Header [2, 2] 0x3F80_0000, wUp := mkCommittedF32Header [2, 2] 0x3F80_0000, wDown := mkCommittedF32Header [2, 2] 0x3F80_0000 }
private def witnessHeaders : TransformerWeightHeaders :=
  { tokEmbed := mkCommittedF32Header [2, 2] 0x3F80_0000, layers := #[witnessLayerHdr],
    finalNorm := mkCommittedF32Header [2] 0x3F80_0000, lmHead := mkCommittedF32Header [2, 2] 0x3F80_0000 }
private theorem witnessLayerCommitted : LayerWeightsCommittedValid witnessLayer witnessLayerHdr 0x3F80_0000 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩
private theorem witnessCommitted : CommittedWeightsValid witnessWeights witnessHeaders 0x3F80_0000 :=
  { hTokEmbed := ⟨by decide +kernel, by decide +kernel⟩, hFinalNorm := ⟨by decide +kernel, by decide +kernel⟩,
    hLmHead := ⟨by decide +kernel, by decide +kernel⟩, hLayerSz := rfl,
    hLayers := fun i hi => by have hi0 : i = 0 := (by simp [witnessWeights] at hi; omega); subst hi0; exact witnessLayerCommitted }
private theorem ratOf_eps_1e5_bounds : (2 : Rat) ^ (-19 : Int) ≤ ratOf 0x3727_C5AC ∧ ratOf 0x3727_C5AC ≤ (2 : Rat) ^ (120 : Int) := by
  have ⟨_, h⟩ := ratOf_f32_normal (u := 0x3727_C5AC) (s := false) (be := 110) (m := 2606508) (by decide) (by decide)
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at h; rw [h]; constructor
  · have h1 : (2 : Rat) ^ (-19 : Int) = ((2 ^ 21 : Nat) : Rat) * (2 : Rat) ^ (-40 : Int) := by rw [RatPow.natCast_two_pow 21, two_zpow_mul]; rfl
    rw [h1]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide)) (Rat.le_of_lt (two_zpow_pos _))
  · exact Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (nat_le_two_zpow (k := 24) (by decide)) (Rat.le_of_lt (two_zpow_pos _))) (by rw [two_zpow_mul]; exact Rat.le_refl)) (two_zpow_le (by decide))
private def witnessBudget : FiniteBudget witnessWeights 0x3F80_0000 :=
  { E_w := 0, E_inv := 10, E_d := 1, eDotD := 8, eDotF := 8, eHead := 4, eScale := 0, hAttn := 0, eLayers := 2,
    hMaxWFit := by decide, hMaxWNN := by decide, hMaxWFin := by decide,
    hMaxWPow := by change ratOf 0x3F80_0000 ≤ 1; rw [ratOf_one_eq]; exact Rat.le_refl,
    hEdMax := by decide, hDPow := by decide, hEpsF := by decide, hEpsLo := ratOf_eps_1e5_bounds.1, hEpsMax := ratOf_eps_1e5_bounds.2,
    hScaleF := by decide, hScalePow := by change (ratOf 0x3F80_0000).abs ≤ 1; rw [ratOf_one_eq]; decide,
    heDotD8 := by decide, hNcD := by decide, hNcDLt := by decide, heDotF8 := by decide, hNcF := by decide, hNcFLt := by decide,
    heHead4 := by decide, hHeadPow := by decide, hHeadLt24 := by decide, hVocab24 := by decide,
    hAttnBlk := fun pos hpos => by dsimp only [witnessWeights, witnessCfg] at hpos; unfold numCausalBlocks KV_BLOCK; omega,
    hRoPEDom := fun pos hpos j hj => by
      dsimp only [witnessWeights, witnessCfg] at hpos hj ⊢
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have h4 : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> (change ropeAngleInDomain (RoPE.ropeAngleF32 _ f32One) = true; decide),
    hLayerCap := by decide, hLayer24 := by decide, hScoreCap := by decide, hAttnCap := by decide, hDownCap := by decide, hHidden50 := by decide }

/-- **Non-Vacuity Witness 1 (`batchThreadChunkInvariant_nonvacuous`):** instantiates Capstone 1 across two distinct execution configs. -/
theorem batchThreadChunkInvariant_nonvacuous :
    let cfg₁ : ExecConfig := { batchSize := 2, prefillChunks := [4], cacheLen := 0, pageSize := 64, splitK := 1, splitKV := 1, nThreads := 1, simdTier := .zmm512 }
    let cfg₂ : ExecConfig := { batchSize := 2, prefillChunks := [2, 1], cacheLen := 1, pageSize := 1, splitK := 2, splitKV := 2, nThreads := 4, simdTier := .xmm128 }
    let prompts : Array (Array Nat) := #[#[0, 1, 0, 1], #[1, 1, 0, 0]]
    ∃ (h₁ : 0 < (forwardConfigured witnessWeights cfg₁ prompts 4).size) (h₂ : 0 < (forwardConfigured witnessWeights cfg₂ prompts 4).size),
      (forwardConfigured witnessWeights cfg₁ prompts 4)[0]'h₁ = (forwardConfigured witnessWeights cfg₂ prompts 4)[0]'h₂ ∧
      ((forwardConfigured witnessWeights cfg₁ prompts 4)[0]'h₁).nextTokens = ((forwardConfigured witnessWeights cfg₂ prompts 4)[0]'h₂).nextTokens := by
  let cfg₁ : ExecConfig := { batchSize := 2, prefillChunks := [4], cacheLen := 0, pageSize := 64, splitK := 1, splitKV := 1, nThreads := 1, simdTier := .zmm512 }
  let cfg₂ : ExecConfig := { batchSize := 2, prefillChunks := [2, 1], cacheLen := 1, pageSize := 1, splitK := 2, splitKV := 2, nThreads := 4, simdTier := .xmm128 }
  let prompts : Array (Array Nat) := #[#[0, 1, 0, 1], #[1, 1, 0, 0]]
  obtain ⟨⟨h₁, h₂, _, _, heq, _, _, htok⟩, _, _, _, _, _⟩ := BatchThreadChunkInvariant witnessWeights witnessShapeOk cfg₁ cfg₂ prompts 4 0 (by decide)
  exact ⟨h₁, h₂, heq, htok⟩

/-- **Non-Vacuity Witness 2 (`wholeNetFiniteNoNaN_nonvacuous`):** instantiates Capstone 2 on concrete `0xE9 14` `flags = 0x03` weights. -/
theorem wholeNetFiniteNoNaN_nonvacuous :
    let out := forwardSeq witnessWeights #[0, 1, 0, 1]
    out.logits.size = 4 ∧ (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size), F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
    (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < 2) := by
  have h := WholeNetFiniteNoNaN witnessWeights witnessShapeOk witnessHeaders 0x3F80_0000 witnessCommitted witnessBudget #[0, 1, 0, 1] (by decide)
  refine ⟨by simp [forwardSeq, forwardSeqFrom, finalizeHeadSeq, witnessWeights, forwardLayersListSeq, forwardLayerSeqFrom_size], h.2.2.1, h.2.2.2.2⟩

/-- **Non-Vacuity Witness 3 (`machineRefinesSpec_nonvacuous`):** instantiates Capstone 3 + dirty-`MXCSR` reset + 92/92 blocks + `@[ct]` + Zen 5 load. -/
theorem machineRefinesSpec_nonvacuous :
    IxCC.Recheck.BinaryCert.FpContract.ieeeRne1f80Det.toUInt8 = 0x01 ∧ IxCC.Recheck.BinaryCert.FpContract.ofUInt8? 0x02 = none ∧
    (IxCC.X86.Exe.ThreadShell.threadShell (default : IxCC.X86.Exe.ThreadShell.ThreadSpec)).blocks.size = 92 ∧
    (∃ st' : IxCC.X86.ByteEval.FpState,
      IxCC.X86.ByteEval.fpRun IxCC.X86.Exe.ThreadShell.ldmxcsrStubBytes 0x400000 5
        { base := { core := { registers := IxCC.X86.Registers.zero.set .rsp 0x10000,
                              memory := { bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true } },
                    rip := 0x400000 }, mxcsr := 0xFFC0 } = .ok st' ∧ st'.mxcsr = IxCC.X86.ByteEval.defaultMxcsr) ∧
    (IxCC.X86.Ct.checkCtHwFpInstr 0 0 { (default : IxCC.X86.Ct.AbsState) with roMem := .secret } (.vfmadd213ps512 .zmm0 .zmm1 .zmm2) =
      .error { offset := 0, rip := 0, operation := none, kind := .secretHwFpOp }) ∧
    (∃ bs : ByteArray, IxCC.X86.Spec.readFp?
      { gprs := fun _ => 0, xmms := fun _ => default, mem := { bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true }, rip := 0 }
      0x1000 64 = .ok bs ∧ bs.size = 64) ∧
    IxCC.X86.ELF.checkTextNoDeniedControl [] IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.emitBytes = .ok () := by
  have hM := MachineRefinesSpec
  obtain ⟨st', hrun, hmx, _, _, _⟩ := IxCC.X86.Exe.Thread.FpBridge.ldmxcsrStubBytes_standalone_fpRun 0x400000
    { base := { core := { registers := IxCC.X86.Registers.zero.set .rsp 0x10000,
                          memory := { bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true } },
                rip := 0x400000 }, mxcsr := 0xFFC0 }
    (retAddr := 0) rfl (by decide) (by decide) rfl
  have hMemSafe : IxCC.X86.Spec.zen5Erratum1625Safe
      { gprs := fun _ => 0, xmms := fun _ => default, mem := { bytes := fun _ => 0, readable := fun _ => true, writable := fun _ => true }, rip := 0 }
      0x1000 64 := ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨hM.1.1, hM.1.2.2 0x02 (by decide), (IxCC.X86.Exe.Thread.FpBridge.all_92_blocks_fpByteEval_verified default).1,
    ⟨st', hrun, hmx⟩, hM.2.2.2.1 (by decide), hM.2.2.2.2.1.1 hMemSafe, hM.2.2.2.2.2.1⟩

end IxNN
