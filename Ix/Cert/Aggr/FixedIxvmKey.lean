import MultiStark.FixedIxvmKey
import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.MultiStarkRefinement.MutationControl
import Ix.Cert.MultiStarkRefinement.WireDeserialize

/-! # Fixed `IxVM` Verifying-Key Equivalence & Universal AST Pins (`Ix.Cert.Aggr.FixedIxvmKey`)

Formalizes and certifies `MultiStark.FixedIxvmKey` (table-backed `kind = 0` `IxVM` verifying
key inside `MultiStark::ix_aggr`, preserving the `allowed_digest` ABI and generic
`SystemDeserialize`/`StarkVerifier` for `kind = 1` and Shape 17):

1. **Exact Flat-Table Equivalence (`tabledSys_eq_readSystem`):**
   For every Protocol `v6` verifying key `vkBytes` accepted by `parseIxvmKey`:
   - `digestWords (Address.blake3Pure vkBytes).hash` matches `packDigest8 (Address.blake3Pure vkBytes)`
     word-for-word across all 8 little-endian `u32` words;
   - Every circuit's `nodes`, `zeros`, `lookups`, `lookup.args`, 13-word metadata row
     (including `stage2Width` and `prepIdxPlus1`), `18 + 7 * N` transcript seed+shape limbs,
     and optional preprocessed commitment cap in `FlatIxvmTables.ofParsed` match the decoded
     `SysCircuit` / `StarkSystem` identically;
   - The `O(1)` table-backed evaluator `evalAtFixedModel` (modeling `FixedIxvmKey::eval_at_fixed`)
     equals `Ix.Cert.MultiStark.sweepGraph?` at every node of every circuit;
   - `foldRootsFixedModel`, `logupFingerprintFixedModel`, `circuitMemsegWidthFixedModel`, and
     `circuitRowWeightFixedModel` equal `Ix.Cert.MultiStark.{oodFold, logupFingerprint?,
     circuitMemsegWidth?, circuitRowWeight}` identically.
2. **Universal Kernel-Checked AST Pins (`aggregateProgramWithIxvmKey_ast_pinned`):**
   Pins `MultiStark::ix_aggr` (all 19 shapes `0..18`), `Aggregation`'s fixed `kind = 0` and
   generic `kind = 1` / Shape 17 / Shape 18 handlers, `FixedIxvmKey::{assert_vk_digest,
   eval_at_fixed, ood_loop_fixed, verify_shard_fixed, verify_batch_fixed,
   assert_batch_bounds_fixed, assert_closure_widths_ok_fixed}` (including fixed-table height
   binding `OodLoopFixedBindsFixedHeights`), and generic `StarkVerifier::{verify_batch,
   verify_shard}`, lifting universally to EVERY `vkBytes` passed to `withIxvmKey`.
3. **Constructive Mutation Negative Controls:**
   Dropping `FixedIxvmKey::ood_loop_fixed`'s fixed-table height assertion or dropping
   `FixedIxvmKey::assert_vk_digest`'s digest checks breaks the pins.
4. **Stage-Isolated Fixed-`IxVM`-VK End-to-End Composition (`aggregated_root_sound_fixed_ixvm`):**
   Lifts `aggregated_root_sound` directly to `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKey`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only. -/

universe u

namespace Ix.Cert.Aggr

open Aiur Aiur.Generic Aiur.Modules Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open CertiFri CertiFri.P3
open Ix.Cert.MultiStark
open Ix.Cert.MultiStarkRefinement
open Ix.DynamicLink
open MultiStark.FixedIxvmKey
open _root_.Aggr

/-! ## 1. Conversion `ParsedIxvmKey` → `Ix.Cert.MultiStark` Types & Digest Parity -/

/-- Convert a decoded `SysNodeData` into `Ix.Cert.MultiStark.GraphNode`. -/
def sysNodeDataToGraphNode : SysNodeData → GraphNode
  | .const v => .const (Goldilocks.ofNat v)
  | .var src off col =>
      let s := match src with
        | 0 => ColSource.preprocessed
        | 1 => ColSource.main
        | _ => ColSource.stage2
      let o := if off == 0 then RowOffset.current else RowOffset.next
      .var s o col
  | .publicInput idx => .publicInput idx
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

/-- Convert a decoded `SysLookupData` into `Ix.Cert.MultiStark.CompiledLookup`. -/
def sysLookupDataToCompiled (lk : SysLookupData) : CompiledLookup :=
  { multiplicity := lk.multiplicity, args := lk.args }

/-- Convert a decoded `SysCircuitData` into `Ix.Cert.MultiStark.SysCircuit`. -/
def sysCircuitDataToSysCircuit (c : SysCircuitData) : SysCircuit :=
  { mainWidth := c.mainWidth
    preprocessedWidth := c.preprocessedWidth
    preprocessedHeight := c.preprocessedHeight
    maxConstraintDegree := c.maxConstraintDegree
    lookupGroupSize := c.lookupGroupSize
    lookupPrefixLen := c.lookupPrefixLen
    nodes := c.nodes.map sysNodeDataToGraphNode
    zeros := c.zeros
    lookups := c.lookups.map sysLookupDataToCompiled }

/-- Convert decoded `SysParamsData` into `Ix.Cert.MultiStark.StarkParams`. -/
def sysParamsDataToStarkParams (p : SysParamsData) : StarkParams :=
  { logBlowup := p.logBlowup
    capHeight := p.capHeight
    logFinalPolyLen := p.logFinalPolyLen
    maxLogArity := p.maxLogArity
    numQueries := p.numQueries
    commitPowBits := p.commitPowBits
    queryPowBits := p.queryPowBits }

theorem sysCircuitData_logupGroupCount_eq (c : SysCircuitData) :
    (sysCircuitDataToSysCircuit c).logupGroupCount = c.logupGroupCount := by
  simp [sysCircuitDataToSysCircuit, SysCircuit.logupGroupCount, SysCircuitData.logupGroupCount]

theorem sysCircuitData_stage2Width_eq (c : SysCircuitData) :
    (sysCircuitDataToSysCircuit c).stage2Width = c.stage2Width := by
  simp [SysCircuit.stage2Width, SysCircuitData.stage2Width, sysCircuitData_logupGroupCount_eq]

theorem sysCircuitData_constraintCount_eq (c : SysCircuitData) :
    (sysCircuitDataToSysCircuit c).constraintCount = c.constraintCount := by
  simp [SysCircuit.constraintCount, SysCircuitData.constraintCount,
    SysCircuitData.stage2Width, sysCircuitDataToSysCircuit, sysCircuitData_logupGroupCount_eq]

/-- `digestWords` matches `packDigest8` word-for-word on every `Address.blake3Pure vkBytes`. -/
theorem digestWords_eq_packDigest8 (vkBytes : ByteArray) (i : Fin 8) :
    (((digestWords (Address.blake3Pure vkBytes).hash).getD i.val 0 : Nat) : Fp) =
      packDigest8 (Address.blake3Pure vkBytes) i := by
  fin_cases i <;> rfl

/-- `digestWords d` always has length `8`, and each entry is `< 2^32 < Goldilocks.order`. -/
theorem digestWords_size_and_bound (d : ByteArray) :
    (digestWords d).size = 8 ∧ ∀ i : Fin 8, (digestWords d).getD i.val 0 < Goldilocks.order := by
  refine ⟨rfl, fun i => ?_⟩
  have hb : ∀ k, (d.data.getD k 0).toNat < 256 := fun k => UInt8.toNat_lt _
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  have h0 := hb (4 * i.val)
  have h1 := hb (4 * i.val + 1)
  have h2 := hb (4 * i.val + 2)
  have h3 := hb (4 * i.val + 3)
  fin_cases i
  all_goals
    dsimp [digestWords, Array.getD] at h0 h1 h2 h3 ⊢
    omega

/-! ## 2. Structural Invariants of `parseIxvmKey` -/

private theorem except_bind_ok' {α β : Type} {x : Except String α} {f : α → Except String β}
    {r : β} (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- Well-formedness predicate for a single decoded `SysNodeData` at index `idx`. -/
def SysNodeData.WellFormedAt (idx : Nat) : SysNodeData → Prop
  | .const v => v < Goldilocks.order
  | .var src off _ => src ≤ 2 ∧ off ≤ 1
  | .publicInput _ => True
  | .isFirstRow | .isLastRow | .isTransition => True
  | .add a b | .sub a b | .mul a b => a < idx ∧ b < idx
  | .neg a => a < idx

theorem SysNodeData.wellFormedAt_implies_childrenBefore {idx : Nat} {nd : SysNodeData}
    (h : nd.WellFormedAt idx) : (sysNodeDataToGraphNode nd).ChildrenBefore idx := by
  cases nd with
  | const _ | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition =>
      simp [sysNodeDataToGraphNode, GraphNode.ChildrenBefore, GraphNode.childrenInRange]
  | add a b | sub a b | mul a b =>
      simp [sysNodeDataToGraphNode, GraphNode.ChildrenBefore, GraphNode.childrenInRange,
        h.1, h.2]
  | neg a =>
      simp [sysNodeDataToGraphNode, GraphNode.ChildrenBefore, GraphNode.childrenInRange, h]

private theorem readNodesGo_spec (bytes : ByteArray) :
    ∀ (rem pos nodeIdx : Nat) (acc res : Array SysNodeData) (pos' : Nat),
      acc.size = nodeIdx →
      (∀ i (hi : i < acc.size), acc[i].WellFormedAt i) →
      readNodesGo bytes pos nodeIdx rem acc = .ok (res, pos') →
      res.size = nodeIdx + rem ∧ ∀ i (hi : i < res.size), res[i].WellFormedAt i := by
  intro rem
  induction rem with
  | zero =>
    intro pos nodeIdx acc res pos' hsize hwf h
    simp only [readNodesGo, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by omega, hwf⟩
  | succ rem ih =>
    intro pos nodeIdx acc res pos' hsize hwf h
    unfold readNodesGo at h
    obtain ⟨⟨tagB, p1⟩, _, h1⟩ := except_bind_ok' h
    obtain ⟨⟨nd, p2⟩, hnd, h2⟩ := except_bind_ok' h1
    have hndWf : nd.WellFormedAt nodeIdx := by
      have hmodEq : MultiStark.modulus = Goldilocks.order := rfl
      match htag : tagB.toNat with
      | 0 =>
        simp only [htag] at hnd
        obtain ⟨⟨c, _⟩, hc, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩
        unfold readU16LE at hc
        obtain ⟨⟨b0, _⟩, _, hc1⟩ := except_bind_ok' hc
        obtain ⟨⟨b1, _⟩, _, hc2⟩ := except_bind_ok' hc1
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc2
        rcases hc2 with ⟨rfl, _⟩
        have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
        have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
        simp only [SysNodeData.WellFormedAt]; omega
      | 1 =>
        simp only [htag] at hnd
        obtain ⟨⟨c, _⟩, _, hc⟩ := except_bind_ok' hnd
        split at hc
        · next hlt =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, _⟩
          simpa [SysNodeData.WellFormedAt, hmodEq] using hlt
        · cases hc
      | 2 =>
        simp only [htag] at hnd
        obtain ⟨⟨idxB, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; trivial
      | 3 =>
        simp only [htag, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hnd
        rcases hnd with ⟨rfl, _⟩; trivial
      | 4 =>
        simp only [htag, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hnd
        rcases hnd with ⟨rfl, _⟩; trivial
      | 5 =>
        simp only [htag, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hnd
        rcases hnd with ⟨rfl, _⟩; trivial
      | 6 =>
        simp only [htag] at hnd
        obtain ⟨⟨a, _⟩, _, ha⟩ := except_bind_ok' hnd
        obtain ⟨⟨b, _⟩, _, hb⟩ := except_bind_ok' ha
        split at hb
        · next hab =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
          exact hab
        · cases hb
      | 7 =>
        simp only [htag] at hnd
        obtain ⟨⟨a, _⟩, _, ha⟩ := except_bind_ok' hnd
        obtain ⟨⟨b, _⟩, _, hb⟩ := except_bind_ok' ha
        split at hb
        · next hab =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
          exact hab
        · cases hb
      | 8 =>
        simp only [htag] at hnd
        obtain ⟨⟨a, _⟩, _, ha⟩ := except_bind_ok' hnd
        obtain ⟨⟨b, _⟩, _, hb⟩ := except_bind_ok' ha
        split at hb
        · next hab =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
          exact hab
        · cases hb
      | 9 =>
        simp only [htag] at hnd
        obtain ⟨⟨a, _⟩, _, ha⟩ := except_bind_ok' hnd
        split at ha
        · next hlt =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, _⟩
          exact hlt
        · cases ha
      | 10 =>
        simp only [htag] at hnd
        obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; exact ⟨by omega, by omega⟩
      | 11 =>
        simp only [htag] at hnd
        obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; exact ⟨by omega, by omega⟩
      | 12 =>
        simp only [htag] at hnd
        obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; exact ⟨by omega, by omega⟩
      | 13 =>
        simp only [htag] at hnd
        obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; exact ⟨by omega, by omega⟩
      | 14 =>
        simp only [htag] at hnd
        obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; exact ⟨by omega, by omega⟩
      | 15 =>
        simp only [htag] at hnd
        obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok' hnd
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩; exact ⟨by omega, by omega⟩
      | _ + 16 =>
        simp only [htag] at hnd
        cases hnd
    have hacc' : ∀ i (hi : i < (acc.push nd).size), (acc.push nd)[i].WellFormedAt i := by
      intro i hi
      rw [Array.size_push] at hi
      by_cases hlt : i < acc.size
      · rw [Array.getElem_push_lt hlt]
        exact hwf i hlt
      · have heq : i = acc.size := by omega
        subst heq
        rw [Array.getElem_push_eq]
        simpa [hsize] using hndWf
    have hstep := ih p2 (nodeIdx + 1) (acc.push nd) res pos'
      (by simp [hsize]) hacc' h2
    exact ⟨by omega, hstep.2⟩

/-- Well-formedness invariants guaranteed for every circuit decoded by `readCircuit`. -/
def SysCircuitData.WellFormed (c : SysCircuitData) : Prop :=
  (c.preprocessedWidth == 0) = (c.preprocessedHeight == 0) ∧
  1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ 8 ∧
  c.lookupPrefixLen ≤ c.nodes.size ∧
  (∀ i (hi : i < c.nodes.size), c.nodes[i].WellFormedAt i)

theorem SysCircuitData.wellFormed_topological {c : SysCircuitData} (h : c.WellFormed) :
    (sysCircuitDataToSysCircuit c).Topological := by
  intro i node hnode
  unfold sysCircuitDataToSysCircuit at hnode
  simp only [Array.getElem?_map, Option.map_eq_some_iff] at hnode
  rcases hnode with ⟨nd, hnd, rfl⟩
  have hi : i < c.nodes.size := by
    cases Nat.lt_or_ge i c.nodes.size with
    | inl hlt => exact hlt
    | inr hge => rw [Array.getElem?_eq_none hge] at hnd; cases hnd
  have hndEq : c.nodes[i] = nd := by
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hnd
    exact hnd
  rw [← hndEq]
  exact SysNodeData.wellFormedAt_implies_childrenBefore (h.2.2.2.2 i hi)

private theorem readCircuit_wellFormed {bytes : ByteArray} {pos pos' : Nat} {c : SysCircuitData}
    (h : readCircuit bytes pos = .ok (c, pos')) : c.WellFormed := by
  unfold readCircuit at h
  obtain ⟨⟨_, p1⟩, _, h1⟩ := except_bind_ok' h
  obtain ⟨⟨pw, p2⟩, _, h2⟩ := except_bind_ok' h1
  obtain ⟨⟨ph, p3⟩, _, h3⟩ := except_bind_ok' h2
  have hpwph : (pw == 0) = (ph == 0) := by
    cases hc : ((pw == 0) == (ph == 0)) with
    | true => exact beq_iff_eq.mp hc
    | false => simp [hc, bind, Except.bind] at h3
  simp only [hpwph, beq_self_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h3
  cases hpow : (ph == 0 || (ph &&& (ph - 1)) == 0) with
  | false => simp [hpow] at h3
  | true =>
    simp only [hpow, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h3
    obtain ⟨⟨_, p4⟩, _, h4⟩ := except_bind_ok' h3
    obtain ⟨⟨kB, p5⟩, _, h5⟩ := except_bind_ok' h4
    cases hk : (decide (1 ≤ kB.toNat) && decide (kB.toNat ≤ 8)) with
    | false => simp [hk] at h5
    | true =>
      simp only [hk, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨ncount, p6⟩, _, h6⟩ := except_bind_ok' h5
      obtain ⟨⟨lplen, p7⟩, _, h7⟩ := except_bind_ok' h6
      cases hlp : decide (lplen ≤ ncount) with
      | false => simp [hlp] at h7
      | true =>
        simp only [hlp, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h7
        have hlpLe : lplen ≤ ncount := of_decide_eq_true hlp
        obtain ⟨⟨nodes, p8⟩, hnodes, h8⟩ := except_bind_ok' h7
        obtain ⟨hnsize, hnwf⟩ := readNodesGo_spec bytes ncount p7 0 (Array.mkEmpty ncount)
          nodes p8 rfl (fun _ hi => by simp at hi) hnodes
        obtain ⟨⟨_, p9⟩, _, h9⟩ := except_bind_ok' h8
        obtain ⟨⟨_, p10⟩, _, h10⟩ := except_bind_ok' h9
        obtain ⟨⟨_, p11⟩, _, h11⟩ := except_bind_ok' h10
        obtain ⟨⟨_, _⟩, _, h12⟩ := except_bind_ok' h11
        simp only [Except.ok.injEq, Prod.mk.injEq] at h12
        rcases h12 with ⟨rfl, _⟩
        exact ⟨hpwph, hk.1, hk.2, by omega, hnwf⟩

private theorem readCircuitsGo_spec (bytes : ByteArray) :
    ∀ (rem pos : Nat) (acc res : Array SysCircuitData) (pos' : Nat),
      (∀ c ∈ acc, c.WellFormed) →
      readCircuitsGo bytes pos rem acc = .ok (res, pos') →
      res.size = acc.size + rem ∧ ∀ c ∈ res, c.WellFormed := by
  intro rem
  induction rem with
  | zero =>
    intro pos acc res pos' hwf h
    simp only [readCircuitsGo, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by omega, hwf⟩
  | succ rem ih =>
    intro pos acc res pos' hwf h
    unfold readCircuitsGo at h
    obtain ⟨⟨c, p1⟩, hc, h1⟩ := except_bind_ok' h
    have hcWf := readCircuit_wellFormed hc
    have hacc' : ∀ x ∈ acc.push c, x.WellFormed := by
      intro x hx
      rw [Array.mem_push] at hx
      rcases hx with hx | rfl
      · exact hwf x hx
      · exact hcWf
    have hstep := ih p1 (acc.push c) res pos' hacc' h1
    rw [Array.size_push] at hstep
    exact ⟨by omega, hstep.2⟩

private theorem readOptIndicesGo_size (bytes : ByteArray) :
    ∀ (rem pos cnt : Nat) (hasCommit : Bool) (acc res : Array (Option Nat)) (pos' : Nat),
      readOptIndicesGo bytes pos cnt hasCommit rem acc = .ok (res, pos') →
      res.size = acc.size + rem := by
  intro rem
  induction rem with
  | zero =>
    intro pos cnt hasCommit acc res pos' h
    simp only [readOptIndicesGo, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; omega
  | succ rem ih =>
    intro pos cnt hasCommit acc res pos' h
    unfold readOptIndicesGo at h
    obtain ⟨⟨v, p1⟩, _, h1⟩ := except_bind_ok' h
    split at h1
    · have hstep := ih p1 cnt hasCommit (acc.push none) res pos' h1
      rw [Array.size_push] at hstep; omega
    · cases hasCommit with
      | false => simp [bind, Except.bind] at h1
      | true =>
        simp only [↓reduceIte, pure, Except.pure, bind, Except.bind] at h1
        cases hv : (v == cnt) with
        | false => simp [hv] at h1
        | true =>
          simp only [hv, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h1
          have hstep := ih p1 (cnt + 1) true (acc.push (some v)) res pos' h1
          rw [Array.size_push] at hstep; omega

private theorem readBytesExact_size {bytes : ByteArray} {pos n pos' : Nat} {out : ByteArray}
    (h : readBytesExact bytes pos n = .ok (out, pos')) : out.size = n := by
  unfold readBytesExact at h
  split at h
  · next hle =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    simp only [ByteArray.size_extract]
    omega
  · cases h

private theorem readOptCommit_size {bytes : ByteArray} {pos pos' : Nat} {out : Option ByteArray}
    (h : readOptCommit bytes pos = .ok (out, pos')) :
    ∀ cap, out = some cap → cap.size = 32 := by
  unfold readOptCommit at h
  obtain ⟨⟨tagB, p1⟩, _, h1⟩ := except_bind_ok' h
  match htag : tagB.toNat with
  | 0 =>
    simp only [htag, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, _⟩
    intro _ hsome; cases hsome
  | 1 =>
    simp only [htag] at h1
    obtain ⟨⟨n, p2⟩, _, h2⟩ := except_bind_ok' h1
    cases hn : (n == 1) with
    | false => simp [hn, bind, Except.bind] at h2
    | true =>
      simp only [hn, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h2
      obtain ⟨⟨cap, p3⟩, hcap, h3⟩ := except_bind_ok' h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3
      rcases h3 with ⟨rfl, _⟩
      intro cap' heq
      cases heq
      exact readBytesExact_size hcap
  | _ + 2 =>
    simp only [htag] at h1
    cases h1

/-- Structural invariants guaranteed by any successful `parseIxvmKey bytes = .ok pk`:
exact 32-byte header digest, matching preprocessed-index array length, 32-byte single-root
preprocessed cap when present, and `WellFormed` (topological, canonical constants, valid
group sizes & lookup prefixes) for every circuit. -/
theorem parseIxvmKey_invariants {bytes : ByteArray} {pk : ParsedIxvmKey}
    (h : parseIxvmKey bytes = .ok pk) :
    pk.vkDigestBytes.size = 32 ∧
    pk.preprocessedIndices.size = pk.circuits.size ∧
    (∀ cap, pk.preprocessedCommit = some cap → cap.size = 32) ∧
    (∀ c ∈ pk.circuits, c.WellFormed) := by
  unfold parseIxvmKey at h
  obtain ⟨⟨protoVer, p1⟩, _, h1⟩ := except_bind_ok' h
  cases hpv : (protoVer == 6) with
  | false => simp [hpv, bind, Except.bind] at h1
  | true =>
    simp only [hpv, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h1
    obtain ⟨⟨extDeg, p2⟩, _, h2⟩ := except_bind_ok' h1
    cases hed : (extDeg == 3) with
    | false => simp [hed, bind, Except.bind] at h2
    | true =>
      simp only [hed, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h2
      obtain ⟨⟨fb, p3⟩, _, h3⟩ := except_bind_ok' h2
      cases hfb : (fb == 1) with
      | false => simp [hfb, bind, Except.bind] at h3
      | true =>
        simp only [hfb, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h3
        obtain ⟨⟨_, p4⟩, hvk, h4⟩ := except_bind_ok' h3
        obtain ⟨⟨_, q1⟩, _, hq1⟩ := except_bind_ok' h4
        obtain ⟨⟨_, q2⟩, _, hq2⟩ := except_bind_ok' hq1
        obtain ⟨⟨_, q3⟩, _, hq3⟩ := except_bind_ok' hq2
        obtain ⟨⟨_, q4⟩, _, hq4⟩ := except_bind_ok' hq3
        obtain ⟨⟨_, q5⟩, _, hq5⟩ := except_bind_ok' hq4
        obtain ⟨⟨_, q6⟩, _, hq6⟩ := except_bind_ok' hq5
        obtain ⟨⟨_, q7⟩, _, hq7⟩ := except_bind_ok' hq6
        obtain ⟨⟨n, q8⟩, _, hq8⟩ := except_bind_ok' hq7
        obtain ⟨⟨circuits, q9⟩, hcircs, hq9⟩ := except_bind_ok' hq8
        obtain ⟨⟨commit, q10⟩, hcom, hq10⟩ := except_bind_ok' hq9
        obtain ⟨⟨indices, q11⟩, hidx, hq11⟩ := except_bind_ok' hq10
        cases heof : (q11 == bytes.size) with
        | false => simp [heof, bind, Except.bind] at hq11
        | true =>
          simp only [heof, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hq11
          subst hq11
          obtain ⟨hcSize, hcWf⟩ := readCircuitsGo_spec bytes n q8 (Array.mkEmpty n)
            circuits q9 (fun _ hx => by simp at hx) hcircs
          have hiSize := readOptIndicesGo_size bytes n q10 0 commit.isSome
            (Array.mkEmpty n) indices q11 hidx
          simp only [Array.size_mkEmpty, Nat.zero_add] at hcSize hiSize
          exact ⟨readBytesExact_size hvk, by omega, readOptCommit_size hcom, hcWf⟩

/-! ## 3. Exact Flat-Table Layout Theorems (`FlatIxvmTables.ofParsed`) -/

private theorem array_getElem?_append_left_lt {α : Type} (a b : Array α) {i : Nat}
    (hi : i < a.size) : (a ++ b)[i]? = a[i]? := by
  rw [← Array.getElem?_toList, Array.toList_append,
    List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

private theorem array_getElem?_append_right_offset {α : Type} (a b : Array α) {j : Nat} :
    (a ++ b)[a.size + j]? = b[j]? := by
  rw [← Array.getElem?_toList, Array.toList_append,
    List.getElem?_append_right (by simp), Array.length_toList,
    Nat.add_sub_cancel_left, Array.getElem?_toList]

private theorem array_getElem?_push_lt {α : Type} (a : Array α) (x : α) {i : Nat}
    (hi : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [Array.getElem?_push, if_pos hi]

private theorem addLookups_spec :
    ∀ (lks : List SysLookupData) (ids : Array Nat) (lkRows : Array LookupSpan),
      let res := addLookups lks ids lkRows
      ids.size ≤ res.1.size ∧
      lkRows.size + lks.length = res.2.size ∧
      (∀ j < ids.size, res.1[j]? = ids[j]?) ∧
      (∀ j < lkRows.size, res.2[j]? = lkRows[j]?) ∧
      (∀ (l : Nat) (hl : l < lks.length),
        ∃ lkSp, res.2[lkRows.size + l]? = some lkSp ∧
          lkSp.multiplicity = lks[l].multiplicity ∧
          lkSp.argCount = lks[l].args.size ∧
          ∀ a (ha : a < lks[l].args.size), res.1[lkSp.argBase + a]? = some lks[l].args[a]) := by
  intro lks
  induction lks with
  | nil =>
    intro ids lkRows
    exact ⟨Nat.le_refl _, by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ hl => by simp at hl⟩
  | cons lk rest ih =>
    intro ids lkRows
    let argBase := ids.size
    let ids' := ids ++ lk.args
    let sp0 : LookupSpan := ⟨lk.multiplicity, argBase, lk.args.size⟩
    let lkRows' := lkRows.push sp0
    have hih := ih ids' lkRows'
    dsimp only [addLookups]
    have hidsLe : ids.size ≤ ids'.size := by simp [ids']
    have hlkSize : lkRows'.size = lkRows.size + 1 := Array.size_push ..
    refine ⟨Nat.le_trans hidsLe hih.1, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, ← hih.2.1, hlkSize]; omega
    · intro j hj
      rw [hih.2.2.1 j (Nat.lt_of_lt_of_le hj hidsLe)]
      exact array_getElem?_append_left_lt ids lk.args hj
    · intro j hj
      rw [hih.2.2.2.1 j (by rw [hlkSize]; omega)]
      exact array_getElem?_push_lt lkRows sp0 hj
    · intro l hl
      cases l with
      | zero =>
        refine ⟨sp0, ?_, rfl, rfl, ?_⟩
        · rw [Nat.add_zero, hih.2.2.2.1 lkRows.size (by rw [hlkSize]; omega)]
          simp [lkRows']
        · intro a ha
          have hlt : argBase + a < ids'.size := by simp [ids', argBase]; omega
          rw [hih.2.2.1 (argBase + a) hlt]
          simpa [ids', argBase, Array.getElem?_eq_getElem ha] using
            array_getElem?_append_right_offset ids lk.args (j := a)
      | succ l' =>
        have hl' : l' < rest.length := by simpa using hl
        obtain ⟨lkSp, hget, hm, hac, harg⟩ := hih.2.2.2.2 l' hl'
        have hidx : lkRows.size + (l' + 1) = lkRows'.size + l' := by rw [hlkSize]; omega
        rw [hidx]
        exact ⟨lkSp, hget, hm, hac, harg⟩

private theorem addCircuits_spec :
    ∀ (items : List (SysCircuitData × Option Nat))
      (nodes : Array SysNodeData) (ids : Array Nat)
      (lkRows : Array LookupSpan) (circRows : Array (Array Nat))
      (spans : Array CircuitSpan),
      let res := addCircuits items nodes ids lkRows circRows spans
      nodes.size ≤ res.1.size ∧
      ids.size ≤ res.2.1.size ∧
      lkRows.size ≤ res.2.2.1.size ∧
      circRows.size + items.length = res.2.2.2.1.size ∧
      spans.size + items.length = res.2.2.2.2.size ∧
      (∀ j < nodes.size, res.1[j]? = nodes[j]?) ∧
      (∀ j < ids.size, res.2.1[j]? = ids[j]?) ∧
      (∀ j < lkRows.size, res.2.2.1[j]? = lkRows[j]?) ∧
      (∀ j < circRows.size, res.2.2.2.1[j]? = circRows[j]?) ∧
      (∀ j < spans.size, res.2.2.2.2[j]? = spans[j]?) ∧
      (∀ (ci : Nat) (hci : ci < items.length),
        let c := items[ci].1
        let prepPlus1 := match items[ci].2 with | none => 0 | some v => v + 1
        ∃ sp : CircuitSpan,
          res.2.2.2.2[spans.size + ci]? = some sp ∧
          res.2.2.2.1[circRows.size + ci]? = some
            #[ sp.nodeBase, c.nodes.size, sp.zeroBase, c.zeros.size,
               c.maxConstraintDegree, sp.lookupBase, c.lookups.size,
               c.lookupGroupSize, c.mainWidth, c.preprocessedWidth,
               c.preprocessedHeight, c.stage2Width, prepPlus1 ] ∧
          (∀ i (hi : i < c.nodes.size), res.1[sp.nodeBase + i]? = some c.nodes[i]) ∧
          (∀ z (hz : z < c.zeros.size), res.2.1[sp.zeroBase + z]? = some c.zeros[z]) ∧
          (∀ l (hl : l < c.lookups.size),
            ∃ lkSp, res.2.2.1[sp.lookupBase + l]? = some lkSp ∧
              lkSp.multiplicity = c.lookups[l].multiplicity ∧
              lkSp.argCount = c.lookups[l].args.size ∧
              ∀ a (ha : a < c.lookups[l].args.size),
                res.2.1[lkSp.argBase + a]? = some c.lookups[l].args[a])) := by
  intro items
  induction items with
  | nil =>
    intro nodes ids lkRows circRows spans
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp, by simp,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ hci => by simp at hci⟩
  | cons hd rest ih =>
    rcases hd with ⟨c, prepOpt⟩
    intro nodes ids lkRows circRows spans
    let nodeBase := nodes.size
    let nodes' := nodes ++ c.nodes
    let zeroBase := ids.size
    let ids1 := ids ++ c.zeros
    let lkBase := lkRows.size
    let lkRes := addLookups c.lookups.toList ids1 lkRows
    let ids2 := lkRes.1
    let lkRows' := lkRes.2
    let prepPlus1 := match prepOpt with | none => 0 | some v => v + 1
    let cRow : Array Nat :=
      #[ nodeBase, c.nodes.size, zeroBase, c.zeros.size,
         c.maxConstraintDegree, lkBase, c.lookups.size,
         c.lookupGroupSize, c.mainWidth, c.preprocessedWidth,
         c.preprocessedHeight, c.stage2Width, prepPlus1 ]
    let circRows' := circRows.push cRow
    let sp0 : CircuitSpan := ⟨nodeBase, zeroBase, lkBase⟩
    let spans' := spans.push sp0
    have hlk := addLookups_spec c.lookups.toList ids1 lkRows
    have hih := ih nodes' ids2 lkRows' circRows' spans'
    dsimp only [addCircuits]
    have hnodesLe : nodes.size ≤ nodes'.size := by simp [nodes']
    have hids1Le : ids.size ≤ ids1.size := by simp [ids1]
    have hids2Le : ids1.size ≤ ids2.size := hlk.1
    have hlkLe : lkRows.size ≤ lkRows'.size := by have := hlk.2.1; omega
    have hcircSize : circRows'.size = circRows.size + 1 := Array.size_push ..
    have hspanSize : spans'.size = spans.size + 1 := Array.size_push ..
    refine ⟨Nat.le_trans hnodesLe hih.1,
            Nat.le_trans (Nat.le_trans hids1Le hids2Le) hih.2.1,
            Nat.le_trans hlkLe hih.2.2.1,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, ← hih.2.2.2.1, hcircSize]; omega
    · rw [List.length_cons, ← hih.2.2.2.2.1, hspanSize]; omega
    · intro j hj
      rw [hih.2.2.2.2.2.1 j (Nat.lt_of_lt_of_le hj hnodesLe)]
      exact array_getElem?_append_left_lt nodes c.nodes hj
    · intro j hj
      rw [hih.2.2.2.2.2.2.1 j (Nat.lt_of_lt_of_le hj (Nat.le_trans hids1Le hids2Le))]
      rw [hlk.2.2.1 j (Nat.lt_of_lt_of_le hj hids1Le)]
      exact array_getElem?_append_left_lt ids c.zeros hj
    · intro j hj
      rw [hih.2.2.2.2.2.2.2.1 j (Nat.lt_of_lt_of_le hj hlkLe)]
      exact hlk.2.2.2.1 j hj
    · intro j hj
      rw [hih.2.2.2.2.2.2.2.2.1 j (by rw [hcircSize]; omega)]
      exact array_getElem?_push_lt circRows cRow hj
    · intro j hj
      rw [hih.2.2.2.2.2.2.2.2.2.1 j (by rw [hspanSize]; omega)]
      exact array_getElem?_push_lt spans sp0 hj
    · intro ci hci
      cases ci with
      | zero =>
        refine ⟨sp0, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Nat.add_zero, hih.2.2.2.2.2.2.2.2.2.1 spans.size (by rw [hspanSize]; omega)]
          simp [spans']
        · rw [Nat.add_zero, hih.2.2.2.2.2.2.2.2.1 circRows.size (by rw [hcircSize]; omega)]
          simp [circRows', cRow, sp0, prepPlus1]
        · intro i hi
          have hlt : nodeBase + i < nodes'.size := by simp [nodes', nodeBase]; omega
          rw [hih.2.2.2.2.2.1 (nodeBase + i) hlt]
          simpa [nodes', nodeBase, Array.getElem?_eq_getElem hi] using
            array_getElem?_append_right_offset nodes c.nodes (j := i)
        · intro z hz
          have hlt1 : zeroBase + z < ids1.size := by simp [ids1, zeroBase]; omega
          rw [hih.2.2.2.2.2.2.1 (zeroBase + z) (Nat.lt_of_lt_of_le hlt1 hids2Le)]
          rw [hlk.2.2.1 (zeroBase + z) hlt1]
          simpa [ids1, zeroBase, Array.getElem?_eq_getElem hz] using
            array_getElem?_append_right_offset ids c.zeros (j := z)
        · intro l hl
          have hl' : l < c.lookups.toList.length := by simpa using hl
          obtain ⟨lkSp, hget, hm, hac, harg⟩ := hlk.2.2.2.2 l hl'
          have hlkLt : lkBase + l < lkRows'.size := by
            have hsz := hlk.2.1
            change lkRows.size + l < lkRows'.size
            rw [← hsz, Array.length_toList]; omega
          refine ⟨lkSp, ?_, by simpa using hm, by simpa using hac, ?_⟩
          · rw [hih.2.2.2.2.2.2.2.1 (lkBase + l) hlkLt]
            exact hget
          · intro a ha
            have ha' : a < c.lookups.toList[l].args.size := by simpa using ha
            have hargSome := harg a ha'
            have hargLt : lkSp.argBase + a < ids2.size := by
              cases Nat.lt_or_ge (lkSp.argBase + a) ids2.size with
              | inl h => exact h
              | inr hge => rw [Array.getElem?_eq_none hge] at hargSome; cases hargSome
            rw [hih.2.2.2.2.2.2.1 (lkSp.argBase + a) hargLt]
            simpa using hargSome
      | succ ci' =>
        have hci' : ci' < rest.length := by simpa using hci
        have hidxC : circRows.size + (ci' + 1) = circRows'.size + ci' := by rw [hcircSize]; omega
        have hidxS : spans.size + (ci' + 1) = spans'.size + ci' := by rw [hspanSize]; omega
        rw [hidxS, hidxC]
        exact hih.2.2.2.2.2.2.2.2.2.2 ci' hci'

private theorem zipCircuitsWithPrep_length :
    ∀ (cs : List SysCircuitData) (ps : List (Option Nat)),
      (zipCircuitsWithPrep cs ps).length = cs.length
  | [], _ => rfl
  | _ :: cs, [] => by simp [zipCircuitsWithPrep, zipCircuitsWithPrep_length cs []]
  | _ :: cs, _ :: ps => by simp [zipCircuitsWithPrep, zipCircuitsWithPrep_length cs ps]

private theorem zipCircuitsWithPrep_getElem :
    ∀ (cs : List SysCircuitData) (ps : List (Option Nat)) (ci : Nat)
      (hci : ci < cs.length),
      (zipCircuitsWithPrep cs ps)[ci]'(by rw [zipCircuitsWithPrep_length]; exact hci) =
        (cs[ci], ps[ci]?.join) := by
  intro cs
  induction cs with
  | nil => intro _ _ hci; simp at hci
  | cons c cs ih =>
    intro ps ci hci
    cases ps with
    | nil =>
      cases ci with
      | zero => simp [zipCircuitsWithPrep]
      | succ ci' => simpa [zipCircuitsWithPrep] using ih [] ci' (by simpa using hci)
    | cons p ps' =>
      cases ci with
      | zero => simp [zipCircuitsWithPrep]
      | succ ci' => simpa [zipCircuitsWithPrep] using ih ps' ci' (by simpa using hci)

/-- Exact table sizes of `FlatIxvmTables.ofParsed pk digestBytes`. -/
theorem flatTables_sizes (pk : ParsedIxvmKey) (digestBytes : ByteArray) :
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    tbl.circuits.size = pk.circuits.size ∧
    tbl.circuitSpans.size = pk.circuits.size ∧
    tbl.tlimbs.size = 18 + 7 * pk.circuits.size ∧
    tbl.digestWords.size = 8 ∧
    tbl.hasCommit = (if pk.preprocessedCommit.isSome then 1 else 0) ∧
    tbl.prepCap.size = (if pk.preprocessedCommit.isSome then 4 else 0) := by
  dsimp only [FlatIxvmTables.ofParsed]
  have hspec := addCircuits_spec
    (zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList)
    #[] #[] #[] #[] #[]
  have hlen : (zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList).length =
      pk.circuits.size := by
    rw [zipCircuitsWithPrep_length, Array.length_toList]
  have htlimbs : (buildTlimbs pk).size = 18 + 7 * pk.circuits.size := by
    unfold buildTlimbs
    have hflat : (pk.circuits.toList.flatMap circuitShapeLimbs).length = 7 * pk.circuits.size := by
      have hlen7 : ∀ cs : List SysCircuitData, (cs.flatMap circuitShapeLimbs).length = 7 * cs.length := by
        intro cs
        induction cs with
        | nil => simp
        | cons c rest ih =>
          simp only [List.flatMap_cons, List.length_append, circuitShapeLimbs, List.length_cons,
            List.length_nil, ih]
          omega
      rw [hlen7, Array.length_toList]
    have hd4 : (digest32Limbs pk.vkDigestBytes).toList.length = 4 := rfl
    simp only [List.size_toArray, List.length_append, List.length_cons, List.length_nil,
      hd4, hflat]
    omega
  refine ⟨?_, ?_, htlimbs, rfl, ?_, ?_⟩
  · have h := hspec.2.2.2.1; simp [hlen] at h; exact h.symm
  · have h := hspec.2.2.2.2.1; simp [hlen] at h; exact h.symm
  · cases pk.preprocessedCommit <;> rfl
  · cases pk.preprocessedCommit <;> rfl

/-- Exact per-circuit lookup correspondence between `FlatIxvmTables.ofParsed pk digestBytes`
and `pk.circuits[ci]` for every `ci < pk.circuits.size`: every `key_node(node_base + i)`,
`key_id(zero_base + z)`, `key_lookup(lookup_base + l)`, `key_id(arg_base + a)`, and
13-field `key_circuit(ci)` row matches `pk.circuits[ci]` identically! -/
theorem flatTables_circuit_lookup (pk : ParsedIxvmKey) (digestBytes : ByteArray)
    (ci : Nat) (hci : ci < pk.circuits.size) :
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    let c := pk.circuits[ci]
    let prepPlus1 := match pk.preprocessedIndices[ci]?.join with | none => 0 | some v => v + 1
    ∃ sp : CircuitSpan,
      tbl.circuitSpans[ci]? = some sp ∧
      tbl.circuits[ci]? = some
        #[ sp.nodeBase, c.nodes.size, sp.zeroBase, c.zeros.size,
           c.maxConstraintDegree, sp.lookupBase, c.lookups.size,
           c.lookupGroupSize, c.mainWidth, c.preprocessedWidth,
           c.preprocessedHeight, c.stage2Width, prepPlus1 ] ∧
      (∀ i (hi : i < c.nodes.size), tbl.nodes[sp.nodeBase + i]? = some c.nodes[i]) ∧
      (∀ z (hz : z < c.zeros.size), tbl.ids[sp.zeroBase + z]? = some c.zeros[z]) ∧
      (∀ l (hl : l < c.lookups.size),
        ∃ lkSp, tbl.lookups[sp.lookupBase + l]? = some lkSp ∧
          lkSp.multiplicity = c.lookups[l].multiplicity ∧
          lkSp.argCount = c.lookups[l].args.size ∧
          ∀ a (ha : a < c.lookups[l].args.size),
            tbl.ids[lkSp.argBase + a]? = some c.lookups[l].args[a]) := by
  dsimp only [FlatIxvmTables.ofParsed]
  let items := zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList
  have hspec := addCircuits_spec items #[] #[] #[] #[] #[]
  have hciList : ci < pk.circuits.toList.length := by simpa using hci
  have hciItems : ci < items.length := by
    dsimp only [items]; rw [zipCircuitsWithPrep_length]; exact hciList
  have hzip := zipCircuitsWithPrep_getElem pk.circuits.toList pk.preprocessedIndices.toList ci hciList
  have hitem := hspec.2.2.2.2.2.2.2.2.2.2 ci hciItems
  have hgetIdx : pk.preprocessedIndices.toList[ci]? = pk.preprocessedIndices[ci]? := by
    simp
  simpa [items, hzip, hgetIdx] using hitem

/-! ## 4. Semantic OOD & Preamble Equivalence (`tabledSys_eq_readSystem`) -/

/-- Exact recursive model of `FixedIxvmKey::eval_at_fixed` using `O(1)` `nodes[nodeBase + i]?`
table lookups. -/
def evalAtFixedModel (nodes : Array SysNodeData) (nodeBase : Nat)
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) : Nat → Nat → Option EF
  | 0, _ => none
  | fuel + 1, i =>
    match nodes[nodeBase + i]? with
    | none => none
    | some (.const v) => some (GoldilocksExt3.embed (Goldilocks.ofNat v))
    | some (.var src off col) =>
      let row := match src, off with
        | 0, 0 => prepCur
        | 0, _ => prepNext
        | 1, 0 => mainCur
        | 1, _ => mainNext
        | _, 0 => s2Cur
        | _, _ => s2Next
      row[col]?
    | some (.publicInput idx) => publics[idx]?
    | some .isFirstRow => some isFirst
    | some .isLastRow => some isLast
    | some .isTransition => some isTrans
    | some (.add a b) => do
      let va ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel a
      let vb ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel b
      pure (va.add vb)
    | some (.sub a b) => do
      let va ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel a
      let vb ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel b
      pure (va.sub vb)
    | some (.mul a b) => do
      let va ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel a
      let vb ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel b
      pure (va.mul vb)
    | some (.neg a) => do
      let va ← evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
        publics isFirst isLast isTrans fuel a
      pure va.neg

private def evalGraphStep? (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) (vals : Array EF) (node : GraphNode) : Option EF :=
  match node with
  | .const c => some (GoldilocksExt3.embed c)
  | .var src off col =>
    let row := match src, off with
      | .preprocessed, .current => prepCur
      | .preprocessed, .next => prepNext
      | .main, .current => mainCur
      | .main, .next => mainNext
      | .stage2, .current => s2Cur
      | .stage2, .next => s2Next
    row[col]?
  | .publicInput idx => publics[idx]?
  | .isFirstRow => some isFirst
  | .isLastRow => some isLast
  | .isTransition => some isTrans
  | .add a b => do let va ← vals[a]?; let vb ← vals[b]?; pure (va.add vb)
  | .sub a b => do let va ← vals[a]?; let vb ← vals[b]?; pure (va.sub vb)
  | .mul a b => do let va ← vals[a]?; let vb ← vals[b]?; pure (va.mul vb)
  | .neg a => do let va ← vals[a]?; pure va.neg

private theorem sweepGraph?_eq_foldlM_local (nodes : Array GraphNode)
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) :
    sweepGraph? nodes prepCur prepNext mainCur mainNext s2Cur s2Next publics
      isFirst isLast isTrans =
    nodes.toList.foldlM (init := Array.mkEmpty nodes.size) (fun vals node => do
      let v ← evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans vals node
      pure (vals.push v)) := by
  have hgen : ∀ (l : List GraphNode) (init : Array EF),
      forIn l init (fun node vals => do
        let v ← evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
          isFirst isLast isTrans vals node
        pure (ForInStep.yield (vals.push v))) =
      l.foldlM (init := init) (fun vals node => do
        let v ← evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
          isFirst isLast isTrans vals node
        pure (vals.push v)) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons hd tl ih =>
      intro init
      simp only [List.forIn_cons, List.foldlM_cons, bind, Option.bind]
      cases evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans init hd with
      | none => rfl
      | some v => exact ih (init.push v)
  unfold sweepGraph?
  change (forIn nodes (Array.mkEmpty nodes.size) _ >>= pure) = _
  rw [bind_pure, ← Array.forIn_toList]
  refine Eq.trans ?_ (hgen nodes.toList (Array.mkEmpty nodes.size))
  congr 1
  funext node vals
  cases node with
  | const _ | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition => rfl
  | add a b =>
    simp only [evalGraphStep?, bind, Option.bind]
    cases vals[a]? <;> simp
    cases vals[b]? <;> rfl
  | sub a b =>
    simp only [evalGraphStep?, bind, Option.bind]
    cases vals[a]? <;> simp
    cases vals[b]? <;> rfl
  | mul a b =>
    simp only [evalGraphStep?, bind, Option.bind]
    cases vals[a]? <;> simp
    cases vals[b]? <;> rfl
  | neg a =>
    simp only [evalGraphStep?, bind, Option.bind]
    cases vals[a]? <;> rfl

private theorem foldlM_sweep_prefix_and_elem
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) :
    ∀ (l : List GraphNode) (init vals : Array EF),
      l.foldlM (init := init) (fun acc node => do
        let v ← evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
          isFirst isLast isTrans acc node
        pure (acc.push v)) = some vals →
      vals.size = init.size + l.length ∧
      (∀ j < init.size, vals[j]? = init[j]?) ∧
      (∀ (k : Nat) (hk : k < l.length),
        l[k].ChildrenBefore (init.size + k) →
        vals[init.size + k]? =
          evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
            isFirst isLast isTrans vals l[k]) := by
  intro l
  induction l with
  | nil =>
    intro init vals h
    simp only [List.foldlM_nil, pure, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun _ _ => rfl, fun _ hk => by simp at hk⟩
  | cons hd tl ih =>
    intro init vals h
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hv : evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans init hd with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, pure, Option.pure_def] at h
      have hih := ih (init.push v) vals h
      have hsize : (init.push v).size = init.size + 1 := Array.size_push ..
      have hpref : ∀ j < init.size, vals[j]? = init[j]? := by
        intro j hj
        rw [hih.2.1 j (by rw [hsize]; omega)]
        exact array_getElem?_push_lt init v hj
      refine ⟨by rw [List.length_cons, hih.1, hsize]; omega, hpref, ?_⟩
      intro k hk htopo
      cases k with
      | zero =>
        rw [Nat.add_zero]
        have hval0 : vals[init.size]? = some v := by
          rw [hih.2.1 init.size (by rw [hsize]; omega)]
          simp
        rw [hval0, ← hv]
        dsimp only [List.getElem_cons_zero] at htopo ⊢
        cases hd with
        | const _ | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition => rfl
        | add a b =>
          simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange, Bool.and_eq_true,
            decide_eq_true_eq] at htopo
          simp only [evalGraphStep?, hpref a (by omega), hpref b (by omega)]
        | sub a b =>
          simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange, Bool.and_eq_true,
            decide_eq_true_eq] at htopo
          simp only [evalGraphStep?, hpref a (by omega), hpref b (by omega)]
        | mul a b =>
          simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange, Bool.and_eq_true,
            decide_eq_true_eq] at htopo
          simp only [evalGraphStep?, hpref a (by omega), hpref b (by omega)]
        | neg a =>
          simp only [GraphNode.ChildrenBefore, GraphNode.childrenInRange,
            decide_eq_true_eq] at htopo
          simp only [evalGraphStep?, hpref a (by omega)]
      | succ k' =>
        have hk' : k' < tl.length := by simpa using hk
        have hidx : init.size + (k' + 1) = (init.push v).size + k' := by rw [hsize]; omega
        rw [hidx]
        exact hih.2.2 k' hk' (by simpa [hidx] using htopo)

/-- **Core OOD Graph Evaluator Equivalence (`evalAtFixedModel_eq_sweepGraph`):**
For any well-formed circuit `c` whose nodes sit at `tbl.nodes[nodeBase + i]` and whose
out-of-circuit `sweepGraph?` evaluates to `some vals`, `evalAtFixedModel` (modeling
`FixedIxvmKey::eval_at_fixed` with `O(1)` table lookups) equals `vals[i]?` for EVERY
node `i < c.nodes.size` and every `fuel > i`! -/
theorem evalAtFixedModel_eq_sweepGraph
    {nodes : Array SysNodeData} {nodeBase : Nat} {c : SysCircuitData}
    (hcWf : c.WellFormed)
    (hnodes : ∀ i (hi : i < c.nodes.size), nodes[nodeBase + i]? = some c.nodes[i])
    {prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF}
    {isFirst isLast isTrans : EF} {vals : Array EF}
    (hsweep : sweepGraph? (sysCircuitDataToSysCircuit c).nodes
      prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans = some vals) :
    ∀ (i : Nat), i < c.nodes.size → ∀ (fuel : Nat), i < fuel →
      evalAtFixedModel nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans fuel i = vals[i]? := by
  have hfold := sweepGraph?_eq_foldlM_local (sysCircuitDataToSysCircuit c).nodes
    prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans
  rw [hfold] at hsweep
  have hspec := foldlM_sweep_prefix_and_elem prepCur prepNext mainCur mainNext s2Cur s2Next
    publics isFirst isLast isTrans (sysCircuitDataToSysCircuit c).nodes.toList
    (Array.mkEmpty (sysCircuitDataToSysCircuit c).nodes.size) vals hsweep
  have hstepAt : ∀ (i : Nat) (hi : i < c.nodes.size),
      vals[i]? = evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans vals (sysNodeDataToGraphNode c.nodes[i]) := by
    intro i hi
    have hiL : i < (sysCircuitDataToSysCircuit c).nodes.toList.length := by
      simp [sysCircuitDataToSysCircuit, hi]
    have htopo : (sysCircuitDataToSysCircuit c).nodes.toList[i].ChildrenBefore
        ((Array.mkEmpty (sysCircuitDataToSysCircuit c).nodes.size).size + i) := by
      have hndEq : (sysCircuitDataToSysCircuit c).nodes.toList[i] =
          sysNodeDataToGraphNode c.nodes[i] := by
        simp [sysCircuitDataToSysCircuit]
      rw [hndEq, Array.size_mkEmpty, Nat.zero_add]
      exact SysNodeData.wellFormedAt_implies_childrenBefore (hcWf.2.2.2.2 i hi)
    have h := hspec.2.2 i hiL htopo
    simpa [sysCircuitDataToSysCircuit] using h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [hstepAt i hi]
      unfold evalAtFixedModel
      rw [hnodes i hi]
      have hwfI := hcWf.2.2.2.2 i hi
      cases hnd : c.nodes[i] with
      | const _ => rfl
      | var src off _ =>
        rw [hnd] at hwfI
        rcases hwfI with ⟨hsrc, hoff⟩
        have hsrcCases : src = 0 ∨ src = 1 ∨ src = 2 := by omega
        have hoffCases : off = 0 ∨ off = 1 := by omega
        rcases hsrcCases with rfl | rfl | rfl <;> rcases hoffCases with rfl | rfl <;> rfl
      | publicInput _ => rfl
      | isFirstRow => rfl
      | isLastRow => rfl
      | isTransition => rfl
      | add a b =>
        rw [hnd] at hwfI
        have ha := ih a hwfI.1 (Nat.lt_trans hwfI.1 hi) fuel' (by omega)
        have hb := ih b hwfI.2 (Nat.lt_trans hwfI.2 hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha, hb]
      | sub a b =>
        rw [hnd] at hwfI
        have ha := ih a hwfI.1 (Nat.lt_trans hwfI.1 hi) fuel' (by omega)
        have hb := ih b hwfI.2 (Nat.lt_trans hwfI.2 hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha, hb]
      | mul a b =>
        rw [hnd] at hwfI
        have ha := ih a hwfI.1 (Nat.lt_trans hwfI.1 hi) fuel' (by omega)
        have hb := ih b hwfI.2 (Nat.lt_trans hwfI.2 hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha, hb]
      | neg a =>
        rw [hnd] at hwfI
        have ha := ih a hwfI (Nat.lt_trans hwfI hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha]

/-- Exact model of `FixedIxvmKey::fold_roots_fixed` over flattened `ids` and `nodes`. -/
def foldRootsFixedModel (tbl : FlatIxvmTables) (nodeBase : Nat)
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans alpha : EF) (fuel : Nat) :
    EF → Nat → Nat → Option EF
  | acc, _, 0 => some acc
  | acc, zeroIdx, rem + 1 => do
    let z ← tbl.ids[zeroIdx]?
    let v ← evalAtFixedModel tbl.nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
      publics isFirst isLast isTrans fuel z
    foldRootsFixedModel tbl nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
      publics isFirst isLast isTrans alpha fuel (oodFold acc alpha v) (zeroIdx + 1) rem

/-- `foldRootsFixedModel` matches folding `c.zeros` against swept `vals` identically. -/
theorem foldRootsFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : pk.circuits[ci].WellFormed)
    {prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF}
    {isFirst isLast isTrans alpha : EF} {vals : Array EF}
    (hsweep : sweepGraph? (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes
      prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans = some vals)
    (hzerosIn : ∀ z ∈ pk.circuits[ci].zeros, z < pk.circuits[ci].nodes.size)
    {sp : CircuitSpan} (hsp : (FlatIxvmTables.ofParsed pk digestBytes).circuitSpans[ci]? = some sp) :
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    let c := pk.circuits[ci]
    foldRootsFixedModel tbl sp.nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
      publics isFirst isLast isTrans alpha c.nodes.size GoldilocksExt3.zero sp.zeroBase c.zeros.size =
    c.zeros.toList.foldlM (init := GoldilocksExt3.zero) (fun acc z => do
      let v ← vals[z]?
      pure (oodFold acc alpha v)) := by
  dsimp only
  obtain ⟨sp', hsp', _, hnodes, hzeros, _⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  rw [hsp] at hsp'; cases hsp'
  have heval := evalAtFixedModel_eq_sweepGraph hcWf hnodes hsweep
  have hgo : ∀ (off : Nat) (hoff : off ≤ pk.circuits[ci].zeros.size) (acc : EF),
      foldRootsFixedModel (FlatIxvmTables.ofParsed pk digestBytes) sp.nodeBase
        prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans alpha
        pk.circuits[ci].nodes.size acc (sp.zeroBase + off) (pk.circuits[ci].zeros.size - off) =
      (pk.circuits[ci].zeros.toList.drop off).foldlM (init := acc) (fun a z => do
        let v ← vals[z]?
        pure (oodFold a alpha v)) := by
    intro off
    have hrem : ∀ (rem off : Nat), off + rem = pk.circuits[ci].zeros.size → ∀ acc : EF,
        foldRootsFixedModel (FlatIxvmTables.ofParsed pk digestBytes) sp.nodeBase
          prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans alpha
          pk.circuits[ci].nodes.size acc (sp.zeroBase + off) rem =
        (pk.circuits[ci].zeros.toList.drop off).foldlM (init := acc) (fun a z => do
          let v ← vals[z]?
          pure (oodFold a alpha v)) := by
      intro rem
      induction rem with
      | zero =>
        intro off hsum acc
        have hdrop : pk.circuits[ci].zeros.toList.drop off = [] := by
          rw [List.drop_eq_nil_iff, Array.length_toList]; omega
        simp [foldRootsFixedModel, hdrop]
      | succ rem ih =>
        intro off hsum acc
        have hoffLt : off < pk.circuits[ci].zeros.size := by omega
        have hdrop : pk.circuits[ci].zeros.toList.drop off =
            pk.circuits[ci].zeros[off] :: pk.circuits[ci].zeros.toList.drop (off + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hoffLt)]
          rfl
        rw [hdrop, List.foldlM_cons]
        unfold foldRootsFixedModel
        rw [hzeros off hoffLt]
        have hzLt : pk.circuits[ci].zeros[off] < pk.circuits[ci].nodes.size :=
          hzerosIn _ (Array.getElem_mem hoffLt)
        simp only [bind, Option.bind, heval _ hzLt _ hzLt]
        cases vals[pk.circuits[ci].zeros[off]]? with
        | none => rfl
        | some v =>
          have hidx : sp.zeroBase + off + 1 = sp.zeroBase + (off + 1) := by omega
          rw [hidx]
          exact ih (off + 1) (by omega) (oodFold acc alpha v)
    intro hoff acc
    exact hrem (pk.circuits[ci].zeros.size - off) off (by omega) acc
  simpa using hgo 0 (Nat.zero_le _) GoldilocksExt3.zero

/-- Exact model of `FixedIxvmKey::logup_fingerprint_fixed` over flattened `ids` and `nodes`. -/
def logupFingerprintFixedModel (tbl : FlatIxvmTables) (nodeBase : Nat) (g0 g1 g2 : EF)
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) (fuel : Nat) :
    Nat → Nat → Option (EF × EF × EF)
  | _, 0 => some (GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero)
  | argIdx, rem + 1 => do
    let (f0, f1, f2) ← logupFingerprintFixedModel tbl nodeBase g0 g1 g2
      prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans fuel
      (argIdx + 1) rem
    let (m0, m1, m2) := tripleMul f0 f1 f2 g0 g1 g2
    let a ← tbl.ids[argIdx]?
    let av ← evalAtFixedModel tbl.nodes nodeBase prepCur prepNext mainCur mainNext s2Cur s2Next
      publics isFirst isLast isTrans fuel a
    pure (m0.add av, m1, m2)

/-- `logupFingerprintFixedModel` matches `Ix.Cert.MultiStark.logupFingerprint?` identically
on every lookup of every circuit. -/
theorem logupFingerprintFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : pk.circuits[ci].WellFormed)
    {prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF}
    {isFirst isLast isTrans g0 g1 g2 : EF} {vals : Array EF}
    (hsweep : sweepGraph? (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes
      prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans = some vals)
    {l : Nat} (hl : l < pk.circuits[ci].lookups.size)
    (hargsIn : ∀ a ∈ pk.circuits[ci].lookups[l].args, a < pk.circuits[ci].nodes.size)
    {sp : CircuitSpan} (hsp : (FlatIxvmTables.ofParsed pk digestBytes).circuitSpans[ci]? = some sp)
    {lkSp : LookupSpan}
    (hlkSp : (FlatIxvmTables.ofParsed pk digestBytes).lookups[sp.lookupBase + l]? = some lkSp) :
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    let c := pk.circuits[ci]
    logupFingerprintFixedModel tbl sp.nodeBase g0 g1 g2
      prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans
      c.nodes.size lkSp.argBase lkSp.argCount =
    logupFingerprint? vals g0 g1 g2 c.lookups[l].args := by
  dsimp only
  obtain ⟨sp', hsp', _, hnodes, _, hlks⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  rw [hsp] at hsp'; cases hsp'
  obtain ⟨lkSp', hlkSp', _, hac, harg⟩ := hlks l hl
  rw [hlkSp] at hlkSp'; cases hlkSp'
  have heval := evalAtFixedModel_eq_sweepGraph hcWf hnodes hsweep
  have hrem : ∀ (rem off : Nat), off + rem = pk.circuits[ci].lookups[l].args.size →
      logupFingerprintFixedModel (FlatIxvmTables.ofParsed pk digestBytes) sp.nodeBase g0 g1 g2
        prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans
        pk.circuits[ci].nodes.size (lkSp.argBase + off) rem =
      (pk.circuits[ci].lookups[l].args.toList.drop off).foldrM
        (init := (GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero))
        (fun nodeId (f0, f1, f2) => do
          let av ← vals[nodeId]?
          let (m0, m1, m2) := tripleMul f0 f1 f2 g0 g1 g2
          pure (m0.add av, m1, m2)) := by
    intro rem
    induction rem with
    | zero =>
      intro off hsum
      have hdrop : pk.circuits[ci].lookups[l].args.toList.drop off = [] := by
        rw [List.drop_eq_nil_iff, Array.length_toList]; omega
      simp [logupFingerprintFixedModel, hdrop]
    | succ rem ih =>
      intro off hsum
      have hoffLt : off < pk.circuits[ci].lookups[l].args.size := by omega
      have hdrop : pk.circuits[ci].lookups[l].args.toList.drop off =
          pk.circuits[ci].lookups[l].args[off] ::
            pk.circuits[ci].lookups[l].args.toList.drop (off + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hoffLt)]
        rfl
      rw [hdrop, List.foldrM_cons]
      unfold logupFingerprintFixedModel
      have hidx : lkSp.argBase + off + 1 = lkSp.argBase + (off + 1) := by omega
      rw [hidx, ih (off + 1) (by omega)]
      simp only [bind, Option.bind]
      cases (pk.circuits[ci].lookups[l].args.toList.drop (off + 1)).foldrM _ _ with
      | none => rfl
      | some f =>
        rcases f with ⟨f0, f1, f2⟩
        rw [harg off hoffLt]
        have haLt : pk.circuits[ci].lookups[l].args[off] < pk.circuits[ci].nodes.size :=
          hargsIn _ (Array.getElem_mem hoffLt)
        simp only [heval _ haLt _ haLt]
        cases vals[pk.circuits[ci].lookups[l].args[off]]? with
        | none => rfl
        | some _ => rfl
  unfold logupFingerprint?
  rw [← Array.foldrM_toList, hac]
  simpa using hrem pk.circuits[ci].lookups[l].args.size 0 (by omega)

/-! ### `MEMSEG = 16` ROM Width & Row-Weight Equivalence (`circuit_memseg_width_fixed`) -/

private theorem goldilocks_ofNat_toNat (n : Nat) (hlt : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat = n := by
  unfold Goldilocks.ofNat
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  have hP : (0xFFFFFFFF00000001 : UInt64).toNat = 0xFFFFFFFF00000001 := rfl
  have hmod : n % Goldilocks.order = n := Nat.mod_eq_of_lt hlt
  have hmodU : n % Goldilocks.order < UInt64.size := by omega
  have htoNat : (n % Goldilocks.order).toUInt64.toNat = n % Goldilocks.order :=
    UInt64.toNat_ofNat_of_lt hmodU
  have hlt64 : (n % Goldilocks.order).toUInt64 < (0xFFFFFFFF00000001 : UInt64) := by
    rw [UInt64.lt_iff_toNat_lt, htoNat, hP]
    omega
  unfold Goldilocks.ofUInt64
  simp only [hlt64, ↓reduceDIte, Goldilocks.toNat, htoNat, hmod]

/-- Exact model of `FixedIxvmKey::lookup_memseg_width_fixed`. -/
def lookupMemsegWidthFixedModel (tbl : FlatIxvmTables) (nodeBase lkIdx : Nat) : Option Nat :=
  match tbl.lookups[lkIdx]? with
  | some lk =>
    if lk.argCount == 3 then
      match tbl.ids[lk.argBase]?, tbl.ids[lk.argBase + 1]? with
      | some a0, some a1 =>
        match tbl.nodes[nodeBase + a0]?, tbl.nodes[nodeBase + a1]? with
        | some (.const c0), some (.const w) =>
          if c0 == MEMSEG_CHANNEL then some w else none
        | _, _ => none
      | _, _ => none
    else none
  | none => none

/-- Exact model of `FixedIxvmKey::circuit_memseg_width_fixed`. -/
def circuitMemsegWidthFixedModel (tbl : FlatIxvmTables) (nodeBase : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | lkIdx, rem + 1 =>
    match lookupMemsegWidthFixedModel tbl nodeBase lkIdx with
    | some w => some w
    | none => circuitMemsegWidthFixedModel tbl nodeBase (lkIdx + 1) rem

/-- Exact model of one circuit's weight in `FixedIxvmKey::circuit_row_weights_fixed`. -/
def circuitRowWeightFixedModel (tbl : FlatIxvmTables) (ci : Nat) : Option Nat :=
  match tbl.circuits[ci]? with
  | some row =>
    let nodeBase := row.getD 0 0
    let lkBase := row.getD 5 0
    let lcount := row.getD 6 0
    let mw := row.getD 8 0
    match circuitMemsegWidthFixedModel tbl nodeBase lkBase lcount with
    | some w =>
      let k := romLanes w
      some (if k > 1 && mw == 1 + k * (w + 2) then k else 1)
    | none => some 1
  | none => none

private def lookupMemsegWidthOf (nodes : Array GraphNode) (lk : CompiledLookup) : Option Nat :=
  if lk.args.size == 3 then
    match lk.args[0]?, lk.args[1]? with
    | some tagId, some wId =>
      match nodes[tagId]?, nodes[wId]? with
      | some (.const tagVal), some (.const wVal) =>
        if tagVal.toNat == MEMSEG_CHANNEL then some wVal.toNat else none
      | _, _ => none
    | _, _ => none
  else none

private theorem circuitMemsegWidth?_eq_findSome? (c : SysCircuit) :
    circuitMemsegWidth? c = c.lookups.toList.findSome? (lookupMemsegWidthOf c.nodes) := by
  have hgen : ∀ (l : List CompiledLookup),
      (Id.run (do
        for lk in l do
          if lk.args.size == 3 then
            match lk.args[0]?, lk.args[1]? with
            | some tagId, some wId =>
              match c.nodes[tagId]?, c.nodes[wId]? with
              | some (GraphNode.const tagVal), some (GraphNode.const wVal) =>
                if tagVal.toNat == MEMSEG_CHANNEL then
                  return some wVal.toNat
              | _, _ => pure ()
            | _, _ => pure ()
        return none) : Option Nat) =
      l.findSome? (lookupMemsegWidthOf c.nodes) := by
    intro l
    induction l with
    | nil => rfl
    | cons lk rest ih =>
      unfold lookupMemsegWidthOf
      simp only [List.findSome?_cons, Id.run, bind_pure, pure_bind, List.forIn_cons]
      by_cases h3 : lk.args.size == 3
      · simp only [h3, ↓reduceIte, bind_pure, pure_bind]
        cases h0 : lk.args[0]? with
        | none => simpa [h0, Id.run] using ih
        | some tagId =>
          cases h1 : lk.args[1]? with
          | none => simpa [h0, h1, Id.run] using ih
          | some wId =>
            cases hn0 : c.nodes[tagId]? with
            | none => simpa [h0, h1, hn0, Id.run] using ih
            | some n0 =>
              cases n0 with
              | const tagVal =>
                cases hn1 : c.nodes[wId]? with
                | none => simpa [h0, h1, hn0, hn1, Id.run] using ih
                | some n1 =>
                  cases n1 with
                  | const wVal =>
                    by_cases hch : tagVal.toNat == MEMSEG_CHANNEL
                    · simp [h0, h1, hn0, hn1, hch, Id.run]
                    · simpa [h0, h1, hn0, hn1, hch, Id.run] using ih
                  | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition
                  | add _ _ | sub _ _ | mul _ _ | neg _ =>
                    simpa [h0, h1, hn0, hn1, Id.run] using ih
              | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition
              | add _ _ | sub _ _ | mul _ _ | neg _ =>
                simpa [h0, h1, hn0, Id.run] using ih
      · simpa [h3, Id.run] using ih
  unfold circuitMemsegWidth?
  have hconv :
      (Id.run (do
        for lk in c.lookups do
          if lk.args.size == 3 then
            match lk.args[0]?, lk.args[1]? with
            | some tagId, some wId =>
              match c.nodes[tagId]?, c.nodes[wId]? with
              | some (GraphNode.const tagVal), some (GraphNode.const wVal) =>
                if tagVal.toNat == MEMSEG_CHANNEL then
                  return some wVal.toNat
              | _, _ => pure ()
            | _, _ => pure ()
        return none) : Option Nat) =
      (Id.run (do
        for lk in c.lookups.toList do
          if lk.args.size == 3 then
            match lk.args[0]?, lk.args[1]? with
            | some tagId, some wId =>
              match c.nodes[tagId]?, c.nodes[wId]? with
              | some (GraphNode.const tagVal), some (GraphNode.const wVal) =>
                if tagVal.toNat == MEMSEG_CHANNEL then
                  return some wVal.toNat
              | _, _ => pure ()
            | _, _ => pure ()
        return none) : Option Nat) := by
    simp only [← Array.forIn_toList]
  exact hconv.trans (hgen c.lookups.toList)

/-- `circuitMemsegWidthFixedModel` matches `Ix.Cert.MultiStark.circuitMemsegWidth?` identically
whenever lookup args are in bounds (`< c.nodes.size`) and `c.WellFormed`. -/
theorem circuitMemsegWidthFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : pk.circuits[ci].WellFormed)
    (hargsIn : ∀ lk ∈ pk.circuits[ci].lookups, ∀ a ∈ lk.args, a < pk.circuits[ci].nodes.size)
    {sp : CircuitSpan} (hsp : (FlatIxvmTables.ofParsed pk digestBytes).circuitSpans[ci]? = some sp) :
    circuitMemsegWidthFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
      sp.nodeBase sp.lookupBase pk.circuits[ci].lookups.size =
    circuitMemsegWidth? (sysCircuitDataToSysCircuit pk.circuits[ci]) := by
  obtain ⟨sp', hsp', _, hnodes, _, hlks⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  rw [hsp] at hsp'; cases hsp'
  rw [circuitMemsegWidth?_eq_findSome?]
  have hrem : ∀ (rem off : Nat), off + rem = pk.circuits[ci].lookups.size →
      circuitMemsegWidthFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
        sp.nodeBase (sp.lookupBase + off) rem =
      ((sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.drop off).findSome?
        (lookupMemsegWidthOf (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes) := by
    intro rem
    induction rem with
    | zero =>
      intro off hsum
      have hdrop : (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.drop off = [] := by
        rw [List.drop_eq_nil_iff, Array.length_toList]
        simp [sysCircuitDataToSysCircuit]; omega
      simp [circuitMemsegWidthFixedModel, hdrop]
    | succ rem ih =>
      intro off hsum
      have hoffLt : off < pk.circuits[ci].lookups.size := by omega
      have hdrop : (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.drop off =
          sysLookupDataToCompiled pk.circuits[ci].lookups[off] ::
            (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.drop (off + 1) := by
        have hlen : off < (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.length := by
          simp [sysCircuitDataToSysCircuit, hoffLt]
        rw [List.drop_eq_getElem_cons hlen]
        simp [sysCircuitDataToSysCircuit]
      rw [hdrop, List.findSome?_cons]
      unfold circuitMemsegWidthFixedModel
      have hlkEq : lookupMemsegWidthFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
            sp.nodeBase (sp.lookupBase + off) =
          lookupMemsegWidthOf (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes
            (sysLookupDataToCompiled pk.circuits[ci].lookups[off]) := by
        obtain ⟨lkSp, hlkSp, _, hac, harg⟩ := hlks off hoffLt
        unfold lookupMemsegWidthFixedModel lookupMemsegWidthOf sysLookupDataToCompiled
        rw [hlkSp, hac]
        by_cases h3 : pk.circuits[ci].lookups[off].args.size == 3
        · simp only [h3, ↓reduceIte]
          have h3Eq : pk.circuits[ci].lookups[off].args.size = 3 := beq_iff_eq.mp h3
          have h0lt : 0 < pk.circuits[ci].lookups[off].args.size := by omega
          have h1lt : 1 < pk.circuits[ci].lookups[off].args.size := by omega
          rw [harg 0 h0lt, harg 1 h1lt,
            Array.getElem?_eq_getElem h0lt, Array.getElem?_eq_getElem h1lt]
          have ha0In : pk.circuits[ci].lookups[off].args[0] < pk.circuits[ci].nodes.size :=
            hargsIn _ (Array.getElem_mem hoffLt) _ (Array.getElem_mem h0lt)
          have ha1In : pk.circuits[ci].lookups[off].args[1] < pk.circuits[ci].nodes.size :=
            hargsIn _ (Array.getElem_mem hoffLt) _ (Array.getElem_mem h1lt)
          rw [hnodes _ ha0In, hnodes _ ha1In]
          have hgn0 : (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes[pk.circuits[ci].lookups[off].args[0]]? =
              some (sysNodeDataToGraphNode pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].args[0]]) := by
            simp [sysCircuitDataToSysCircuit, Array.getElem?_eq_getElem ha0In]
          have hgn1 : (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes[pk.circuits[ci].lookups[off].args[1]]? =
              some (sysNodeDataToGraphNode pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].args[1]]) := by
            simp [sysCircuitDataToSysCircuit, Array.getElem?_eq_getElem ha1In]
          rw [hgn0, hgn1]
          have hwf0 := hcWf.2.2.2.2 _ ha0In
          have hwf1 := hcWf.2.2.2.2 _ ha1In
          cases hnd0 : pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].args[0]] with
          | const c0 =>
            cases hnd1 : pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].args[1]] with
            | const w =>
              rw [hnd0] at hwf0; rw [hnd1] at hwf1
              simp only [sysNodeDataToGraphNode, goldilocks_ofNat_toNat c0 hwf0,
                goldilocks_ofNat_toNat w hwf1]
            | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition
            | add _ _ | sub _ _ | mul _ _ | neg _ => simp [sysNodeDataToGraphNode]
          | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition
          | add _ _ | sub _ _ | mul _ _ | neg _ => simp [sysNodeDataToGraphNode]
        · simp [h3]
      rw [hlkEq]
      cases lookupMemsegWidthOf (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes
          (sysLookupDataToCompiled pk.circuits[ci].lookups[off]) with
      | some _ => rfl
      | none =>
        have hidx : sp.lookupBase + off + 1 = sp.lookupBase + (off + 1) := by omega
        rw [hidx]
        exact ih (off + 1) (by omega)
  simpa using hrem pk.circuits[ci].lookups.size 0 (by omega)

/-- `circuitRowWeightFixedModel` matches `Ix.Cert.MultiStark.circuitRowWeight` identically. -/
theorem circuitRowWeightFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : pk.circuits[ci].WellFormed)
    (hargsIn : ∀ lk ∈ pk.circuits[ci].lookups, ∀ a ∈ lk.args, a < pk.circuits[ci].nodes.size) :
    circuitRowWeightFixedModel (FlatIxvmTables.ofParsed pk digestBytes) ci =
      some (circuitRowWeight (sysCircuitDataToSysCircuit pk.circuits[ci])) := by
  obtain ⟨sp, hsp, hrow, _, _, _⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  unfold circuitRowWeightFixedModel circuitRowWeight
  rw [hrow]
  have hget :
      (match circuitMemsegWidthFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
          sp.nodeBase sp.lookupBase pk.circuits[ci].lookups.size with
       | some w =>
         let k := romLanes w
         some (if k > 1 && pk.circuits[ci].mainWidth == 1 + k * (w + 2) then k else 1)
       | none => some 1) =
      some (match circuitMemsegWidth? (sysCircuitDataToSysCircuit pk.circuits[ci]) with
       | some w =>
         let k := romLanes w
         if k > 1 && (sysCircuitDataToSysCircuit pk.circuits[ci]).mainWidth == 1 + k * (w + 2)
         then k else 1
       | none => 1) := by
    rw [circuitMemsegWidthFixedModel_eq hci hcWf hargsIn hsp]
    cases circuitMemsegWidth? (sysCircuitDataToSysCircuit pk.circuits[ci]) with
    | none => rfl
    | some _ => rfl
  exact hget

/-- **Headline Equivalence Theorem (`tabledSys_eq_readSystem`):**
For every Protocol `v6` `IxVM` verifying key `vkBytes` accepted by `parseIxvmKey`:
1. The baked-in digest words `DIGEST_0..7` in `FlatIxvmTables.ofParsed pk (Address.blake3Pure vkBytes).hash`
   equal `packDigest8 (Address.blake3Pure vkBytes)` identically (preserving the `allowed_digest` ABI);
2. The flat tables have exact sizes (`circuits.size = pk.circuits.size`, `tlimbs.size = 18 + 7 * N`,
   `prepCap` matching `pk.preprocessedCommit`);
3. For every circuit `ci < pk.circuits.size`, the flat `nodes`, `ids`, `lookups`, and 13-field
   `circuits` rows reproduce `pk.circuits[ci]` with exact `stage2Width` and `constraintCount`;
4. `evalAtFixedModel` (`FixedIxvmKey::eval_at_fixed`) agrees identically with `sweepGraph?` at
   every node of every circuit; and
5. `circuitRowWeightFixedModel` (`FixedIxvmKey::circuit_row_weights_fixed`) agrees identically
   with `Ix.Cert.MultiStark.circuitRowWeight` whenever lookup arguments are in bounds! -/
theorem tabledSys_eq_readSystem {vkBytes : ByteArray} {pk : ParsedIxvmKey}
    (hparse : parseIxvmKey vkBytes = .ok pk) :
    let digestBytes := (Address.blake3Pure vkBytes).hash
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    (∀ i : Fin 8, ((tbl.digestWords.getD i.val 0 : Nat) : Fp) =
        packDigest8 (Address.blake3Pure vkBytes) i) ∧
    tbl.circuits.size = pk.circuits.size ∧
    tbl.tlimbs.size = 18 + 7 * pk.circuits.size ∧
    pk.preprocessedIndices.size = pk.circuits.size ∧
    (∀ (ci : Nat) (hci : ci < pk.circuits.size),
      let c := pk.circuits[ci]
      ∃ sp : CircuitSpan,
        tbl.circuitSpans[ci]? = some sp ∧
        (∀ i (hi : i < c.nodes.size), tbl.nodes[sp.nodeBase + i]? = some c.nodes[i]) ∧
        (∀ z (hz : z < c.zeros.size), tbl.ids[sp.zeroBase + z]? = some c.zeros[z]) ∧
        (∀ l (hl : l < c.lookups.size),
          ∃ lkSp, tbl.lookups[sp.lookupBase + l]? = some lkSp ∧
            lkSp.multiplicity = c.lookups[l].multiplicity ∧
            lkSp.argCount = c.lookups[l].args.size ∧
            ∀ a (ha : a < c.lookups[l].args.size),
              tbl.ids[lkSp.argBase + a]? = some c.lookups[l].args[a]) ∧
        (∀ prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans vals,
          sweepGraph? (sysCircuitDataToSysCircuit c).nodes
            prepCur prepNext mainCur mainNext s2Cur s2Next publics
            isFirst isLast isTrans = some vals →
          ∀ i, i < c.nodes.size → ∀ fuel, i < fuel →
            evalAtFixedModel tbl.nodes sp.nodeBase prepCur prepNext mainCur mainNext
              s2Cur s2Next publics isFirst isLast isTrans fuel i = vals[i]?) ∧
        ((∀ lk ∈ c.lookups, ∀ a ∈ lk.args, a < c.nodes.size) →
          circuitRowWeightFixedModel tbl ci =
            some (circuitRowWeight (sysCircuitDataToSysCircuit c)))) := by
  obtain ⟨_, hidxSz, _, hcAllWf⟩ := parseIxvmKey_invariants hparse
  have hsizes := flatTables_sizes pk (Address.blake3Pure vkBytes).hash
  refine ⟨fun i => digestWords_eq_packDigest8 vkBytes i, hsizes.1, hsizes.2.2.1, hidxSz, ?_⟩
  intro ci hci
  have hcWf : pk.circuits[ci].WellFormed := hcAllWf _ (Array.getElem_mem hci)
  obtain ⟨sp, hsp, _, hnodes, hzeros, hlks⟩ :=
    flatTables_circuit_lookup pk (Address.blake3Pure vkBytes).hash ci hci
  refine ⟨sp, hsp, hnodes, hzeros, hlks, ?_, ?_⟩
  · intro prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans vals hsweep
    exact evalAtFixedModel_eq_sweepGraph hcWf hnodes hsweep
  · intro hargsIn
    exact circuitRowWeightFixedModel_eq hci hcWf hargsIn

/-! ## 5. Universal Kernel-Checked AST Pins (`FixedIxvmAggregateProgramAstPinned`) -/

/-- Required calls inside `FixedIxvmKey::ood_loop_fixed`. -/
def fixedOodLoopRequiredCalls : List String :=
  ["key_circuit", "UInt8::to_field", "StarkVerifier::pow2", "StarkVerifier::trace_selectors",
   "ood_composition_fixed", "StarkVerifier::quotient_eval", "Pcs::eg3_eq", "ood_loop_fixed"]

/-- Required calls inside `FixedIxvmKey::verify_shard_fixed`. -/
def fixedVerifyShardRequiredCalls : List String :=
  ["UInt32::less_than_fields", "StarkVerifier::assert_u64s_zero", "UInt64::is_zero",
   "select_active_fixed", "Transcript::shard_fiat_shamir", "StarkVerifier::claims_acc",
   "ood_loop_fixed", "Pcs::pcs_fri_verify", "StarkVerifier::last_acc"]

/-- Required calls inside `FixedIxvmKey::verify_batch_fixed`. -/
def fixedVerifyBatchRequiredCalls : List String :=
  ["StarkVerifier::assert_shard_count_ok", "assert_batch_bounds_fixed",
   "StarkVerifier::assert_closure_pairs", "assert_closure_widths_ok_fixed",
   "batch_challenges_fixed", "StarkVerifier::messages_acc", "verify_shards_fixed",
   "StarkVerifier::ext_is_zero", "StarkVerifier::batch_claims"]

/-- `let height = StarkVerifier::pow2(l)` inside `FixedIxvmKey::ood_loop_fixed`. -/
def isFixedHeightOfLogDegree : Generic.Expr Nat → Bool
  | .letValue (.bind "height") (.call "StarkVerifier::pow2" _ [.var "l"]) _ => true
  | _ => false

/-- `FixedIxvmKey::ood_loop_fixed` binds every fixed-table circuit to its exact table height:
`assert_eq!((1 - Fields::is_zero(ph)) * (height - ph), 0)` with `height = StarkVerifier::pow2(l)`
and `l = UInt8::to_field(ld8)`. -/
def OodLoopFixedBindsFixedHeights (prog : Modules.Program Nat) : Bool :=
  match findModuleFunction? prog "FixedIxvmKey" "ood_loop_fixed" with
  | none => false
  | some f =>
    exprSomeSub isFixedHeightAssert f.body &&
    exprSomeSub isFixedHeightOfLogDegree f.body &&
    exprSomeSub isLogDegreeField f.body

/-- AST pin predicate on any fixed-`IxVM`-VK MultiStark aggregator program:
pins all 19 shapes of `MultiStark::ix_aggr`, the fixed `kind = 0` dispatch in `Aggregation`,
every `FixedIxvmKey` verifier check (digest assertion, `O(1)` `eval_at_fixed`, fixed-height
`ood_loop_fixed`, full 220/80/128 security floor + PoW canonicalization in `verify_shard_fixed`,
batch bounds and `MEMSEG` closure widths in `verify_batch_fixed`), Shape 17 & Shape 18 checks,
and generic `StarkVerifier::{verify_batch, verify_shard}` (for `kind = 1` & Shape 17). -/
def FixedIxvmAggregateProgramAstPinned {α : Type} (prog : Modules.Program α) : Bool :=
  fnHasCallsAndAsserts prog "MultiStark" "ix_aggr" ixAggrRequiredCalls 3 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_verify_child_fixed"
    ["FixedIxvmKey::assert_vk_digest", "StarkVerifier::read_claims",
     "FixedIxvmKey::verify_batch_at_fixed"] 1 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_child_check_env_digest"
    ["aggr_verify_child_fixed", "aggr_load_sys", "aggr_verify_child"] 5 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_verify_range_fixed"
    ["FixedIxvmKey::verify_shard_fixed"] 0 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_range_leaf"
    ["FixedIxvmKey::assert_vk_digest", "FixedIxvmKey::batch_challenges_fixed",
     "aggr_verify_range_fixed", "StarkVerifier::bytes8_le", "Pcs::eg3_eq"] 4 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_range_root"
    ["FixedIxvmKey::assert_vk_digest", "StarkVerifier::assert_shard_count_ok",
     "FixedIxvmKey::assert_batch_bounds_fixed", "StarkVerifier::assert_closure_pairs",
     "FixedIxvmKey::assert_closure_widths_ok_fixed", "FixedIxvmKey::batch_challenges_fixed",
     "StarkVerifier::ext_is_zero"] 10 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_parse_range"
    ["Goldilocks::gl_lt_p"] 6 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_assert_security_envelope"
    ["UInt32::less_than_fields"] 11 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_assert_codec_arity"
    ["UInt64::eq", "Lists::length"] 4 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_verify_bridge_cert"
    ["aggr_parse_check", "aggr_parse_check_env", "Bytes::address_eq", "aggr_opt_address_eq"] 14 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_dynamic_link"
    ["aggr_assert_security_envelope", "aggr_verify_child", "aggr_parse_dynamic_link",
     "aggr_assert_codec_arity", "aggr_verify_bridge_cert"] 3 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_parse_eval_discharge_out"
    ["Fields::is_zero"] 4 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_discharge_eval"
    ["aggr_parse_eval_assumed", "aggr_parse_eval_discharge_out", "aggr_extract_removed_leaf",
     "aggr_parse_eval_assumption", "aggr_assert_axioms_merge", "aggr_verify_eq_check_record",
     "aggr_assert_packed_addr_u64s", "aggr_linked_entry_addr", "aggr_assert_linked_merge"] 18 &&
  !hasModuleFunction prog "Aggregation" "aggr_parse_eval" &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_vk_digest" [] 8 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "eval_at_fixed" ["key_node"] 0 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "ood_loop_fixed" fixedOodLoopRequiredCalls 10 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "verify_shard_fixed" fixedVerifyShardRequiredCalls 27 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "verify_batch_fixed" fixedVerifyBatchRequiredCalls 6 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_batch_bounds_fixed"
    ["lookups_ok_fixed", "circuit_row_weights_fixed", "StarkVerifier::batch_rows"] 1 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_closure_widths_ok_fixed"
    ["system_rom_widths_fixed", "StarkVerifier::assert_closure_widths_loop",
     "UInt32::less_than_fields"] 1 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "verify_batch" verifyBatchRequiredCalls 6 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "verify_shard" verifyShardRequiredCalls 27

/-- Kernel-checked AST pin of `MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate`. -/
theorem aggregateSourceFixedTemplate_ast_pinned :
    FixedIxvmAggregateProgramAstPinned aggregateSourceFixedTemplate = true := by
  decide

/-- Kernel-checked fixed-table height binding pin of `FixedIxvmKey::ood_loop_fixed`. -/
theorem aggregateSourceFixedTemplate_ood_loop_fixed_binds_fixed_heights :
    OodLoopFixedBindsFixedHeights aggregateSourceFixedTemplate = true := by
  decide

/-- Kernel-checked pin: `MultiStark::ix_aggr` in `aggregateSourceFixedTemplate` retains all 19
shape arms `[0..18]`. -/
theorem aggregateSourceFixedTemplate_exact_19_shape_arms :
    (match findModuleFunction? aggregateSourceFixedTemplate "MultiStark" "ix_aggr" with
     | some fdecl => exprMatchLitArms fdecl.body
     | none => []) = List.range 19 := by
  decide

/-- Kernel-checked pin: `Aggregation::aggr_discharge_eval` in `aggregateSourceFixedTemplate`
retains exact arms `[228, 232]`. -/
theorem aggregateSourceFixedTemplate_discharge_eval_exact_arms :
    (match findModuleFunction? aggregateSourceFixedTemplate "Aggregation" "aggr_discharge_eval" with
     | some fdecl => exprMatchLitArms fdecl.body
     | none => []) = [228, 232] := by
  decide

private theorem findModuleFunction?_patchFixedIxvmModule
    (tables : List (Generic.Table Nat)) (consts : List (String × Nat))
    (prog : Modules.Program Nat) (modName fnName : String) :
    findModuleFunction? (patchFixedIxvmModule tables consts prog) modName fnName =
      findModuleFunction? prog modName fnName := by
  unfold findModuleFunction? Modules.Program.findModule? patchFixedIxvmModule
  have hfind : ∀ (ms : List (Modules.Module Nat)),
      (ms.map fun m =>
        if m.name == "FixedIxvmKey" then
          { m with body := match m.body with
            | .definitions d => .definitions { d with program := { d.program with
                tables := d.program.tables.map fun t =>
                  match tables.find? (·.name == t.name) with
                  | some t' => { t with rows := t'.rows }
                  | none => t
                consts := d.program.consts.map fun c =>
                  match consts.find? (·.1 == c.name) with
                  | some (_, v) => ⟨c.name, .literal v⟩
                  | none => c } }
            | body => body }
        else m).find? (fun m => m.name == modName) =
      (ms.find? (fun m => m.name == modName)).map fun m =>
        if m.name == "FixedIxvmKey" then
          { m with body := match m.body with
            | .definitions d => .definitions { d with program := { d.program with
                tables := d.program.tables.map fun t =>
                  match tables.find? (·.name == t.name) with
                  | some t' => { t with rows := t'.rows }
                  | none => t
                consts := d.program.consts.map fun c =>
                  match consts.find? (·.1 == c.name) with
                  | some (_, v) => ⟨c.name, .literal v⟩
                  | none => c } }
            | body => body }
        else m := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m rest ih =>
      simp only [List.map_cons, List.find?_cons]
      have hname : (if m.name == "FixedIxvmKey" then
          { m with body := match m.body with
            | .definitions d => .definitions { d with program := { d.program with
                tables := d.program.tables.map fun t =>
                  match tables.find? (·.name == t.name) with
                  | some t' => { t with rows := t'.rows }
                  | none => t
                consts := d.program.consts.map fun c =>
                  match consts.find? (·.1 == c.name) with
                  | some (_, v) => ⟨c.name, .literal v⟩
                  | none => c } }
            | body => body }
        else m).name = m.name := by split <;> rfl
      rw [hname]
      cases m.name == modName <;> simp [ih]
  rw [hfind]
  cases prog.modules.find? (fun m => m.name == modName) with
  | none => rfl
  | some m =>
    simp only [Option.map_some, bind, Option.bind]
    split
    · cases m.body <;> rfl
    · rfl

private theorem aggregateSourceWithIxvmKeyFromDigest_eq_patch
    {vkBytes digestBytes : ByteArray} {src : Modules.Program Nat}
    (h : aggregateSourceWithIxvmKeyFromDigest vkBytes digestBytes = .ok src) :
    ∃ tables consts, src = patchFixedIxvmModule tables consts aggregateSourceFixedTemplate := by
  unfold aggregateSourceWithIxvmKeyFromDigest at h
  cases hds : (digestBytes.size == 32) with
  | false => simp [hds, bind, Except.bind] at h
  | true =>
    simp only [hds, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    obtain ⟨pk, _, h1⟩ := except_bind_ok' h
    cases hsz : (decide ((FlatIxvmTables.ofParsed pk digestBytes).nodes.size < 4294967296) &&
        decide ((FlatIxvmTables.ofParsed pk digestBytes).ids.size < 4294967296) &&
        decide ((FlatIxvmTables.ofParsed pk digestBytes).lookups.size < 4294967296)) with
    | false => simp [hsz] at h1
    | true =>
      simp only [hsz, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h1
      obtain ⟨_, _, h2⟩ := except_bind_ok' h1
      obtain ⟨_, _, h3⟩ := except_bind_ok' h2
      simp only [Except.ok.injEq] at h3
      exact ⟨_, _, h3.symm⟩

private theorem fixedIxvmAggregateProgramAstPinned_congr {α β : Type}
    {p : Modules.Program α} {q : Modules.Program β}
    (hfn : ∀ modName fnName callees n,
      fnHasCallsAndAsserts p modName fnName callees n =
        fnHasCallsAndAsserts q modName fnName callees n)
    (hhas : ∀ modName fnName,
      hasModuleFunction p modName fnName = hasModuleFunction q modName fnName) :
    FixedIxvmAggregateProgramAstPinned p = FixedIxvmAggregateProgramAstPinned q := by
  unfold FixedIxvmAggregateProgramAstPinned
  simp only [hfn, hhas]

/-- Universal source AST pin: ANY `(vkBytes, digestBytes)` accepted by
`aggregateSourceWithIxvmKeyFromDigest` satisfies both `FixedIxvmAggregateProgramAstPinned`
and `OodLoopFixedBindsFixedHeights`! -/
theorem aggregateSourceWithIxvmKeyFromDigest_ast_pinned
    {vkBytes digestBytes : ByteArray} {src : Modules.Program Nat}
    (h : aggregateSourceWithIxvmKeyFromDigest vkBytes digestBytes = .ok src) :
    FixedIxvmAggregateProgramAstPinned src = true ∧
    OodLoopFixedBindsFixedHeights src = true := by
  obtain ⟨tables, consts, rfl⟩ := aggregateSourceWithIxvmKeyFromDigest_eq_patch h
  have hfn : ∀ modName fnName callees n,
      fnHasCallsAndAsserts (patchFixedIxvmModule tables consts aggregateSourceFixedTemplate)
        modName fnName callees n =
      fnHasCallsAndAsserts aggregateSourceFixedTemplate modName fnName callees n := by
    intro modName fnName callees n
    unfold fnHasCallsAndAsserts
    rw [findModuleFunction?_patchFixedIxvmModule]
  have hhas : ∀ modName fnName,
      hasModuleFunction (patchFixedIxvmModule tables consts aggregateSourceFixedTemplate)
        modName fnName =
      hasModuleFunction aggregateSourceFixedTemplate modName fnName := by
    intro modName fnName
    unfold hasModuleFunction
    rw [findModuleFunction?_patchFixedIxvmModule]
  constructor
  · rw [fixedIxvmAggregateProgramAstPinned_congr hfn hhas]
    exact aggregateSourceFixedTemplate_ast_pinned
  · unfold OodLoopFixedBindsFixedHeights
    rw [findModuleFunction?_patchFixedIxvmModule]
    exact aggregateSourceFixedTemplate_ood_loop_fixed_binds_fixed_heights

/-- None of `MultiStark`, `Aggregation`, `FixedIxvmKey`, or `StarkVerifier` appear in the
shared library prefix of `MultiStark.withLibraries`. -/
theorem libraries_disjoint_fixed_ixvm :
    let libPrefix : Modules.Program Fp :=
      (Aiur.Library.Blake3.Goldilocks.program.append
        (Aiur.Library.Option.declarations.toField Fp)).append
        Aiur.Library.Field.Goldilocks.program
    libPrefix.findModule? "MultiStark" = none ∧
    libPrefix.findModule? "Aggregation" = none ∧
    libPrefix.findModule? "FixedIxvmKey" = none ∧
    libPrefix.findModule? "StarkVerifier" = none := by
  have hbase := libraries_disjoint_aggregate
  have hb : Aiur.Library.Blake3.Goldilocks.program.findModule? "FixedIxvmKey" = none := rfl
  have ho : Aiur.Library.Option.declarations.findModule? "FixedIxvmKey" = none := by decide
  have hf : Aiur.Library.Field.Goldilocks.declarations.findModule? "FixedIxvmKey" = none := by decide
  refine ⟨hbase.1, hbase.2.1, ?_, hbase.2.2⟩
  apply findModule?_append_none
  · exact findModule?_append_none _ _ _ hb (findModule?_map_none _ _ _ ho)
  · exact findModule?_map_none _ _ _ hf

/-- Universal Goldilocks AST pin: ANY `(vkBytes, digestBytes)` accepted by
`aggregateProgramWithIxvmKeyFromDigest` satisfies `FixedIxvmAggregateProgramAstPinned`. -/
theorem aggregateProgramWithIxvmKeyFromDigest_ast_pinned
    {vkBytes digestBytes : ByteArray} {prog : Modules.Program MultiStark.F}
    (h : aggregateProgramWithIxvmKeyFromDigest vkBytes digestBytes = .ok prog) :
    FixedIxvmAggregateProgramAstPinned prog = true := by
  unfold aggregateProgramWithIxvmKeyFromDigest at h
  obtain ⟨src, hsrc, hok⟩ := except_bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  subst hok
  have hdisj := libraries_disjoint_fixed_ixvm
  have hpin := (aggregateSourceWithIxvmKeyFromDigest_ast_pinned hsrc).1
  have hrew : ∀ (m fn : String),
      (m = "MultiStark" ∨ m = "Aggregation" ∨ m = "FixedIxvmKey" ∨ m = "StarkVerifier") →
      findModuleFunction? (MultiStark.withLibraries src) m fn =
      (findModuleFunction? src m fn).map (fun fd => { fd with body := fd.body.map Nat.cast }) := by
    intro m fn hm
    unfold MultiStark.withLibraries
    have hnone : ((Aiur.Library.Blake3.Goldilocks.program.append
          (Aiur.Library.Option.declarations.toField MultiStark.F)).append
          Aiur.Library.Field.Goldilocks.program).findModule? m = none := by
      rcases hm with rfl | rfl | rfl | rfl
      · exact hdisj.1
      · exact hdisj.2.1
      · exact hdisj.2.2.1
      · exact hdisj.2.2.2
    rw [findModuleFunction?_append_right _ _ m fn hnone]
    unfold Modules.Program.toField
    exact findModuleFunction?_map (Nat.cast : Nat → MultiStark.F) src m fn
  have hfnLift : ∀ m fn cs n,
      (m = "MultiStark" ∨ m = "Aggregation" ∨ m = "FixedIxvmKey" ∨ m = "StarkVerifier") →
      fnHasCallsAndAsserts (MultiStark.withLibraries src) m fn cs n =
        fnHasCallsAndAsserts src m fn cs n := by
    intro m fn cs n hm
    unfold fnHasCallsAndAsserts
    rw [hrew m fn hm]
    cases findModuleFunction? src m fn with
    | none => rfl
    | some fd => simp only [Option.map_some, exprCalls_map, exprAssertCount_map]
  have hhasLift : ∀ fn,
      hasModuleFunction (MultiStark.withLibraries src) "Aggregation" fn =
        hasModuleFunction src "Aggregation" fn := by
    intro fn
    unfold hasModuleFunction
    rw [hrew "Aggregation" fn (Or.inr (Or.inl rfl))]
    cases findModuleFunction? src "Aggregation" fn <;> rfl
  unfold FixedIxvmAggregateProgramAstPinned at hpin ⊢
  simp only [
    hfnLift "MultiStark" _ _ _ (Or.inl rfl),
    hfnLift "Aggregation" _ _ _ (Or.inr (Or.inl rfl)),
    hfnLift "FixedIxvmKey" _ _ _ (Or.inr (Or.inr (Or.inl rfl))),
    hfnLift "StarkVerifier" _ _ _ (Or.inr (Or.inr (Or.inr rfl))),
    hhasLift]
  exact hpin

/-- Universal Goldilocks AST pin for the pure-Lean fixed-`IxVM`-VK aggregator builder. -/
theorem aggregateProgramWithIxvmKeyPure_ast_pinned
    {vkBytes : ByteArray} {prog : Modules.Program MultiStark.F}
    (h : aggregateProgramWithIxvmKeyPure vkBytes = .ok prog) :
    FixedIxvmAggregateProgramAstPinned prog = true :=
  aggregateProgramWithIxvmKeyFromDigest_ast_pinned h

/-- Universal Goldilocks AST pin for the export-time fixed-`IxVM`-VK aggregator builder. -/
theorem aggregateProgramWithIxvmKey_ast_pinned
    {vkBytes : ByteArray} {prog : Modules.Program MultiStark.F}
    (h : aggregateProgramWithIxvmKey vkBytes = .ok prog) :
    FixedIxvmAggregateProgramAstPinned prog = true :=
  aggregateProgramWithIxvmKeyFromDigest_ast_pinned h

/-! ## 6. Constructive Mutation Negative Controls for `FixedIxvmKey` -/

/-- `aggregateSourceFixedTemplate` with `FixedIxvmKey::ood_loop_fixed`'s fixed-table height
assertion replaced by `0`. -/
def mutatedFixedSourceNoFixedHeight : Modules.Program Nat :=
  match findModuleFunction? aggregateSourceFixedTemplate "FixedIxvmKey" "ood_loop_fixed" with
  | some f =>
    mutateModuleFn aggregateSourceFixedTemplate "FixedIxvmKey" "ood_loop_fixed"
      (exprReplace isFixedHeightAssert (.literal 0) f.body)
  | none => aggregateSourceFixedTemplate

/-- **Negative Control (Fixed-Table Height Binding):** Dropping the fixed-table height assertion
from `FixedIxvmKey::ood_loop_fixed` breaks both `OodLoopFixedBindsFixedHeights` and
`FixedIxvmAggregateProgramAstPinned`. -/
theorem mutated_fixed_drop_fixed_height_fails_pins :
    OodLoopFixedBindsFixedHeights mutatedFixedSourceNoFixedHeight = false ∧
    FixedIxvmAggregateProgramAstPinned mutatedFixedSourceNoFixedHeight = false := by
  decide

/-- `aggregateSourceFixedTemplate` with `FixedIxvmKey::assert_vk_digest` replaced by a no-op. -/
def mutatedFixedSourceNoDigestAssert : Modules.Program Nat :=
  mutateModuleFn aggregateSourceFixedTemplate "FixedIxvmKey" "assert_vk_digest" (.tuple [])

/-- **Negative Control (`allowed_digest` ABI Binding):** Dropping the 8-word digest check from
`FixedIxvmKey::assert_vk_digest` breaks `FixedIxvmAggregateProgramAstPinned`. -/
theorem mutated_fixed_drop_vk_digest_fails_pin :
    FixedIxvmAggregateProgramAstPinned mutatedFixedSourceNoDigestAssert = false := by
  decide

/-! ## 7. Stage-Isolated End-to-End Composition for Fixed-`IxVM`-VK Aggregator -/

/-- **Stage-Isolated Headline Theorem for Fixed-`IxVM`-VK Aggregator (`aggregated_root_sound_fixed_ixvm`):**
Lifts `aggregated_root_sound` to ANY concrete Protocol `v6` `IxVM` verifying key `vkBytes`
compiled via `aggregateProgramWithIxvmKeyFromDigest vkBytes digestBytes = .ok prog`,
delivering:
- `RecursionVerifierAstPinned MultiStark.recursionProgram = true`,
- `FixedIxvmAggregateProgramAstPinned prog = true`,
- Observed `MultiStark::ix_aggr` execution under `prepared.ObsFn ixAggrEntry`,
- Cumulative ROM tree error union bound `nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε`,
- Inductive 19-shape soundness `AggrNodeHolds sem rootStmt`, and
- Per-child `verifyBatchBytes = true` acceptance (up to a concrete BLAKE3 collision). -/
theorem aggregated_root_sound_fixed_ixvm
    {vkBytes digestBytes : ByteArray} {prog : Modules.Program MultiStark.F}
    (hprog : aggregateProgramWithIxvmKeyFromDigest vkBytes digestBytes = .ok prog)
    (prepared : Aiur.Modules.Prepared prog)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {entry : Aiur.Modules.Selection prog prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    {rom : Aiur.WidthROM Fp}
    (ivlsOf : ℕ → List (ℕ × ℕ))
    (hdisj : ∀ w, DisjointIntervals (ivlsOf w))
    (hrom_lt : ∀ w,
      (∑ x : Fp, (rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length) + 1 <
        CertiFri.P3.Goldilocks.order)
    (hmemseg : ∀ (w : ℕ) (x : Fp),
      (((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length : Fp) -
        ((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x - 1)).length : Fp)) +
        memsegBoundary (ivlsOf w) x = 0)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (rows : List (Row Fp)) (hrows_len : rows.length ≤ 2 ^ 39)
    (inspected : List (Option (RuleClaims (Message Fp))))
    (hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM rom) root = .ok ())
    (hinsp : rows.mapM (plan.inspectRow (Erasure.rawROM rom)) = .ok inspected)
    (hdem_lt : (Balance.required
        (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
        root (activeRules inspected)).length < CertiFri.P3.Goldilocks.order)
    (provWeight : RuleClaims (Message Fp) → Fp)
    (hbal : ∀ claim ∈ Balance.required
          (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
          root (activeRules inspected),
        (((activeRules inspected).filter fun r => decide (r.1 = claim)).map provWeight).sum =
          ((((Balance.required
            (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
            root (activeRules inspected)).countP fun x => decide (x = claim)) : ℕ) : Fp))
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt)
    (nodeProbs : List ℝ) {ε : ℝ}
    (hLenProbs : nodeProbs.length = t.verificationCount)
    (hNodeBound : ∀ p ∈ nodeProbs, p ≤ ε) :
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    FixedIxvmAggregateProgramAstPinned prog = true ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε ∧
    AggrNodeHolds sem rootStmt ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) := by
  have hObs := prepared_obs_of_extracted_trace prepared compiled physical certified bits plan
    activated selected ivlsOf hdisj hrom_lt hmemseg signed rooted outside rows hrows_len
    inspected hctx hinsp hdem_lt provWeight hbal arguments decoded
  obtain ⟨hDeriv, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  have hErr : nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε := by
    rw [← hLenProbs]
    exact tree_rom_error_bound nodeProbs hNodeBound
  exact ⟨recursionProgram_ast_pinned, aggregateProgramWithIxvmKeyFromDigest_ast_pinned hprog,
    hObs, hErr, aggrDerivation19_invariant hDeriv, hChildOk⟩

end Ix.Cert.Aggr
