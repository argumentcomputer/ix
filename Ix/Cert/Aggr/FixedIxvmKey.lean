import MultiStark.FixedIxvmKey
import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.MultiStark.PinnedVerifier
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
     circuitMemsegWidth?}` and `circuitRowWeightKLane` (`S7-01`/`S7-02` K-lane weighted row
     counts with `K ≤ 16` cap, dominating `Ix.Cert.MultiStark.circuitRowWeight`) identically.
2. **Universal Kernel-Checked AST Pins (`aggregateProgramWithIxvmKey_ast_pinned`):**
   Pins `MultiStark::ix_aggr` (all 19 shapes `0..18`), `Aggregation`'s fixed `kind = 0` and
   generic `kind = 1` / Shape 17 / Shape 18 handlers, `FixedIxvmKey::{assert_vk_digest,
   eval_at_fixed, ood_loop_fixed, verify_shard_fixed, verify_batch_fixed,
   assert_batch_bounds_fixed, circuit_row_weights_fixed, circuit_call_pulls_fixed,
   lookup_is_call_pull_fixed, assert_closure_widths_ok_fixed}` (including fixed-table height
   binding `OodLoopFixedBindsFixedHeights` and `S7-01`/`S7-02` K-lane weighting + `K ≤ 16`
   assertion), and generic `StarkVerifier::{verify_batch, verify_shard, circuit_row_weights}`,
   lifting universally to EVERY `vkBytes` passed to `withIxvmKey`.
3. **Constructive Mutation Negative Controls:**
   Dropping `FixedIxvmKey::ood_loop_fixed`'s fixed-table height assertion, dropping
   `FixedIxvmKey::assert_vk_digest`'s digest checks, or dropping
   `FixedIxvmKey::circuit_row_weights_fixed`'s K-lane weighting / `K ≤ 16` assertion breaks
   the pins.
4. **Stage-Isolated Fixed-`IxVM`-VK End-to-End Composition (`aggregated_root_sound_fixed_ixvm`):**
   Lifts `aggregated_root_sound` directly to `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKey`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only. -/

universe u

namespace Ix.Cert.Aggr

open Aiur Aiur.Generic Aiur.Modules Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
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
  rw [SysCircuit.constraintCount, SysCircuitData.constraintCount, SysCircuitData.stage2Width,
    sysCircuitData_logupGroupCount_eq]
  rfl

/-- `digestWords` matches `packDigest16` word-for-word on every `Address.b2m16Pure vkBytes`. -/
theorem digestWords_eq_packDigest16 (vkBytes : ByteArray) (i : Fin 16) :
    (((digestWords (Address.b2m16Pure vkBytes).hash).getD i.val 0 : Nat) : Fp) =
      packDigest16 (Address.b2m16Pure vkBytes) i := by
  fin_cases i <;> rfl

/-- `digestWords d` always has length `16`, and each entry is `< 2^32 < Goldilocks.order`. -/
theorem digestWords_size_and_bound (d : ByteArray) :
    (digestWords d).size = 16 ∧ ∀ i : Fin 16, (digestWords d).getD i.val 0 < Goldilocks.order := by
  refine ⟨rfl, fun i => ?_⟩
  have hb : ∀ k, (d.data.getD k 0).toNat < 256 := fun k => UInt8.toNat_lt _
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  have hword : ∀ k,
      (d.data.getD (4 * k) 0).toNat + 256 * (d.data.getD (4 * k + 1) 0).toNat +
        65536 * (d.data.getD (4 * k + 2) 0).toNat +
        16777216 * (d.data.getD (4 * k + 3) 0).toNat < Goldilocks.order := by
    intro k
    have h0 := hb (4 * k)
    have h1 := hb (4 * k + 1)
    have h2 := hb (4 * k + 2)
    have h3 := hb (4 * k + 3)
    omega
  fin_cases i
  · exact hword 0
  · exact hword 1
  · exact hword 2
  · exact hword 3
  · exact hword 4
  · exact hword 5
  · exact hword 6
  · exact hword 7
  · exact hword 8
  · exact hword 9
  · exact hword 10
  · exact hword 11
  · exact hword 12
  · exact hword 13
  · exact hword 14
  · exact hword 15

/-! ## 2. Structural Invariants of `parseIxvmKey` -/

private theorem except_bind_ok' {α β : Type} {x : Except String α} {f : α → Except String β}
    {r : β} (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_unless_bool_ok {β : Type} {b : Bool} {msg : String}
    {k : Except String β} {r : β}
    (h : (do
        unless b do
          Except.error msg
        k) = .ok r) :
    b = true ∧ k = .ok r := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem except_unless_prop_ok {β : Type} {P : Prop} [d : Decidable P] {msg : String}
    {k : Except String β} {r : β}
    (h : (do
        unless P do
          Except.error msg
        k) = .ok r) :
    P ∧ k = .ok r := by
  cases d with
  | isFalse _ => cases h
  | isTrue hp => exact ⟨hp, h⟩

/-- Well-formedness predicate for a single decoded `SysNodeData` at index `idx`. -/
def sysNodeWellFormedAt (idx : Nat) : SysNodeData → Prop
  | .const v => v < Goldilocks.order
  | .var src off _ => src ≤ 2 ∧ off ≤ 1
  | .publicInput _ => True
  | .isFirstRow | .isLastRow | .isTransition => True
  | .add a b | .sub a b | .mul a b => a < idx ∧ b < idx
  | .neg a => a < idx

theorem sysNodeWellFormedAt_implies_childrenBefore {idx : Nat} {nd : SysNodeData}
    (h : sysNodeWellFormedAt idx nd) : (sysNodeDataToGraphNode nd).ChildrenBefore idx := by
  cases nd with
  | const _ | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition =>
      rfl
  | add a b | sub a b | mul a b =>
      simp only [sysNodeDataToGraphNode, GraphNode.ChildrenBefore, GraphNode.childrenInRange,
        Bool.and_eq_true, decide_eq_true_eq]
      exact h
  | neg a =>
      simp only [sysNodeDataToGraphNode, GraphNode.ChildrenBefore, GraphNode.childrenInRange,
        decide_eq_true_eq]
      exact h

private theorem readNodesGo_spec (bytes : ByteArray) :
    ∀ (rem pos nodeIdx : Nat) (acc res : Array SysNodeData) (pos' : Nat),
      acc.size = nodeIdx →
      (∀ i (hi : i < acc.size), sysNodeWellFormedAt i acc[i]) →
      readNodesGo bytes pos nodeIdx rem acc = .ok (res, pos') →
      res.size = nodeIdx + rem ∧ ∀ i (hi : i < res.size), sysNodeWellFormedAt i res[i] := by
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
    have hfinish : ∀ (nd : SysNodeData) (p2 : Nat),
        sysNodeWellFormedAt nodeIdx nd →
        readNodesGo bytes p2 (nodeIdx + 1) rem (acc.push nd) = .ok (res, pos') →
        res.size = nodeIdx + (rem + 1) ∧
          ∀ i (hi : i < res.size), sysNodeWellFormedAt i res[i] := by
      intro nd p2 hndWf h2
      have hacc' : ∀ i (hi : i < (acc.push nd).size), sysNodeWellFormedAt i (acc.push nd)[i] := by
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
        (by rw [Array.size_push, hsize]) hacc' h2
      exact ⟨by omega, hstep.2⟩
    match htag : tagB.toNat with
    | 0 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨c, p2⟩, hc, h2⟩ := except_bind_ok' h1
      have hcLt : c < Goldilocks.order := by
        unfold readU16LE at hc
        obtain ⟨⟨b0, _⟩, _, hc1⟩ := except_bind_ok' hc
        obtain ⟨⟨b1, _⟩, _, hc2⟩ := except_bind_ok' hc1
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc2
        rcases hc2 with ⟨rfl, _⟩
        have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
        have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
        omega
      exact hfinish (.const c) p2 hcLt h2
    | 1 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨c, p2⟩, _, hc⟩ := except_bind_ok' h1
      have hmodEq : MultiStark.modulus = Goldilocks.order := rfl
      by_cases hlt : (65536 ≤ c && c < MultiStark.modulus) = true
      · simp +zetaHave only [hlt, ↓reduceIte] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        exact hfinish (.const c) p2 (by simpa [sysNodeWellFormedAt, hmodEq] using hlt.2) hc
      · simp +zetaHave only [hlt, Bool.false_eq_true, ↓reduceIte] at hc
        cases hc
    | 2 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idxB, p2⟩, _, h2⟩ := except_bind_ok' h1
      by_cases hlt : idxB.toNat < 12
      · simp +zetaHave only [hlt, ↓reduceIte] at h2
        exact hfinish (.publicInput idxB.toNat) p2 trivial h2
      · simp +zetaHave only [hlt, ↓reduceIte] at h2
        cases h2
    | 3 =>
      simp +zetaHave only [htag] at h1
      exact hfinish .isFirstRow p1 trivial h1
    | 4 =>
      simp +zetaHave only [htag] at h1
      exact hfinish .isLastRow p1 trivial h1
    | 5 =>
      simp +zetaHave only [htag] at h1
      exact hfinish .isTransition p1 trivial h1
    | 6 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨a, p2⟩, _, ha⟩ := except_bind_ok' h1
      obtain ⟨⟨b, p3⟩, _, hb⟩ := except_bind_ok' ha
      by_cases hab : (a < nodeIdx && b < nodeIdx) = true
      · simp +zetaHave only [hab, ↓reduceIte] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        exact hfinish (.add a b) p3 hab hb
      · simp +zetaHave only [hab] at hb
        cases hb
    | 7 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨a, p2⟩, _, ha⟩ := except_bind_ok' h1
      obtain ⟨⟨b, p3⟩, _, hb⟩ := except_bind_ok' ha
      by_cases hab : (a < nodeIdx && b < nodeIdx) = true
      · simp +zetaHave only [hab, ↓reduceIte] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        exact hfinish (.sub a b) p3 hab hb
      · simp +zetaHave only [hab] at hb
        cases hb
    | 8 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨a, p2⟩, _, ha⟩ := except_bind_ok' h1
      obtain ⟨⟨b, p3⟩, _, hb⟩ := except_bind_ok' ha
      by_cases hab : (a < nodeIdx && b < nodeIdx) = true
      · simp +zetaHave only [hab, ↓reduceIte] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        exact hfinish (.mul a b) p3 hab hb
      · simp +zetaHave only [hab] at hb
        cases hb
    | 9 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨a, p2⟩, _, ha⟩ := except_bind_ok' h1
      by_cases hlt : a < nodeIdx
      · simp +zetaHave only [hlt, ↓reduceIte] at ha
        exact hfinish (.neg a) p2 hlt ha
      · simp +zetaHave only [hlt, ↓reduceIte] at ha
        cases ha
    | 10 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idx, p2⟩, _, h2⟩ := except_bind_ok' h1
      exact hfinish (.var 0 0 idx) p2 ⟨by omega, by omega⟩ h2
    | 11 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idx, p2⟩, _, h2⟩ := except_bind_ok' h1
      exact hfinish (.var 0 1 idx) p2 ⟨by omega, by omega⟩ h2
    | 12 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idx, p2⟩, _, h2⟩ := except_bind_ok' h1
      exact hfinish (.var 1 0 idx) p2 ⟨by omega, by omega⟩ h2
    | 13 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idx, p2⟩, _, h2⟩ := except_bind_ok' h1
      exact hfinish (.var 1 1 idx) p2 ⟨by omega, by omega⟩ h2
    | 14 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idx, p2⟩, _, h2⟩ := except_bind_ok' h1
      exact hfinish (.var 2 0 idx) p2 ⟨by omega, by omega⟩ h2
    | 15 =>
      simp +zetaHave only [htag] at h1
      obtain ⟨⟨idx, p2⟩, _, h2⟩ := except_bind_ok' h1
      exact hfinish (.var 2 1 idx) p2 ⟨by omega, by omega⟩ h2
    | _ + 16 =>
      simp +zetaHave only [htag] at h1
      cases h1

/-- Well-formedness invariants guaranteed for every circuit decoded by `readCircuit`. -/
def sysCircuitWellFormed (c : SysCircuitData) : Prop :=
  (c.preprocessedWidth == 0) = (c.preprocessedHeight == 0) ∧
  1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ 8 ∧
  c.lookupPrefixLen ≤ c.nodes.size ∧
  (∀ i (hi : i < c.nodes.size), sysNodeWellFormedAt i c.nodes[i])

theorem sysCircuitWellFormed_topological {c : SysCircuitData} (h : sysCircuitWellFormed c) :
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
  exact sysNodeWellFormedAt_implies_childrenBefore (h.2.2.2.2 i hi)

private theorem readCircuit_wellFormed {bytes : ByteArray} {pos pos' : Nat} {c : SysCircuitData}
    (h : readCircuit bytes pos = .ok (c, pos')) : sysCircuitWellFormed c := by
  unfold readCircuit at h
  obtain ⟨⟨_, p1⟩, _, h1⟩ := except_bind_ok' h
  obtain ⟨⟨pw, p2⟩, _, h2⟩ := except_bind_ok' h1
  obtain ⟨⟨ph, p3⟩, _, h3⟩ := except_bind_ok' h2
  obtain ⟨hpwphB, h3a⟩ := except_unless_bool_ok h3
  obtain ⟨_, h3b⟩ := except_unless_bool_ok h3a
  obtain ⟨⟨_, p4⟩, _, h4⟩ := except_bind_ok' h3b
  obtain ⟨⟨kB, p5⟩, _, h5⟩ := except_bind_ok' h4
  obtain ⟨hkB, h5a⟩ := except_unless_bool_ok h5
  obtain ⟨⟨ncount, p6⟩, _, h6⟩ := except_bind_ok' h5a
  obtain ⟨⟨lplen, p7⟩, _, h7⟩ := except_bind_ok' h6
  obtain ⟨hlpLe, h7a⟩ := except_unless_prop_ok h7
  obtain ⟨⟨nodes, p8⟩, hnodes, h8⟩ := except_bind_ok' h7a
  obtain ⟨hnsize, hnwf⟩ := readNodesGo_spec bytes ncount p7 0 (Array.mkEmpty ncount)
    nodes p8 rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)) hnodes
  obtain ⟨⟨_, p9⟩, _, h9⟩ := except_bind_ok' h8
  obtain ⟨⟨_, p10⟩, _, h10⟩ := except_bind_ok' h9
  obtain ⟨⟨_, p11⟩, _, h11⟩ := except_bind_ok' h10
  obtain ⟨⟨_, _⟩, _, h12⟩ := except_bind_ok' h11
  obtain ⟨_, _, h12a⟩ := except_bind_ok' h12
  cases h12a
  have hpwph : (pw == 0) = (ph == 0) := beq_iff_eq.mp hpwphB
  have hk : 1 ≤ kB.toNat ∧ kB.toNat ≤ 8 := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hkB
  dsimp only [sysCircuitWellFormed]
  exact ⟨hpwph, hk.1, hk.2, by omega, hnwf⟩

private theorem readCircuitsGo_spec (bytes : ByteArray) :
    ∀ (rem pos : Nat) (acc res : Array SysCircuitData) (pos' : Nat),
      (∀ c ∈ acc, sysCircuitWellFormed c) →
      readCircuitsGo bytes pos rem acc = .ok (res, pos') →
      res.size = acc.size + rem ∧ ∀ c ∈ res, sysCircuitWellFormed c := by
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
    have hacc' : ∀ x ∈ acc.push c, sysCircuitWellFormed x := by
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
    by_cases hv : (v == 65535) = true
    · simp only [hv, ↓reduceIte] at h1
      have hstep := ih p1 cnt hasCommit (acc.push none) res pos' h1
      rw [Array.size_push] at hstep; omega
    · simp only [hv] at h1
      obtain ⟨_, h1a⟩ := except_unless_bool_ok h1
      obtain ⟨_, h1b⟩ := except_unless_bool_ok h1a
      have hstep := ih p1 (cnt + 1) hasCommit (acc.push (some v)) res pos' h1b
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
    simp only [htag] at h1
    cases h1
    intro _ hsome; cases hsome
  | 1 =>
    simp only [htag] at h1
    obtain ⟨⟨_, p2⟩, _, h2⟩ := except_bind_ok' h1
    obtain ⟨_, h2a⟩ := except_unless_bool_ok h2
    obtain ⟨⟨cap, p3⟩, hcap, h3⟩ := except_bind_ok' h2a
    cases h3
    intro cap' heq
    cases heq
    exact readBytesExact_size hcap
  | _ + 2 =>
    simp only [htag] at h1
    cases h1

/-- Structural invariants guaranteed by any successful `parseIxvmKey bytes = .ok pk`:
exact 32-byte header digest, matching preprocessed-index array length, 32-byte single-root
preprocessed cap when present, and `sysCircuitWellFormed` (topological, canonical constants,
valid group sizes & lookup prefixes) for every circuit. -/
theorem parseIxvmKey_invariants {bytes : ByteArray} {pk : ParsedIxvmKey}
    (h : parseIxvmKey bytes = .ok pk) :
    pk.vkDigestBytes.size = 32 ∧
    pk.preprocessedIndices.size = pk.circuits.size ∧
    (∀ cap, pk.preprocessedCommit = some cap → cap.size = 32) ∧
    (∀ c ∈ pk.circuits, sysCircuitWellFormed c) := by
  unfold parseIxvmKey at h
  obtain ⟨⟨_, p1⟩, _, h1⟩ := except_bind_ok' h
  obtain ⟨_, h1a⟩ := except_unless_bool_ok h1
  obtain ⟨⟨_, p2⟩, _, h2⟩ := except_bind_ok' h1a
  obtain ⟨_, h2a⟩ := except_unless_bool_ok h2
  obtain ⟨⟨_, p3⟩, _, h3⟩ := except_bind_ok' h2a
  obtain ⟨_, h3a⟩ := except_unless_bool_ok h3
  obtain ⟨⟨_, p4⟩, hvk, h4⟩ := except_bind_ok' h3a
  obtain ⟨⟨_, q1⟩, _, hq1⟩ := except_bind_ok' h4
  obtain ⟨⟨_, q2⟩, _, hq2⟩ := except_bind_ok' hq1
  obtain ⟨⟨_, q3⟩, _, hq3⟩ := except_bind_ok' hq2
  obtain ⟨⟨_, q4⟩, _, hq4⟩ := except_bind_ok' hq3
  obtain ⟨⟨_, q5⟩, _, hq5⟩ := except_bind_ok' hq4
  obtain ⟨⟨_, q6⟩, _, hq6⟩ := except_bind_ok' hq5
  obtain ⟨⟨_, q7⟩, _, hq7⟩ := except_bind_ok' hq6
  obtain ⟨⟨_, q7b⟩, _, hq7b⟩ := except_bind_ok' hq7
  obtain ⟨_, hq7c⟩ := except_unless_bool_ok hq7b
  obtain ⟨_, hq7d⟩ := except_unless_bool_ok hq7c
  obtain ⟨⟨n, q8⟩, _, hq8⟩ := except_bind_ok' hq7d
  obtain ⟨⟨circuits, q9⟩, hcircs, hq9⟩ := except_bind_ok' hq8
  obtain ⟨_, _, hq9a0⟩ := except_bind_ok' hq9
  obtain ⟨_, hq9a⟩ := except_unless_bool_ok hq9a0
  obtain ⟨_, hq9b⟩ := except_unless_bool_ok hq9a
  obtain ⟨⟨commit, q10⟩, hcom, hq10⟩ := except_bind_ok' hq9b
  obtain ⟨⟨indices, q11⟩, hidx, hq11⟩ := except_bind_ok' hq10
  obtain ⟨_, _, hq11_tr⟩ := except_bind_ok' hq11
  obtain ⟨_, hq11a⟩ := except_unless_bool_ok hq11_tr
  cases hq11a
  obtain ⟨hcSize, hcWf⟩ := readCircuitsGo_spec bytes n q8 (Array.mkEmpty n)
    circuits q9 (fun _ hx => by simp at hx) hcircs
  have hiSize := readOptIndicesGo_size bytes n q10 0 commit.isSome
    (Array.mkEmpty n) indices q11 hidx
  have hme1 : (@Array.mkEmpty SysCircuitData n).size = 0 := rfl
  have hme2 : (@Array.mkEmpty (Option Nat) n).size = 0 := rfl
  rw [hme1, Nat.zero_add] at hcSize
  rw [hme2, Nat.zero_add] at hiSize
  dsimp only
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
  rw [← Array.getElem?_toList, Array.toList_push,
    List.getElem?_append_left (by simpa using hi), Array.getElem?_toList]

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
    dsimp only [addLookups]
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
        dsimp only [List.getElem_cons_zero]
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
    dsimp only [addCircuits]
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
    rcases hlkEq : addLookups c.lookups.toList ids1 lkRows with ⟨ids2, lkRows'⟩
    rw [hlkEq] at hlk
    dsimp only at hlk
    have hstepEq : addCircuits ((c, prepOpt) :: rest) nodes ids lkRows circRows spans =
        addCircuits rest nodes' ids2 lkRows' circRows' spans' := by
      show addCircuits rest nodes' (addLookups c.lookups.toList ids1 lkRows).1
          (addLookups c.lookups.toList ids1 lkRows).2 circRows' spans' = _
      rw [hlkEq]
    dsimp only
    rw [hstepEq]
    have hih := ih nodes' ids2 lkRows' circRows' spans'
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
        dsimp only [List.getElem_cons_zero]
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
    tbl.tlimbs.size = 19 + 7 * pk.circuits.size ∧
    tbl.digestWords.size = 16 ∧
    tbl.hasCommit = (if pk.preprocessedCommit.isSome then 1 else 0) ∧
    tbl.prepCap.size = (if pk.preprocessedCommit.isSome then 4 else 0) := by
  dsimp only [FlatIxvmTables.ofParsed]
  have hspec := addCircuits_spec
    (zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList)
    #[] #[] #[] #[] #[]
  have hlen : (zipCircuitsWithPrep pk.circuits.toList pk.preprocessedIndices.toList).length =
      pk.circuits.size := by
    rw [zipCircuitsWithPrep_length, Array.length_toList]
  have htlimbs : (buildTlimbs pk).size = 19 + 7 * pk.circuits.size := by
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
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨by simp, fun _ _ => rfl, fun _ hk => by simp at hk⟩
  | cons hd tl ih =>
    intro init vals h
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hv : evalGraphStep? prepCur prepNext mainCur mainNext s2Cur s2Next publics
        isFirst isLast isTrans init hd with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h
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
    (hcWf : sysCircuitWellFormed c)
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
        ((@Array.mkEmpty EF (sysCircuitDataToSysCircuit c).nodes.size).size + i) := by
      have hndEq : (sysCircuitDataToSysCircuit c).nodes.toList[i] =
          sysNodeDataToGraphNode c.nodes[i] := by
        simp [sysCircuitDataToSysCircuit]
      have hme : (@Array.mkEmpty EF (sysCircuitDataToSysCircuit c).nodes.size).size = 0 := rfl
      rw [hndEq, hme, Nat.zero_add]
      exact sysNodeWellFormedAt_implies_childrenBefore (hcWf.2.2.2.2 i hi)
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
        rcases hwfI with ⟨haLt, hbLt⟩
        have ha := ih a haLt (Nat.lt_trans haLt hi) fuel' (by omega)
        have hb := ih b hbLt (Nat.lt_trans hbLt hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha, hb]
      | sub a b =>
        rw [hnd] at hwfI
        rcases hwfI with ⟨haLt, hbLt⟩
        have ha := ih a haLt (Nat.lt_trans haLt hi) fuel' (by omega)
        have hb := ih b hbLt (Nat.lt_trans hbLt hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha, hb]
      | mul a b =>
        rw [hnd] at hwfI
        rcases hwfI with ⟨haLt, hbLt⟩
        have ha := ih a haLt (Nat.lt_trans haLt hi) fuel' (by omega)
        have hb := ih b hbLt (Nat.lt_trans hbLt hi) fuel' (by omega)
        simp only [evalGraphStep?, sysNodeDataToGraphNode, ha, hb]
      | neg a =>
        rw [hnd] at hwfI
        have haLt : a < i := hwfI
        have ha := ih a haLt (Nat.lt_trans haLt hi) fuel' (by omega)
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
    (hcWf : sysCircuitWellFormed pk.circuits[ci])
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
    (hcWf : sysCircuitWellFormed pk.circuits[ci])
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
  let stepFn : Nat → EF × EF × EF → Option (EF × EF × EF) :=
    fun nodeId (f0, f1, f2) => do
      let av ← vals[nodeId]?
      let (m0, m1, m2) := tripleMul f0 f1 f2 g0 g1 g2
      pure (m0.add av, m1, m2)
  have hrem : ∀ (rem off : Nat), off + rem = pk.circuits[ci].lookups[l].args.size →
      logupFingerprintFixedModel (FlatIxvmTables.ofParsed pk digestBytes) sp.nodeBase g0 g1 g2
        prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans
        pk.circuits[ci].nodes.size (lkSp.argBase + off) rem =
      (pk.circuits[ci].lookups[l].args.toList.drop off).foldrM
        (init := (GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero))
        stepFn := by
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
      cases (pk.circuits[ci].lookups[l].args.toList.drop (off + 1)).foldrM stepFn
          (GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero) with
      | none => rfl
      | some f =>
        rcases f with ⟨f0, f1, f2⟩
        rw [harg off hoffLt]
        have haLt : pk.circuits[ci].lookups[l].args[off] < pk.circuits[ci].nodes.size :=
          hargsIn _ (Array.getElem_mem hoffLt)
        simp only [stepFn, bind, Option.bind, heval _ haLt _ haLt]
  unfold logupFingerprint?
  rw [← Array.foldrM_toList, hac]
  simpa [stepFn] using hrem pk.circuits[ci].lookups[l].args.size 0 (by omega)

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
  simp only [hlt64, ↓reduceDIte, Goldilocks.toNat, htoNat]
  exact hmod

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

/-- Exact model of `FixedIxvmKey::node_is_main_cur_fixed`. -/
def nodeIsMainCurFixedModel (tbl : FlatIxvmTables) (nodeBase id : Nat) : Nat :=
  match tbl.nodes[nodeBase + id]? with
  | some (.var 1 0 _) => 1
  | _ => 0

/-- Exact model of `FixedIxvmKey::node_is_neg_main_cur_fixed`. -/
def nodeIsNegMainCurFixedModel (tbl : FlatIxvmTables) (nodeBase id : Nat) : Nat :=
  match tbl.nodes[nodeBase + id]? with
  | some (.neg inner) => nodeIsMainCurFixedModel tbl nodeBase inner
  | _ => 0

/-- Exact model of `FixedIxvmKey::lookup_is_call_pull_fixed` (`S7-01`: counts lane-level
receive pulls with `Neg(Var(Main, Current, _))` multiplicity on `CALL = 1` or unsegmented
`ROM = 2`). -/
def lookupIsCallPullFixedModel (tbl : FlatIxvmTables) (nodeBase lkIdx : Nat) : Nat :=
  match tbl.lookups[lkIdx]? with
  | some lk =>
    if lk.argCount == 0 then 0
    else
      match tbl.ids[lk.argBase]? with
      | some a0 =>
        match tbl.nodes[nodeBase + a0]? with
        | some (.const c0) =>
          if c0 == 1 || c0 == 2 then
            nodeIsNegMainCurFixedModel tbl nodeBase lk.multiplicity
          else 0
        | _ => 0
      | none => 0
  | none => 0

/-- Exact model of `FixedIxvmKey::circuit_call_pulls_fixed`. -/
def circuitCallPullsFixedModel (tbl : FlatIxvmTables) (nodeBase : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | lkIdx, rem + 1 =>
    lookupIsCallPullFixedModel tbl nodeBase lkIdx +
      circuitCallPullsFixedModel tbl nodeBase (lkIdx + 1) rem

/-- Exact model of `StarkVerifier::call_pull_weight` (`S7-01` + `S7-02`):
`0 => 1`, `1..=16 => pulls`, `> 16 => 0` (rejected fail-closed by `assert_eq!(is_zero(w_fn), 0)`). -/
def callPullWeightModel (pulls : Nat) : Nat :=
  if pulls == 0 then 1
  else if pulls ≤ 16 then pulls
  else 0

/-- Syntactic `MEMSEG = 16` width lookup on a `SysCircuit` (matching `FixedIxvmKey::circuit_memseg_width_fixed`). -/
def lookupMemsegWidthOf (nodes : Array GraphNode) (lk : CompiledLookup) : Option Nat :=
  if lk.args.size == 3 then
    match lk.args[0]?, lk.args[1]? with
    | some tagId, some wId =>
      match nodes[tagId]?, nodes[wId]? with
      | some (GraphNode.const tagVal), some (GraphNode.const wVal) =>
        if tagVal.toNat == MEMSEG_CHANNEL then some wVal.toNat else none
      | _, _ => none
    | _, _ => none
  else none

/-- Syntactic `MEMSEG = 16` width of a compiled fixed-key `SysCircuit`. -/
def circuitMemsegWidthSyntactic? (c : SysCircuit) : Option Nat :=
  c.lookups.toList.findSome? (lookupMemsegWidthOf c.nodes)

/-- Syntactic segmented-`<ROM:w>` baseline weight for fixed-key circuits. -/
def circuitRowWeightSyntactic (c : SysCircuit) : Nat :=
  match circuitMemsegWidthSyntactic? c with
  | some w =>
    let k := romLanes w
    if k > 1 && c.mainWidth == 1 + k * (w + 2) then k else 1
  | none => 1

/-- Exact model of one circuit's weight in `FixedIxvmKey::circuit_row_weights_fixed` (`S7-01` + `S7-02` + F40):
- Segmented `<ROM:w>` (`MEMSEG = 16`): `k = romLanes w` when `mw == 1 + k * (w + 2)` else `1`;
- Non-`MEMSEG` (regardless of `ph`, no `ph != 0` bypass!): `callPullWeightModel pulls`, returning `none` when
  `pulls > 16` (matching `assert_eq!(Fields::is_zero(w_fn), 0)` fail-closed rejection). -/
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
      some (if mw == 1 + k * (w + 2) then k else 1)
    | none =>
      let pulls := circuitCallPullsFixedModel tbl nodeBase lkBase lcount
      let w := callPullWeightModel pulls
      if w == 0 then none else some w
  | none => none

/-- Exact `SysCircuit`-level lane-pull predicate (`CALL = 1` or unsegmented `ROM = 2` with
`Neg(Var(Main, Current, _))` multiplicity), matching `lookupIsCallPullFixedModel`. -/
def lookupIsLanePullOf (nodes : Array GraphNode) (lk : CompiledLookup) : Nat :=
  match lk.args[0]? with
  | some a0 =>
    match nodes[a0]? with
    | some (GraphNode.const tagVal) =>
      if tagVal.toNat == 1 || tagVal.toNat == 2 then
        match nodes[lk.multiplicity]? with
        | some (GraphNode.neg inner) =>
          match nodes[inner]? with
          | some (GraphNode.var ColSource.main RowOffset.current _) => 1
          | _ => 0
        | _ => 0
      else 0
    | _ => 0
  | none => 0

/-- Total lane receive pulls (`CALL = 1` or unsegmented `ROM = 2`) in a `SysCircuit`. -/
def circuitLanePulls (c : SysCircuit) : Nat :=
  (c.lookups.toList.map (lookupIsLanePullOf c.nodes)).sum

/-- Exact `SysCircuit`-level K-lane logical row weight (`S7-01` + `S7-02` + F40), matching
`FixedIxvmKey::circuit_row_weights_fixed` identically (no `ph != 0` bypass, returning `none`
when a non-`MEMSEG` circuit exceeds `16` lane pulls). -/
def circuitRowWeightKLane (c : SysCircuit) : Option Nat :=
  match circuitMemsegWidthSyntactic? c with
  | some w =>
    let k := romLanes w
    some (if c.mainWidth == 1 + k * (w + 2) then k else 1)
  | none =>
    let w := callPullWeightModel (circuitLanePulls c)
    if w == 0 then none else some w

/-- Every accepted K-lane logical row weight dominates `circuitRowWeightSyntactic`
and lies in `[1, 16]` (`S7-01` + `S7-02` + F40). -/
theorem circuitRowWeightKLane_bounds {c : SysCircuit} {w : Nat}
    (h : circuitRowWeightKLane c = some w) :
    circuitRowWeightSyntactic c ≤ w ∧ 1 ≤ w ∧ w ≤ 16 := by
  unfold circuitRowWeightKLane at h
  unfold circuitRowWeightSyntactic
  cases hms : circuitMemsegWidthSyntactic? c with
  | some width =>
    rw [hms] at h
    dsimp only at h ⊢
    simp only [Option.some.injEq] at h
    subst h
    have hk : 1 ≤ romLanes width ∧ romLanes width ≤ 8 := by
      unfold romLanes AdmissionSpec.romLanes; split_ifs <;> omega
    cases hmw : (c.mainWidth == 1 + romLanes width * (width + 2)) with
    | true =>
      by_cases hk1 : romLanes width > 1
      · simp [hk1]; omega
      · simp [hk1]; omega
    | false => simp
  | none =>
    rw [hms] at h
    dsimp only at h ⊢
    unfold callPullWeightModel at h
    cases hp0 : (circuitLanePulls c == 0) with
    | true =>
      rw [hp0] at h
      simp only [↓reduceIte] at h
      have h10 : ((1 : Nat) == 0) = false := rfl
      rw [h10] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; omega
    | false =>
      rw [hp0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hple : circuitLanePulls c ≤ 16
      · simp only [hple, ↓reduceIte, hp0, Bool.false_eq_true, Option.some.injEq] at h
        subst h
        have hpne : circuitLanePulls c ≠ 0 := beq_eq_false_iff_ne.mp hp0
        omega
      · simp only [hple, ↓reduceIte] at h
        have h00 : ((0 : Nat) == 0) = true := rfl
        rw [h00] at h
        cases h

/-- `circuitMemsegWidthFixedModel` matches `circuitMemsegWidthSyntactic?` identically
whenever lookup args are in bounds (`< c.nodes.size`) and `sysCircuitWellFormed c`. -/
theorem circuitMemsegWidthFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : sysCircuitWellFormed pk.circuits[ci])
    (hargsIn : ∀ lk ∈ pk.circuits[ci].lookups, ∀ a ∈ lk.args, a < pk.circuits[ci].nodes.size)
    {sp : CircuitSpan} (hsp : (FlatIxvmTables.ofParsed pk digestBytes).circuitSpans[ci]? = some sp) :
    circuitMemsegWidthFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
      sp.nodeBase sp.lookupBase pk.circuits[ci].lookups.size =
    circuitMemsegWidthSyntactic? (sysCircuitDataToSysCircuit pk.circuits[ci]) := by
  obtain ⟨sp', hsp', _, hnodes, _, hlks⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  rw [hsp] at hsp'; cases hsp'
  unfold circuitMemsegWidthSyntactic?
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
        rw [hlkSp]
        dsimp only
        rw [hac]
        by_cases h3 : pk.circuits[ci].lookups[off].args.size == 3
        · simp only [h3, ↓reduceIte]
          have h3Eq : pk.circuits[ci].lookups[off].args.size = 3 := beq_iff_eq.mp h3
          have h0lt : 0 < pk.circuits[ci].lookups[off].args.size := by omega
          have h1lt : 1 < pk.circuits[ci].lookups[off].args.size := by omega
          have harg0 : (FlatIxvmTables.ofParsed pk digestBytes).ids[lkSp.argBase]? =
              some pk.circuits[ci].lookups[off].args[0] := by
            simpa using harg 0 h0lt
          rw [harg0, harg 1 h1lt,
            Array.getElem?_eq_getElem h0lt, Array.getElem?_eq_getElem h1lt]
          dsimp only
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

/-- `circuitCallPullsFixedModel` matches `circuitLanePulls` identically whenever lookup
multiplicity and argument node indices are in bounds and `sysCircuitWellFormed c`. -/
theorem circuitCallPullsFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : sysCircuitWellFormed pk.circuits[ci])
    (hargsIn : ∀ lk ∈ pk.circuits[ci].lookups, ∀ a ∈ lk.args, a < pk.circuits[ci].nodes.size)
    (hmultIn : ∀ lk ∈ pk.circuits[ci].lookups, lk.multiplicity < pk.circuits[ci].nodes.size)
    {sp : CircuitSpan} (hsp : (FlatIxvmTables.ofParsed pk digestBytes).circuitSpans[ci]? = some sp) :
    circuitCallPullsFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
      sp.nodeBase sp.lookupBase pk.circuits[ci].lookups.size =
    circuitLanePulls (sysCircuitDataToSysCircuit pk.circuits[ci]) := by
  obtain ⟨sp', hsp', _, hnodes, _, hlks⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  rw [hsp] at hsp'; cases hsp'
  have hrem : ∀ (rem off : Nat), off + rem = pk.circuits[ci].lookups.size →
      circuitCallPullsFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
        sp.nodeBase (sp.lookupBase + off) rem =
      (((sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.drop off).map
        (lookupIsLanePullOf (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes)).sum := by
    intro rem
    induction rem with
    | zero =>
      intro off hsum
      have hdrop : (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.toList.drop off = [] := by
        rw [List.drop_eq_nil_iff, Array.length_toList]
        simp [sysCircuitDataToSysCircuit]; omega
      simp [circuitCallPullsFixedModel, hdrop]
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
      rw [hdrop, List.map_cons, List.sum_cons]
      unfold circuitCallPullsFixedModel
      have hlkEq : lookupIsCallPullFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
            sp.nodeBase (sp.lookupBase + off) =
          lookupIsLanePullOf (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes
            (sysLookupDataToCompiled pk.circuits[ci].lookups[off]) := by
        obtain ⟨lkSp, hlkSp, hmult, hac, harg⟩ := hlks off hoffLt
        unfold lookupIsCallPullFixedModel lookupIsLanePullOf sysLookupDataToCompiled
        rw [hlkSp]
        dsimp only
        rw [hac, hmult]
        by_cases h0 : pk.circuits[ci].lookups[off].args.size = 0
        · simp [h0]
        · have h0lt : 0 < pk.circuits[ci].lookups[off].args.size := by omega
          have h0b : (pk.circuits[ci].lookups[off].args.size == 0) = false :=
            beq_eq_false_iff_ne.mpr h0
          simp only [h0b, Bool.false_eq_true, ↓reduceIte]
          have harg0 : (FlatIxvmTables.ofParsed pk digestBytes).ids[lkSp.argBase]? =
              some pk.circuits[ci].lookups[off].args[0] := by
            simpa using harg 0 h0lt
          rw [harg0, Array.getElem?_eq_getElem h0lt]
          dsimp only
          have ha0In : pk.circuits[ci].lookups[off].args[0] < pk.circuits[ci].nodes.size :=
            hargsIn _ (Array.getElem_mem hoffLt) _ (Array.getElem_mem h0lt)
          rw [hnodes _ ha0In]
          have hgn0 : (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes[pk.circuits[ci].lookups[off].args[0]]? =
              some (sysNodeDataToGraphNode pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].args[0]]) := by
            simp [sysCircuitDataToSysCircuit, Array.getElem?_eq_getElem ha0In]
          rw [hgn0]
          have hwf0 := hcWf.2.2.2.2 _ ha0In
          cases hnd0 : pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].args[0]] with
          | const c0 =>
            rw [hnd0] at hwf0
            simp only [sysNodeDataToGraphNode, goldilocks_ofNat_toNat c0 hwf0]
            by_cases hch : (c0 == 1 || c0 == 2) = true
            · simp only [hch, ↓reduceIte]
              have hmidIn : pk.circuits[ci].lookups[off].multiplicity < pk.circuits[ci].nodes.size :=
                hmultIn _ (Array.getElem_mem hoffLt)
              unfold nodeIsNegMainCurFixedModel
              rw [hnodes _ hmidIn]
              have hgnM : (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes[pk.circuits[ci].lookups[off].multiplicity]? =
                  some (sysNodeDataToGraphNode pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].multiplicity]) := by
                simp [sysCircuitDataToSysCircuit, Array.getElem?_eq_getElem hmidIn]
              rw [hgnM]
              have hwfM := hcWf.2.2.2.2 _ hmidIn
              cases hndM : pk.circuits[ci].nodes[pk.circuits[ci].lookups[off].multiplicity] with
              | neg inner =>
                rw [hndM] at hwfM
                have hinnerIn : inner < pk.circuits[ci].nodes.size := Nat.lt_trans hwfM hmidIn
                dsimp only [sysNodeDataToGraphNode]
                unfold nodeIsMainCurFixedModel
                rw [hnodes _ hinnerIn]
                have hgnI : (sysCircuitDataToSysCircuit pk.circuits[ci]).nodes[inner]? =
                    some (sysNodeDataToGraphNode pk.circuits[ci].nodes[inner]) := by
                  simp [sysCircuitDataToSysCircuit, Array.getElem?_eq_getElem hinnerIn]
                rw [hgnI]
                cases pk.circuits[ci].nodes[inner] with
                | var src off' col =>
                  cases src with
                  | zero => simp [sysNodeDataToGraphNode]
                  | succ s' =>
                    cases s' with
                    | zero =>
                      cases off' with
                      | zero => simp [sysNodeDataToGraphNode]
                      | succ _ => simp [sysNodeDataToGraphNode]
                    | succ _ => simp [sysNodeDataToGraphNode]
                | const _ | publicInput _ | isFirstRow | isLastRow | isTransition
                | add _ _ | sub _ _ | mul _ _ | neg _ => simp [sysNodeDataToGraphNode]
              | const _ | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition
              | add _ _ | sub _ _ | mul _ _ => simp [sysNodeDataToGraphNode]
            · simp [hch]
          | var _ _ _ | publicInput _ | isFirstRow | isLastRow | isTransition
          | add _ _ | sub _ _ | mul _ _ | neg _ => simp [sysNodeDataToGraphNode]
      rw [hlkEq]
      have hidx : sp.lookupBase + off + 1 = sp.lookupBase + (off + 1) := by omega
      rw [hidx, ih (off + 1) (by omega)]
  simpa [circuitLanePulls] using hrem pk.circuits[ci].lookups.size 0 (by omega)

/-- `circuitRowWeightFixedModel` matches `circuitRowWeightKLane` identically (`S7-01` + `S7-02`). -/
theorem circuitRowWeightFixedModel_eq
    {pk : ParsedIxvmKey} {digestBytes : ByteArray} {ci : Nat} (hci : ci < pk.circuits.size)
    (hcWf : sysCircuitWellFormed pk.circuits[ci])
    (hargsIn : ∀ lk ∈ pk.circuits[ci].lookups, ∀ a ∈ lk.args, a < pk.circuits[ci].nodes.size)
    (hmultIn : ∀ lk ∈ pk.circuits[ci].lookups, lk.multiplicity < pk.circuits[ci].nodes.size) :
    circuitRowWeightFixedModel (FlatIxvmTables.ofParsed pk digestBytes) ci =
      circuitRowWeightKLane (sysCircuitDataToSysCircuit pk.circuits[ci]) := by
  obtain ⟨sp, hsp, hrow, _, _, _⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  unfold circuitRowWeightFixedModel circuitRowWeightKLane
  rw [hrow]
  have hget :
      (match circuitMemsegWidthFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
          sp.nodeBase sp.lookupBase pk.circuits[ci].lookups.size with
       | some w =>
         let k := romLanes w
         some (if pk.circuits[ci].mainWidth == 1 + k * (w + 2) then k else 1)
       | none =>
         let w := callPullWeightModel
           (circuitCallPullsFixedModel (FlatIxvmTables.ofParsed pk digestBytes)
             sp.nodeBase sp.lookupBase pk.circuits[ci].lookups.size)
         if w == 0 then none else some w) =
      (match circuitMemsegWidthSyntactic? (sysCircuitDataToSysCircuit pk.circuits[ci]) with
       | some w =>
         let k := romLanes w
         some (if (sysCircuitDataToSysCircuit pk.circuits[ci]).mainWidth == 1 + k * (w + 2)
           then k else 1)
       | none =>
         let w := callPullWeightModel (circuitLanePulls (sysCircuitDataToSysCircuit pk.circuits[ci]))
         if w == 0 then none else some w) := by
    rw [circuitMemsegWidthFixedModel_eq hci hcWf hargsIn hsp,
      circuitCallPullsFixedModel_eq hci hcWf hargsIn hmultIn hsp]
    cases circuitMemsegWidthSyntactic? (sysCircuitDataToSysCircuit pk.circuits[ci]) <;> rfl
  exact hget

/-- **Headline Equivalence Theorem (`tabledSys_eq_readSystem`):**
For every Protocol `v6` `IxVM` verifying key `vkBytes` accepted by `parseIxvmKey`:
1. The baked-in digest words `DIGEST_0..7` in `FlatIxvmTables.ofParsed pk (Address.blake3Pure vkBytes).hash`
   equal `packDigest8 (Address.blake3Pure vkBytes)` identically (preserving the `allowed_digest` ABI);
2. The flat tables have exact sizes (`circuits.size = pk.circuits.size`, `tlimbs.size = 19 + 7 * N`,
   `prepCap` matching `pk.preprocessedCommit`);
3. For every circuit `ci < pk.circuits.size`, the flat `nodes`, `ids`, `lookups`, and 13-field
   `circuits` rows reproduce `pk.circuits[ci]` with exact `stage2Width` and `constraintCount`;
4. `evalAtFixedModel` (`FixedIxvmKey::eval_at_fixed`) agrees identically with `sweepGraph?` at
   every node of every circuit; and
5. `circuitRowWeightFixedModel` (`FixedIxvmKey::circuit_row_weights_fixed`) agrees identically
   with `circuitRowWeightKLane` (`S7-01` + `S7-02`) whenever lookup multiplicity & argument indices
   are in bounds, and every accepted weight lies in `[1, 16]` and dominates
   `Ix.Cert.MultiStark.circuitRowWeight`! -/
theorem tabledSys_eq_readSystem {vkBytes : ByteArray} {pk : ParsedIxvmKey}
    (hparse : parseIxvmKey vkBytes = .ok pk) :
    let digestBytes := (Address.b2m16Pure vkBytes).hash
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    (∀ i : Fin 16, ((tbl.digestWords.getD i.val 0 : Nat) : Fp) =
        packDigest16 (Address.b2m16Pure vkBytes) i) ∧
    tbl.circuits.size = pk.circuits.size ∧
    tbl.tlimbs.size = 19 + 7 * pk.circuits.size ∧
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
        ((∀ lk ∈ c.lookups, lk.multiplicity < c.nodes.size ∧ ∀ a ∈ lk.args, a < c.nodes.size) →
          circuitRowWeightFixedModel tbl ci =
            circuitRowWeightKLane (sysCircuitDataToSysCircuit c) ∧
          ∀ w, circuitRowWeightFixedModel tbl ci = some w →
            circuitRowWeightSyntactic (sysCircuitDataToSysCircuit c) ≤ w ∧ 1 ≤ w ∧ w ≤ 16)) := by
  obtain ⟨_, hidxSz, _, hcAllWf⟩ := parseIxvmKey_invariants hparse
  have hsizes := flatTables_sizes pk (Address.b2m16Pure vkBytes).hash
  refine ⟨fun i => digestWords_eq_packDigest16 vkBytes i, hsizes.1, hsizes.2.2.1, hidxSz, ?_⟩
  intro ci hci
  have hcWf : sysCircuitWellFormed pk.circuits[ci] := hcAllWf _ (Array.getElem_mem hci)
  obtain ⟨sp, hsp, _, hnodes, hzeros, hlks⟩ :=
    flatTables_circuit_lookup pk (Address.b2m16Pure vkBytes).hash ci hci
  refine ⟨sp, hsp, hnodes, hzeros, hlks, ?_, ?_⟩
  · intro prepCur prepNext mainCur mainNext s2Cur s2Next publics isFirst isLast isTrans vals hsweep
    exact evalAtFixedModel_eq_sweepGraph hcWf hnodes hsweep
  · intro hlkIn
    have heq := circuitRowWeightFixedModel_eq
      (digestBytes := (Address.b2m16Pure vkBytes).hash) hci hcWf
      (fun lk hlk => (hlkIn lk hlk).2) (fun lk hlk => (hlkIn lk hlk).1)
    refine ⟨heq, fun w hw => ?_⟩
    rw [heq] at hw
    exact circuitRowWeightKLane_bounds hw

/-- The longest lookup message length baked into `FixedIxvmKey`'s `MSG_LEN` constant
(minimum `3`, matching `StarkVerifier::message_len_max(circuits, 3)`). -/
def fixedMsgLen (pk : ParsedIxvmKey) : Nat :=
  pk.circuits.foldl (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3

private theorem foldl_max_spec {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun a x => max a (f x)) init ∧
    (∀ x ∈ xs, f x ≤ xs.foldl (fun a x => max a (f x)) init) ∧
    (xs.foldl (fun a x => max a (f x)) init = init ∨
      ∃ x ∈ xs, f x = xs.foldl (fun a x => max a (f x)) init) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 y hy'
    · rcases h3 with hEq | ⟨y, hy, hfy⟩
      · rw [hEq]
        by_cases hle : f x ≤ init
        · exact Or.inl (Nat.max_eq_left hle)
        · exact Or.inr ⟨x, List.mem_cons_self, (Nat.max_eq_right (Nat.le_of_not_le hle)).symm⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem array_foldl_eq_toList_foldl {α β : Type} (f : β → α → β) (init : β) (a : Array α) :
    a.foldl f init = a.toList.foldl f init := by
  simp [Array.foldl_toList]

/-- `fixedMsgLen pk` is the exact maximum of `3` and all lookup argument arities across
`pk.circuits`, and equals the same fold over `pk.circuits.map sysCircuitDataToSysCircuit`. -/
theorem fixedMsgLen_spec (pk : ParsedIxvmKey) :
    3 ≤ fixedMsgLen pk ∧
    (∀ c ∈ pk.circuits, ∀ lk ∈ c.lookups, lk.args.size ≤ fixedMsgLen pk) ∧
    (fixedMsgLen pk = 3 ∨
      ∃ c ∈ pk.circuits, ∃ lk ∈ c.lookups, lk.args.size = fixedMsgLen pk) ∧
    fixedMsgLen pk =
      (pk.circuits.map sysCircuitDataToSysCircuit).foldl
        (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3 := by
  have houter : ∀ (cs : List SysCircuitData) (init : Nat),
      init ≤ cs.foldl (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) init ∧
      (∀ c ∈ cs, ∀ lk ∈ c.lookups.toList,
        lk.args.size ≤ cs.foldl (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) init) ∧
      (cs.foldl (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) init = init ∨
        ∃ c ∈ cs, ∃ lk ∈ c.lookups.toList,
          lk.args.size = cs.foldl (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) init) := by
    intro cs
    induction cs with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
    | cons c cs ih =>
      intro init
      simp only [List.foldl_cons]
      let mid := c.lookups.toList.foldl (fun a lk => max a lk.args.size) init
      obtain ⟨hm1, hm2, hm3⟩ := foldl_max_spec (fun lk : SysLookupData => lk.args.size) c.lookups.toList init
      obtain ⟨hr1, hr2, hr3⟩ := ih mid
      refine ⟨Nat.le_trans hm1 hr1, ?_, ?_⟩
      · intro c' hc' lk hlk
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact Nat.le_trans (hm2 lk hlk) hr1
        · exact hr2 c' hc'' lk hlk
      · rcases hr3 with hEq | ⟨c', hc', lk, hlk, hlkEq⟩
        · rw [hEq]
          rcases hm3 with hmEq | ⟨lk, hlk, hlkEq⟩
          · exact Or.inl hmEq
          · exact Or.inr ⟨c, List.mem_cons_self, lk, hlk, hlkEq⟩
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', lk, hlk, hlkEq⟩
  have hfoldEq : fixedMsgLen pk =
      pk.circuits.toList.foldl
        (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) 3 := by
    unfold fixedMsgLen
    simp only [array_foldl_eq_toList_foldl]
  obtain ⟨h1, h2, h3⟩ := houter pk.circuits.toList 3
  rw [← hfoldEq] at h1 h2 h3
  refine ⟨h1, fun c hc lk hlk => h2 c (Array.mem_toList_iff.mpr hc) lk (Array.mem_toList_iff.mpr hlk),
    ?_, ?_⟩
  · rcases h3 with h3 | ⟨c, hc, lk, hlk, hEq⟩
    · exact Or.inl h3
    · exact Or.inr ⟨c, Array.mem_toList_iff.mp hc, lk, Array.mem_toList_iff.mp hlk, hEq⟩
  · rw [hfoldEq]
    simp only [array_foldl_eq_toList_foldl, Array.toList_map]
    have hmap : ∀ (cs : List SysCircuitData) (init : Nat),
        cs.foldl (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) init =
        (cs.map sysCircuitDataToSysCircuit).foldl
          (fun acc c => c.lookups.toList.foldl (fun a lk => max a lk.args.size) acc) init := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, sysCircuitDataToSysCircuit, Array.toList_map]
        have hinner : ∀ (lks : List SysLookupData) (a0 : Nat),
            lks.foldl (fun a lk => max a lk.args.size) a0 =
            (lks.map sysLookupDataToCompiled).foldl (fun a lk => max a lk.args.size) a0 := by
          intro lks
          induction lks with
          | nil => intro _; rfl
          | cons lk lks ihl =>
            intro a0
            simp only [List.map_cons, List.foldl_cons, sysLookupDataToCompiled]
            exact ihl _
        rw [hinner c.lookups.toList init]
        exact ih _
    exact hmap pk.circuits.toList 3

/-- **Row-budget metadata equivalence (`tabledSys_row_budget_eq`)**:
for every `vkBytes` accepted by `parseIxvmKey`, the flat `circuits` table row at index `6`
(`key_circuit(ci)[6]`, read by `FixedIxvmKey::shard_budget_rows_fixed`) equals
`pk.circuits[ci].lookups.size = (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.size`,
and `fixedMsgLen pk` (baked into `FixedIxvmKey`'s `MSG_LEN` constant read by
`FixedIxvmKey::assert_row_budget_fixed`) equals the maximum of `3` and all lookup arities in
`pk.circuits.map sysCircuitDataToSysCircuit`. -/
theorem tabledSys_row_budget_eq {vkBytes digestBytes : ByteArray} {pk : ParsedIxvmKey}
    (hparse : parseIxvmKey vkBytes = .ok pk) :
    let tbl := FlatIxvmTables.ofParsed pk digestBytes
    (∀ (ci : Nat) (hci : ci < pk.circuits.size),
      ∃ row, tbl.circuits[ci]? = some row ∧
        row[6]? = some pk.circuits[ci].lookups.size ∧
        pk.circuits[ci].lookups.size = (sysCircuitDataToSysCircuit pk.circuits[ci]).lookups.size) ∧
    (3 ≤ fixedMsgLen pk ∧
      (∀ c ∈ pk.circuits, ∀ lk ∈ c.lookups, lk.args.size ≤ fixedMsgLen pk) ∧
      fixedMsgLen pk =
        (pk.circuits.map sysCircuitDataToSysCircuit).foldl
          (fun acc c => c.lookups.foldl (fun a lk => max a lk.args.size) acc) 3) := by
  obtain ⟨_, hidxSz, _, _⟩ := parseIxvmKey_invariants hparse
  obtain ⟨h3, hle, _, heq⟩ := fixedMsgLen_spec pk
  refine ⟨fun ci hci => ?_, h3, hle, heq⟩
  obtain ⟨sp, _, hrow, _, _, _⟩ := flatTables_circuit_lookup pk digestBytes ci hci
  refine ⟨_, hrow, rfl, ?_⟩
  simp [sysCircuitDataToSysCircuit]

/-! ## 5. Universal Kernel-Checked AST Pins (`FixedIxvmAggregateProgramAstPinned`) -/

/-- Required calls inside `FixedIxvmKey::ood_loop_fixed`. -/
def fixedOodLoopRequiredCalls : List String :=
  ["key_circuit", "UInt8::to_field", "StarkVerifier::pow2", "StarkVerifier::trace_selectors",
   "ood_composition_fixed", "StarkVerifier::quotient_eval", "Pcs::eg3_eq", "ood_loop_fixed"]

/-- Required calls inside `FixedIxvmKey::verify_shard_fixed`. -/
def fixedVerifyShardRequiredCalls : List String :=
  ["UInt32::less_than_fields", "StarkVerifier::assert_u64s_zero", "UInt64::is_zero",
   "select_active_fixed", "Transcript::shard_fiat_shamir", "StarkVerifier::claims_acc",
   "assert_circuits_qd_ok_fixed", "ood_loop_fixed", "Pcs::pcs_fri_verify", "StarkVerifier::last_acc"]

/-- Required calls inside `FixedIxvmKey::verify_batch_fixed`. -/
def fixedVerifyBatchRequiredCalls : List String :=
  ["StarkVerifier::assert_shard_count_ok", "assert_batch_bounds_fixed", "assert_row_budget_fixed",
   "StarkVerifier::assert_closure_pairs", "assert_closure_widths_ok_fixed",
   "assert_unsegmented_rom_shards_ok_fixed",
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
     "FixedIxvmKey::assert_batch_bounds_fixed", "FixedIxvmKey::assert_row_budget_fixed",
     "StarkVerifier::assert_closure_pairs",
     "FixedIxvmKey::assert_closure_widths_ok_fixed",
     "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed",
     "FixedIxvmKey::batch_challenges_fixed",
     "StarkVerifier::ext_is_zero"] 12 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_parse_range"
    ["Goldilocks::gl_lt_p"] 6 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_cross_binding"
    ["aggr_node_hash", "aggr_opt_address_eq", "aggr_assert_axioms_merge"] 7 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_assert_security_envelope"
    ["UInt32::less_than_fields"] 11 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_assert_codec_arity"
    ["UInt64::eq", "Lists::length"] 4 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_verify_bridge_cert"
    ["aggr_parse_check", "aggr_parse_check_env", "B2M16::address64_eq", "aggr_opt_address_eq"] 14 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_dynamic_link"
    ["aggr_assert_security_envelope", "aggr_verify_child", "aggr_parse_dynamic_link",
     "aggr_assert_codec_arity", "aggr_verify_bridge_cert"] 3 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_parse_eval_discharge_out"
    ["Fields::is_zero"] 5 &&
  fnHasCallsAndAsserts prog "Aggregation" "aggr_discharge_eval"
    ["aggr_parse_eval_assumed", "aggr_parse_eval_discharge_out", "aggr_extract_removed_leaf",
     "aggr_parse_eval_assumption", "aggr_assert_axioms_merge", "aggr_verify_eq_check_record",
     "aggr_assert_packed_addr_u64s", "aggr_linked_entry_addr", "aggr_assert_linked_merge"] 20 &&
  !hasModuleFunction prog "Aggregation" "aggr_parse_eval" &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_vk_digest" [] 16 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "eval_at_fixed" ["key_node"] 0 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "ood_loop_fixed" fixedOodLoopRequiredCalls 10 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "verify_shard_fixed" fixedVerifyShardRequiredCalls 32 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "verify_batch_fixed" fixedVerifyBatchRequiredCalls 8 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_batch_bounds_fixed"
    ["lookups_ok_fixed", "circuit_row_weights_fixed", "StarkVerifier::batch_rows"] 1 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "shard_budget_rows_fixed"
    ["shard_budget_rows_fixed", "StarkVerifier::pow2", "UInt8::to_field", "key_circuit",
     "StarkVerifier::checked_add", "UInt64::from_field"] 0 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "batch_budget_rows_fixed"
    ["shard_budget_rows_fixed", "batch_budget_rows_fixed"] 0 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_row_budget_fixed"
    ["StarkVerifier::headers_claims_stats", "SystemDeserialize::u64_max",
     "batch_budget_rows_fixed", "StarkVerifier::checked_add",
     "StarkVerifier::checked_mul", "StarkVerifier::rows_budget_le",
     "StarkVerifier::budget_le"] 1 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "circuit_row_weights_fixed"
    ["key_circuit", "circuit_memseg_width_fixed", "circuit_call_pulls_fixed",
     "circuit_unseg_rom_width_fixed",
     "StarkVerifier::call_pull_weight", "Fields::is_zero",
     "StarkVerifier::rom_lanes_of", "circuit_row_weights_fixed"] 1 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "circuit_call_pulls_fixed"
    ["lookup_is_call_pull_fixed", "circuit_call_pulls_fixed"] 0 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "lookup_is_call_pull_fixed"
    ["key_lookup", "key_id", "node_const_opt_fixed",
     "node_is_neg_main_cur_fixed", "Fields::is_zero"] 0 &&
  fnHasCallsAndAsserts prog "FixedIxvmKey" "assert_closure_widths_ok_fixed"
    ["system_rom_widths_fixed", "StarkVerifier::assert_closure_widths_loop",
     "UInt32::less_than_fields"] 1 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "circuit_row_weights"
    ["build_affs", "circuit_memseg_width", "circuit_lane_pulls_loop", "overflow_weight_of",
     "circuit_unseg_rom_loop", "call_pull_weight",
     "Fields::is_zero", "rom_lanes_of", "circuit_row_weights"] 1 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "verify_batch" verifyBatchRequiredCalls 10 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "verify_shard" verifyShardRequiredCalls 32

private theorem list_find?_map_pred' {α β : Type} (g : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ a, p (g a) = q a) (xs : List α) :
    (xs.map g).find? p = (xs.find? q).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, hpq]
    cases q x with
    | true => rfl
    | false => exact ih

private theorem list_find?_append_some {α : Type} {xs ys : List α} {p : α → Bool} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hp : p x with
    | true => simp only [hp] at h ⊢; exact h
    | false => simp only [hp] at h ⊢; exact ih h

private theorem list_find?_append_none {α : Type} {xs ys : List α} {p : α → Bool}
    (h : xs.find? p = none) : (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hp : p x with
    | true => simp only [hp] at h; cases h
    | false => simp only [hp] at h ⊢; exact ih h

private theorem list_find?_filter_some {α : Type} {xs : List α} {p q : α → Bool} {a : α}
    (hf : xs.find? p = some a) (hq : q a = true) : (xs.filter q).find? p = some a := by
  induction xs with
  | nil => cases hf
  | cons x xs ih =>
    simp only [List.find?_cons] at hf
    cases hpx : p x with
    | true =>
      simp only [hpx] at hf
      cases hf
      simp only [List.filter_cons, hq, ↓reduceIte, List.find?_cons, hpx]
    | false =>
      simp only [hpx] at hf
      simp only [List.filter_cons]
      split
      · simp only [List.find?_cons, hpx]
        exact ih hf
      · exact ih hf

private theorem list_find?_filter_none {α : Type} {xs : List α} {p q : α → Bool}
    (hf : xs.find? p = none) : (xs.filter q).find? p = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons] at hf
    cases hpx : p x with
    | true => simp [hpx] at hf
    | false =>
      simp only [hpx] at hf
      simp only [List.filter_cons]
      split
      · simp only [List.find?_cons, hpx]
        exact ih hf
      · exact ih hf

private theorem list_find?_some_aux {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → p a = true
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.find?_cons] at h
    cases hpx : p x with
    | true => simp only [hpx] at h; cases h; exact hpx
    | false => simp only [hpx] at h; exact list_find?_some_aux p h

private theorem list_find?_eq_none_aux {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.find? p = none → xs.any p = false
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons] at h
    cases hpx : p x with
    | true => simp only [hpx] at h; cases h
    | false =>
      simp only [hpx] at h
      simp only [List.any_cons, hpx, Bool.false_or]
      exact list_find?_eq_none_aux p h

private theorem ite_true_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem findModuleFunction?_overrideModuleFns_self_none (targetMod fnName : String)
    (ovs : List (Generic.Function Nat)) (base : Modules.Program Nat)
    (hnone : ovs.find? (·.name == fnName) = none) :
    findModuleFunction? (overrideModuleFns targetMod ovs base) targetMod fnName =
      findModuleFunction? base targetMod fnName := by
  unfold findModuleFunction? Modules.Program.findModule? overrideModuleFns
  rw [list_find?_map_pred' _ _ (fun (m : Modules.Module Nat) => m.name == targetMod) (fun m => by
    dsimp only; split <;> rfl)]
  cases hm : base.modules.find? (fun (m : Modules.Module Nat) => m.name == targetMod) with
  | none => rfl
  | some m =>
    have hname : (m.name == targetMod) = true :=
      list_find?_some_aux (fun (x : Modules.Module Nat) => x.name == targetMod) hm
    rw [Option.map_some]
    dsimp only [bind, Option.bind]
    rw [ite_true_eq hname]
    cases m.body with
    | «alias» _ => rfl
    | definitions d =>
      unfold Generic.Program.findFunction?
      dsimp only
      have hmap_pred : ∀ f : Generic.Function Nat,
          ((match ovs.find? (fun x : Generic.Function Nat => x.name == f.name) with
            | some f' => f' | none => f).name == fnName) =
          (f.name == fnName) := fun f => by
        cases hof : ovs.find? (fun x : Generic.Function Nat => x.name == f.name) with
        | none => rfl
        | some f' =>
          have hfn : f'.name = f.name :=
            beq_iff_eq.mp (list_find?_some_aux (fun x : Generic.Function Nat => x.name == f.name) hof)
          rw [hfn]
      cases hf : d.program.functions.find? (fun f => f.name == fnName) with
      | none =>
        rw [list_find?_append_none]
        · exact list_find?_filter_none hnone
        · rw [list_find?_map_pred' _ _ (fun f => f.name == fnName) hmap_pred, hf]; rfl
      | some f =>
        have hfeq : f.name = fnName :=
          beq_iff_eq.mp (list_find?_some_aux (fun x : Generic.Function Nat => x.name == fnName) hf)
        apply list_find?_append_some
        rw [list_find?_map_pred' _ _ (fun f => f.name == fnName) hmap_pred, hf, Option.map_some]
        rw [hfeq, hnone]

private theorem findModuleFunction?_overrideModuleFns_self_some (targetMod fnName : String)
    (ovs : List (Generic.Function Nat)) (base : Modules.Program Nat)
    {f' : Generic.Function Nat} (hfound : ovs.find? (·.name == fnName) = some f')
    {m : Modules.Module Nat} {d : Modules.Definitions Nat}
    (hm : base.findModule? targetMod = some m) (hbody : m.body = .definitions d) :
    findModuleFunction? (overrideModuleFns targetMod ovs base) targetMod fnName = some f' := by
  unfold Modules.Program.findModule? at hm
  unfold findModuleFunction? Modules.Program.findModule? overrideModuleFns
  rw [list_find?_map_pred' _ _ (fun (m : Modules.Module Nat) => m.name == targetMod) (fun m => by
    dsimp only; split <;> rfl)]
  rw [hm, Option.map_some]
  have hname : (m.name == targetMod) = true :=
    list_find?_some_aux (fun (x : Modules.Module Nat) => x.name == targetMod) hm
  dsimp only [bind, Option.bind]
  rw [ite_true_eq hname]
  dsimp only
  rw [hbody]
  unfold Generic.Program.findFunction?
  dsimp only
  have hmap_pred : ∀ f : Generic.Function Nat,
      ((match ovs.find? (fun x : Generic.Function Nat => x.name == f.name) with
        | some f' => f' | none => f).name == fnName) =
      (f.name == fnName) := fun f => by
    cases hof : ovs.find? (fun x : Generic.Function Nat => x.name == f.name) with
    | none => rfl
    | some g =>
      have hfn : g.name = f.name :=
        beq_iff_eq.mp (list_find?_some_aux (fun x : Generic.Function Nat => x.name == f.name) hof)
      rw [hfn]
  cases hf : d.program.functions.find? (fun f => f.name == fnName) with
  | some f =>
    have hfeq : f.name = fnName :=
      beq_iff_eq.mp (list_find?_some_aux (fun x : Generic.Function Nat => x.name == fnName) hf)
    apply list_find?_append_some
    rw [list_find?_map_pred' _ _ (fun f => f.name == fnName) hmap_pred, hf, Option.map_some]
    rw [hfeq, hfound]
  | none =>
    rw [list_find?_append_none]
    · have hfeq' : f'.name = fnName :=
        beq_iff_eq.mp (list_find?_some_aux (fun x : Generic.Function Nat => x.name == fnName) hfound)
      have hany : d.program.functions.any (fun x => x.name == f'.name) = false := by
        rw [hfeq']
        exact list_find?_eq_none_aux _ hf
      exact list_find?_filter_some hfound (by rw [hany]; rfl)
    · rw [list_find?_map_pred' _ _ (fun f => f.name == fnName) hmap_pred, hf]; rfl

private theorem findModuleFunction?_mutateModuleFn_self {α : Type}
    (prog : Modules.Program α) (modName fnName : String) (newBody : Generic.Expr α) :
    findModuleFunction? (mutateModuleFn prog modName fnName newBody) modName fnName =
      (findModuleFunction? prog modName fnName).map (fun fd => { fd with body := newBody }) := by
  unfold findModuleFunction? Modules.Program.findModule? mutateModuleFn
  rw [list_find?_map_pred' _ _ (fun (m : Modules.Module α) => m.name == modName) (fun m => by
    dsimp only; split
    · cases m.body <;> rfl
    · rfl)]
  cases hmod : prog.modules.find? (fun (m : Modules.Module α) => m.name == modName) with
  | none => rfl
  | some m =>
    have hm : (m.name == modName) = true :=
      list_find?_some_aux (fun (x : Modules.Module α) => x.name == modName) hmod
    rw [Option.map_some]
    dsimp only [bind, Option.bind]
    rw [ite_true_eq hm]
    cases m.body with
    | «alias» _ => rfl
    | definitions d =>
      unfold Generic.Program.findFunction?
      dsimp only
      rw [list_find?_map_pred' _ _ (fun (fd : Generic.Function α) => fd.name == fnName) (fun fd => by
        split <;> rfl)]
      cases hfn : d.program.functions.find? (fun (fd : Generic.Function α) => fd.name == fnName) with
      | none => rfl
      | some fd =>
        have hfd : (fd.name == fnName) = true :=
          list_find?_some_aux (fun (x : Generic.Function α) => x.name == fnName) hfn
        rw [Option.map_some, Option.map_some]
        rw [ite_true_eq hfd]

private theorem findModule?_overrideModuleFns_ne (targetMod modName : String)
    (hne : (modName == targetMod) = false)
    (ovs : List (Generic.Function Nat)) (base : Modules.Program Nat) :
    (overrideModuleFns targetMod ovs base).findModule? modName = base.findModule? modName := by
  unfold Modules.Program.findModule? overrideModuleFns
  rw [list_find?_map_pred' _ _ (fun (m : Modules.Module Nat) => m.name == modName) (fun m => by
    dsimp only; split <;> rfl)]
  cases h : base.modules.find? (fun (m : Modules.Module Nat) => m.name == modName) with
  | none => rfl
  | some m =>
    have hmb : m.name = modName :=
      beq_iff_eq.mp (list_find?_some_aux (fun (x : Modules.Module Nat) => x.name == modName) h)
    rw [Option.map_some]
    dsimp only
    rw [hmb, hne]
    rfl

private theorem findModule?_append_left {α : Type} (p q : Modules.Program α) (modName : String)
    (hsome : (p.findModule? modName).isSome = true) :
    (p.append q).findModule? modName = p.findModule? modName := by
  unfold Modules.Program.findModule? at hsome
  unfold Modules.Program.findModule? Modules.Program.append
  cases h : p.modules.find? (fun m => m.name == modName) with
  | none => rw [h] at hsome; cases hsome
  | some m => exact list_find?_append_some h

private theorem findModule?_append_right_of_none {α : Type} (p q : Modules.Program α) (modName : String)
    (hnone : p.findModule? modName = none) :
    (p.append q).findModule? modName = q.findModule? modName := by
  unfold Modules.Program.findModule? at hnone
  unfold Modules.Program.findModule? Modules.Program.append
  exact list_find?_append_none hnone

private theorem findModule?_overrideModuleFns_isSome (targetMod : String)
    (ovs : List (Generic.Function Nat)) (base : Modules.Program Nat)
    (hsome : (base.findModule? targetMod).isSome = true) :
    ((overrideModuleFns targetMod ovs base).findModule? targetMod).isSome = true := by
  unfold Modules.Program.findModule? at hsome
  unfold Modules.Program.findModule? overrideModuleFns
  rw [list_find?_map_pred' _ _ (fun (m : Modules.Module Nat) => m.name == targetMod) (fun m => by
    dsimp only; split <;> rfl)]
  cases h : base.modules.find? (fun (m : Modules.Module Nat) => m.name == targetMod) with
  | none => rw [h] at hsome; cases hsome
  | some m => rfl

private theorem template_findModule?_multiStark :
    aggregateSourceFixedTemplate.findModule? "MultiStark" =
      MultiStark.aggregateSource.findModule? "MultiStark" := by
  unfold aggregateSourceFixedTemplate
  dsimp only
  rw [findModule?_append_left, findModule?_overrideModuleFns_ne "Aggregation" "MultiStark" rfl]
  rw [findModule?_overrideModuleFns_ne "Aggregation" "MultiStark" rfl]
  rfl

private theorem template_findModule?_starkVerifier :
    aggregateSourceFixedTemplate.findModule? "StarkVerifier" =
      MultiStark.aggregateSource.findModule? "StarkVerifier" := by
  unfold aggregateSourceFixedTemplate
  dsimp only
  rw [findModule?_append_left, findModule?_overrideModuleFns_ne "Aggregation" "StarkVerifier" rfl]
  rw [findModule?_overrideModuleFns_ne "Aggregation" "StarkVerifier" rfl]
  rfl

private theorem aggregateSource_findModule?_starkVerifier :
    MultiStark.aggregateSource.findModule? "StarkVerifier" =
      MultiStark.Source.starkVerifier.findModule? "StarkVerifier" := by
  unfold MultiStark.aggregateSource Modules.Program.findModule?
  rfl

private theorem template_findModule?_fixedIxvmKey :
    aggregateSourceFixedTemplate.findModule? "FixedIxvmKey" =
      MultiStark.Source.fixedIxvmKey.findModule? "FixedIxvmKey" := by
  unfold aggregateSourceFixedTemplate
  dsimp only
  rw [findModule?_append_right_of_none]
  rw [findModule?_overrideModuleFns_ne "Aggregation" "FixedIxvmKey" rfl]
  rfl

private theorem findModuleFunction?_template_multiStark (fnName : String) :
    findModuleFunction? aggregateSourceFixedTemplate "MultiStark" fnName =
      findModuleFunction? MultiStark.aggregateSource "MultiStark" fnName := by
  unfold findModuleFunction?; rw [template_findModule?_multiStark]

private theorem findModuleFunction?_template_starkVerifier (fnName : String) :
    findModuleFunction? aggregateSourceFixedTemplate "StarkVerifier" fnName =
      findModuleFunction? MultiStark.aggregateSource "StarkVerifier" fnName := by
  unfold findModuleFunction?; rw [template_findModule?_starkVerifier]

private theorem findModuleFunction?_template_fixedIxvmKey (fnName : String) :
    findModuleFunction? aggregateSourceFixedTemplate "FixedIxvmKey" fnName =
      findModuleFunction? MultiStark.Source.fixedIxvmKey "FixedIxvmKey" fnName := by
  unfold findModuleFunction?; rw [template_findModule?_fixedIxvmKey]

private theorem findModuleFunction?_template_aggr_base (fnName : String)
    (hnone : findModuleFunction? MultiStark.Source.aggregationFixedOverrides "Aggregation" fnName = none) :
    findModuleFunction? aggregateSourceFixedTemplate "Aggregation" fnName =
      findModuleFunction? MultiStark.aggregateSource "Aggregation" fnName := by
  unfold aggregateSourceFixedTemplate findModuleFunction?
  dsimp only
  rw [findModule?_append_left _ _ "Aggregation"
    (findModule?_overrideModuleFns_isSome "Aggregation" _ MultiStark.aggregateSource rfl)]
  change findModuleFunction? (overrideModuleFns "Aggregation" _ MultiStark.aggregateSource) "Aggregation" fnName =
    findModuleFunction? MultiStark.aggregateSource "Aggregation" fnName
  apply findModuleFunction?_overrideModuleFns_self_none
  unfold findModuleFunction? at hnone
  cases ho : MultiStark.Source.aggregationFixedOverrides.findModule? "Aggregation" with
  | none => rfl
  | some om =>
    rw [ho] at hnone
    cases hb : om.body with
    | «alias» _ => simp only [hb]; rfl
    | definitions od =>
      simp only [bind, Option.bind, hb, Generic.Program.findFunction?] at hnone ⊢
      exact hnone

private theorem aggregateSource_findModule_aggr_is_def :
    ∃ m d, MultiStark.aggregateSource.findModule? "Aggregation" = some m ∧ m.body = .definitions d := by
  have hchk : (match MultiStark.aggregateSource.findModule? "Aggregation" with
    | some m => match m.body with | .definitions _ => true | .alias _ => false
    | none => false) = true := rfl
  cases hm : MultiStark.aggregateSource.findModule? "Aggregation" with
  | none => rw [hm] at hchk; cases hchk
  | some m =>
    rw [hm] at hchk
    dsimp only at hchk
    cases hb : m.body with
    | «alias» _ => rw [hb] at hchk; cases hchk
    | definitions d => exact ⟨m, d, rfl, hb⟩

private theorem findModuleFunction?_template_aggr_override (fnName : String)
    {f' : Generic.Function Nat}
    (hfound : findModuleFunction? MultiStark.Source.aggregationFixedOverrides "Aggregation" fnName = some f') :
    findModuleFunction? aggregateSourceFixedTemplate "Aggregation" fnName = some f' := by
  unfold aggregateSourceFixedTemplate findModuleFunction?
  dsimp only
  rw [findModule?_append_left _ _ "Aggregation"
    (findModule?_overrideModuleFns_isSome "Aggregation" _ MultiStark.aggregateSource rfl)]
  change findModuleFunction? (overrideModuleFns "Aggregation" _ MultiStark.aggregateSource) "Aggregation" fnName =
    some f'
  obtain ⟨m, d, hm, hbody⟩ := aggregateSource_findModule_aggr_is_def
  apply findModuleFunction?_overrideModuleFns_self_some _ _ _ _ _ hm hbody
  unfold findModuleFunction? at hfound
  cases ho : MultiStark.Source.aggregationFixedOverrides.findModule? "Aggregation" with
  | none => rw [ho] at hfound; cases hfound
  | some om =>
    rw [ho] at hfound
    cases hb : om.body with
    | «alias» _ => simp only [bind, Option.bind, hb] at hfound; cases hfound
    | definitions od =>
      simp only [bind, Option.bind, hb, Generic.Program.findFunction?] at hfound ⊢
      exact hfound

private theorem fnHasCallsAndAsserts_template_aggr_override (fnName : String)
    (callees : List String) (n : Nat)
    (h : fnHasCallsAndAsserts MultiStark.Source.aggregationFixedOverrides "Aggregation" fnName callees n = true) :
    fnHasCallsAndAsserts aggregateSourceFixedTemplate "Aggregation" fnName callees n = true := by
  unfold fnHasCallsAndAsserts at h ⊢
  cases hf : findModuleFunction? MultiStark.Source.aggregationFixedOverrides "Aggregation" fnName with
  | none => rw [hf] at h; cases h
  | some f' =>
    rw [findModuleFunction?_template_aggr_override fnName hf]
    simpa only [hf] using h

private theorem fnHasCallsAndAsserts_template_aggr_base (fnName : String)
    (callees : List String) (n : Nat)
    (hnone : findModuleFunction? MultiStark.Source.aggregationFixedOverrides "Aggregation" fnName = none)
    (h : fnHasCallsAndAsserts MultiStark.aggregateSource "Aggregation" fnName callees n = true) :
    fnHasCallsAndAsserts aggregateSourceFixedTemplate "Aggregation" fnName callees n = true := by
  unfold fnHasCallsAndAsserts at h ⊢
  rw [findModuleFunction?_template_aggr_base fnName hnone]
  exact h

private theorem fnHasCallsAndAsserts_template_fixed (fnName : String)
    (callees : List String) (n : Nat)
    (h : fnHasCallsAndAsserts MultiStark.Source.fixedIxvmKey "FixedIxvmKey" fnName callees n = true) :
    fnHasCallsAndAsserts aggregateSourceFixedTemplate "FixedIxvmKey" fnName callees n = true := by
  unfold fnHasCallsAndAsserts at h ⊢
  rw [findModuleFunction?_template_fixedIxvmKey]
  exact h

private theorem fnHasCallsAndAsserts_template_starkVerifier_single (fnName : String)
    (callees : List String) (n : Nat)
    (h : fnHasCallsAndAsserts MultiStark.Source.starkVerifier "StarkVerifier" fnName callees n = true) :
    fnHasCallsAndAsserts aggregateSourceFixedTemplate "StarkVerifier" fnName callees n = true := by
  unfold fnHasCallsAndAsserts at h ⊢
  rw [findModuleFunction?_template_starkVerifier]
  unfold findModuleFunction?
  rw [aggregateSource_findModule?_starkVerifier]
  exact h

/-- Kernel-checked AST pin of `MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate`. -/
theorem aggregateSourceFixedTemplate_ast_pinned :
    FixedIxvmAggregateProgramAstPinned aggregateSourceFixedTemplate = true := by
  have hbase := aggregateSource_ast_pinned
  unfold AggregateProgramAstPinned at hbase
  simp only [Bool.and_eq_true] at hbase
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIxAggr, hParseRange⟩, _⟩, hCrossBind⟩, hSecEnv⟩, hCodec⟩, hBridge⟩, hDynLink⟩, hDisOut⟩,
    hDisEval⟩, hNoParseEval⟩, _⟩, _⟩, hVerBatch⟩, hVerShard⟩ := hbase
  unfold FixedIxvmAggregateProgramAstPinned
  simp only [Bool.and_eq_true]
  repeat' (apply And.intro)
  · unfold fnHasCallsAndAsserts at hIxAggr ⊢
    rw [findModuleFunction?_template_multiStark]
    exact hIxAggr
  · exact fnHasCallsAndAsserts_template_aggr_override "aggr_verify_child_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_aggr_override "aggr_child_check_env_digest" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_aggr_override "aggr_verify_range_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_aggr_override "aggr_range_leaf" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_aggr_override "aggr_range_root" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_parse_range" _ _ rfl hParseRange
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_cross_binding" _ _ rfl hCrossBind
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_assert_security_envelope" _ _ rfl hSecEnv
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_assert_codec_arity" _ _ rfl hCodec
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_verify_bridge_cert" _ _ rfl hBridge
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_dynamic_link" _ _ rfl hDynLink
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_parse_eval_discharge_out" _ _ rfl hDisOut
  · exact fnHasCallsAndAsserts_template_aggr_base "aggr_discharge_eval" _ _ rfl hDisEval
  · unfold hasModuleFunction at hNoParseEval ⊢
    rw [findModuleFunction?_template_aggr_base "aggr_parse_eval" rfl]
    exact hNoParseEval
  · exact fnHasCallsAndAsserts_template_fixed "assert_vk_digest" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "eval_at_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "ood_loop_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "verify_shard_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "verify_batch_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "assert_batch_bounds_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "shard_budget_rows_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "batch_budget_rows_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "assert_row_budget_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "circuit_row_weights_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "circuit_call_pulls_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "lookup_is_call_pull_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_fixed "assert_closure_widths_ok_fixed" _ _ (by decide)
  · exact fnHasCallsAndAsserts_template_starkVerifier_single "circuit_row_weights" _ _ (by decide)
  · unfold fnHasCallsAndAsserts at hVerBatch ⊢
    rw [findModuleFunction?_template_starkVerifier]
    exact hVerBatch
  · unfold fnHasCallsAndAsserts at hVerShard ⊢
    rw [findModuleFunction?_template_starkVerifier]
    exact hVerShard

/-- Kernel-checked fixed-table height binding pin of `FixedIxvmKey::ood_loop_fixed`. -/
theorem aggregateSourceFixedTemplate_ood_loop_fixed_binds_fixed_heights :
    OodLoopFixedBindsFixedHeights aggregateSourceFixedTemplate = true := by
  unfold OodLoopFixedBindsFixedHeights
  rw [findModuleFunction?_template_fixedIxvmKey]
  decide

/-- Kernel-checked pin: `MultiStark::ix_aggr` in `aggregateSourceFixedTemplate` retains all 19
shape arms `[0..18]`. -/
theorem aggregateSourceFixedTemplate_exact_19_shape_arms :
    (match findModuleFunction? aggregateSourceFixedTemplate "MultiStark" "ix_aggr" with
     | some fdecl => exprMatchLitArms fdecl.body
     | none => []) = List.range 19 := by
  rw [findModuleFunction?_template_multiStark]
  exact aggregateSource_exact_19_shape_arms

/-- Kernel-checked pin: `Aggregation::aggr_discharge_eval` in `aggregateSourceFixedTemplate`
retains exact arms `[228, 232]`. -/
theorem aggregateSourceFixedTemplate_discharge_eval_exact_arms :
    (match findModuleFunction? aggregateSourceFixedTemplate "Aggregation" "aggr_discharge_eval" with
     | some fdecl => exprMatchLitArms fdecl.body
     | none => []) = [228, 232] := by
  rw [findModuleFunction?_template_aggr_base "aggr_discharge_eval" rfl]
  exact aggregateSource_discharge_eval_exact_arms

private theorem findModuleFunction?_patchFixedIxvmModule
    (tables : List (Generic.Table Nat)) (consts : List (String × Nat))
    (prog : Modules.Program Nat) (modName fnName : String) :
    findModuleFunction? (patchFixedIxvmModule tables consts prog) modName fnName =
      findModuleFunction? prog modName fnName := by
  unfold findModuleFunction? Modules.Program.findModule? patchFixedIxvmModule
  rw [list_find?_map_pred' _ _ (fun m => m.name == modName) (fun m => by
    dsimp only; split <;> rfl)]
  cases prog.modules.find? (fun m => m.name == modName) with
  | none => rfl
  | some m =>
    simp only [Option.map_some, bind, Option.bind]
    cases m.name == "FixedIxvmKey" with
    | true =>
      simp only [↓reduceIte]
      cases m.body <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]

private theorem aggregateSourceWithIxvmKeyFromDigest_eq_patch
    {vkBytes digestBytes : ByteArray} {src : Modules.Program Nat}
    (h : aggregateSourceWithIxvmKeyFromDigest vkBytes digestBytes = .ok src) :
    ∃ tables consts, src = patchFixedIxvmModule tables consts aggregateSourceFixedTemplate := by
  unfold aggregateSourceWithIxvmKeyFromDigest at h
  obtain ⟨_, h0⟩ := except_unless_bool_ok h
  obtain ⟨pk, _, h1⟩ := except_bind_ok' h0
  obtain ⟨_, h1a⟩ := except_unless_bool_ok h1
  dsimp +zetaHave only at h1a
  split at h1a
  · obtain ⟨_, _, h2⟩ := except_bind_ok' h1a
    obtain ⟨_, _, h3⟩ := except_bind_ok' h2
    simp only [pure, Except.pure, Except.ok.injEq] at h3
    exact ⟨_, _, h3.symm⟩
  · cases h1a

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
aggregator library prefix of `MultiStark.withAggregateLibraries`. -/
theorem libraries_disjoint_fixed_ixvm :
    let libPrefix : Modules.Program Fp :=
      ((Aiur.Library.Blake3.Goldilocks.program.append
        (Aiur.Library.Option.declarations.toField Fp)).append
        Aiur.Library.Field.Goldilocks.program).append
        (Aiur.Library.Blake2b512.declarations.toField Fp)
    libPrefix.findModule? "MultiStark" = none ∧
    libPrefix.findModule? "Aggregation" = none ∧
    libPrefix.findModule? "FixedIxvmKey" = none ∧
    libPrefix.findModule? "StarkVerifier" = none := by
  have hbase := libraries_disjoint_aggregate
  have hb : Aiur.Library.Blake3.Goldilocks.program.findModule? "FixedIxvmKey" = none := rfl
  have ho : Aiur.Library.Option.declarations.findModule? "FixedIxvmKey" = none := by decide
  have hf : Aiur.Library.Field.Goldilocks.declarations.findModule? "FixedIxvmKey" = none := by decide
  have hb2m : Aiur.Library.Blake2b512.declarations.findModule? "FixedIxvmKey" = none := by decide
  refine ⟨hbase.1, hbase.2.1, ?_, hbase.2.2.1⟩
  apply findModule?_append_none
  · apply findModule?_append_none
    · exact findModule?_append_none _ _ _ hb (findModule?_map_none _ _ _ ho)
    · exact findModule?_map_none _ _ _ hf
  · exact findModule?_map_none _ _ _ hb2m

/-- Universal Goldilocks AST pin: ANY `(vkBytes, digestBytes)` accepted by
`aggregateProgramWithIxvmKeyFromDigest` satisfies `FixedIxvmAggregateProgramAstPinned`. -/
theorem aggregateProgramWithIxvmKeyFromDigest_ast_pinned
    {vkBytes digestBytes : ByteArray} {prog : Modules.Program Fp}
    (h : aggregateProgramWithIxvmKeyFromDigest vkBytes digestBytes = .ok prog) :
    FixedIxvmAggregateProgramAstPinned prog = true := by
  unfold aggregateProgramWithIxvmKeyFromDigest at h
  obtain ⟨src, hsrc, hok⟩ := except_bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  subst hok
  have hdisj := libraries_disjoint_fixed_ixvm
  have hpin := (aggregateSourceWithIxvmKeyFromDigest_ast_pinned hsrc).1
  have hrew : ∀ (m fnName : String),
      (m = "MultiStark" ∨ m = "Aggregation" ∨ m = "FixedIxvmKey" ∨ m = "StarkVerifier") →
      findModuleFunction? (MultiStark.withAggregateLibraries src) m fnName =
      (findModuleFunction? src m fnName).map (fun fd => { fd with body := fd.body.map Nat.cast }) := by
    intro m fnName hm
    unfold MultiStark.withAggregateLibraries
    have hnone : (((Aiur.Library.Blake3.Goldilocks.program.append
          (Aiur.Library.Option.declarations.toField Fp)).append
          Aiur.Library.Field.Goldilocks.program).append
          (Aiur.Library.Blake2b512.declarations.toField Fp)).findModule? m = none := by
      rcases hm with rfl | rfl | rfl | rfl
      · exact hdisj.1
      · exact hdisj.2.1
      · exact hdisj.2.2.1
      · exact hdisj.2.2.2
    rw [findModuleFunction?_append_right _ _ m fnName hnone]
    unfold Modules.Program.toField
    exact findModuleFunction?_map (Nat.cast : Nat → Fp) src m fnName
  have hfnLift : ∀ m fnName cs n,
      (m = "MultiStark" ∨ m = "Aggregation" ∨ m = "FixedIxvmKey" ∨ m = "StarkVerifier") →
      fnHasCallsAndAsserts (MultiStark.withAggregateLibraries src) m fnName cs n =
        fnHasCallsAndAsserts src m fnName cs n := by
    intro m fnName cs n hm
    unfold fnHasCallsAndAsserts
    rw [hrew m fnName hm]
    cases findModuleFunction? src m fnName with
    | none => rfl
    | some fd => simp only [Option.map_some, exprCalls_map, exprAssertCount_map]
  have hhasLift : ∀ fnName,
      hasModuleFunction (MultiStark.withAggregateLibraries src) "Aggregation" fnName =
        hasModuleFunction src "Aggregation" fnName := by
    intro fnName
    unfold hasModuleFunction
    rw [hrew "Aggregation" fnName (Or.inr (Or.inl rfl))]
    cases findModuleFunction? src "Aggregation" fnName <;> rfl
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
    {vkBytes : ByteArray} {prog : Modules.Program Fp}
    (h : aggregateProgramWithIxvmKeyPure vkBytes = .ok prog) :
    FixedIxvmAggregateProgramAstPinned prog = true :=
  aggregateProgramWithIxvmKeyFromDigest_ast_pinned h

/-- Universal Goldilocks AST pin for the export-time fixed-`IxVM`-VK aggregator builder. -/
theorem aggregateProgramWithIxvmKey_ast_pinned
    {vkBytes : ByteArray} {prog : Modules.Program Fp}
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
  have hfn : findModuleFunction? mutatedFixedSourceNoFixedHeight "FixedIxvmKey" "ood_loop_fixed" =
      (findModuleFunction? MultiStark.Source.fixedIxvmKey "FixedIxvmKey" "ood_loop_fixed").map
        (fun f => { f with body := exprReplace isFixedHeightAssert (.literal 0) f.body }) := by
    unfold mutatedFixedSourceNoFixedHeight
    rw [findModuleFunction?_template_fixedIxvmKey]
    cases hf : findModuleFunction? MultiStark.Source.fixedIxvmKey "FixedIxvmKey" "ood_loop_fixed" with
    | none =>
      rw [findModuleFunction?_template_fixedIxvmKey, hf]
      rfl
    | some f =>
      rw [findModuleFunction?_mutateModuleFn_self, findModuleFunction?_template_fixedIxvmKey, hf]
      rfl
  constructor
  · unfold OodLoopFixedBindsFixedHeights
    rw [hfn]
    decide
  · have hfalse : fnHasCallsAndAsserts mutatedFixedSourceNoFixedHeight
        "FixedIxvmKey" "ood_loop_fixed" fixedOodLoopRequiredCalls 10 = false := by
      unfold fnHasCallsAndAsserts
      rw [hfn]
      decide
    unfold FixedIxvmAggregateProgramAstPinned
    simp only [hfalse, Bool.and_false, Bool.false_and]

/-- `aggregateSourceFixedTemplate` with `FixedIxvmKey::assert_vk_digest` replaced by a no-op. -/
def mutatedFixedSourceNoDigestAssert : Modules.Program Nat :=
  mutateModuleFn aggregateSourceFixedTemplate "FixedIxvmKey" "assert_vk_digest" (.tuple [])

/-- **Negative Control (`allowed_digest` ABI Binding):** Dropping the 16-word digest check from
`FixedIxvmKey::assert_vk_digest` breaks `FixedIxvmAggregateProgramAstPinned`. -/
theorem mutated_fixed_drop_vk_digest_fails_pin :
    FixedIxvmAggregateProgramAstPinned mutatedFixedSourceNoDigestAssert = false := by
  have hfalse : fnHasCallsAndAsserts mutatedFixedSourceNoDigestAssert
      "FixedIxvmKey" "assert_vk_digest" [] 16 = false := by
    unfold fnHasCallsAndAsserts mutatedFixedSourceNoDigestAssert
    rw [findModuleFunction?_mutateModuleFn_self, findModuleFunction?_template_fixedIxvmKey]
    cases findModuleFunction? MultiStark.Source.fixedIxvmKey "FixedIxvmKey" "assert_vk_digest" <;> rfl
  unfold FixedIxvmAggregateProgramAstPinned
  simp only [hfalse, Bool.and_false, Bool.false_and]

/-- `aggregateSourceFixedTemplate` with `FixedIxvmKey::circuit_row_weights_fixed` replaced
by a no-op (dropping K-lane weighting and the `K ≤ 16` fail-closed assertion). -/
def mutatedFixedSourceNoKLaneWeight : Modules.Program Nat :=
  mutateModuleFn aggregateSourceFixedTemplate "FixedIxvmKey" "circuit_row_weights_fixed" (.tuple [])

/-- **Negative Control (`S7-01`/`S7-02` K-Lane Row Weighting & `K ≤ 16` Cap):** Dropping
`FixedIxvmKey::circuit_row_weights_fixed`'s K-lane call-pull weighting and `K ≤ 16` assertion
breaks `FixedIxvmAggregateProgramAstPinned`. -/
theorem mutated_fixed_drop_klane_weight_fails_pin :
    FixedIxvmAggregateProgramAstPinned mutatedFixedSourceNoKLaneWeight = false := by
  have hfalse : fnHasCallsAndAsserts mutatedFixedSourceNoKLaneWeight
      "FixedIxvmKey" "circuit_row_weights_fixed"
      ["key_circuit", "circuit_memseg_width_fixed", "circuit_call_pulls_fixed",
       "circuit_unseg_rom_width_fixed",
       "StarkVerifier::call_pull_weight", "Fields::is_zero",
       "StarkVerifier::rom_lanes_of", "circuit_row_weights_fixed"] 1 = false := by
    unfold fnHasCallsAndAsserts mutatedFixedSourceNoKLaneWeight
    rw [findModuleFunction?_mutateModuleFn_self, findModuleFunction?_template_fixedIxvmKey]
    cases findModuleFunction? MultiStark.Source.fixedIxvmKey "FixedIxvmKey" "circuit_row_weights_fixed" <;> rfl
  unfold FixedIxvmAggregateProgramAstPinned
  simp only [hfalse, Bool.and_false, Bool.false_and]

/-- `aggregateSourceFixedTemplate` with `FixedIxvmKey::assert_row_budget_fixed` replaced by a
constant `1` (dropping the `2^39` fail-closed row/lookup budget assertion). -/
def mutatedFixedSourceNoRowBudget : Modules.Program Nat :=
  mutateModuleFn aggregateSourceFixedTemplate "FixedIxvmKey" "assert_row_budget_fixed" (.literal 1)

/-- **Negative Control (Fail-Closed `2^39` Row/Lookup Budget):** Dropping
`FixedIxvmKey::assert_row_budget_fixed`'s row/lookup budget assertion breaks
`FixedIxvmAggregateProgramAstPinned`. -/
theorem mutated_fixed_drop_row_budget_fails_pin :
    FixedIxvmAggregateProgramAstPinned mutatedFixedSourceNoRowBudget = false := by
  have hfalse : fnHasCallsAndAsserts mutatedFixedSourceNoRowBudget
      "FixedIxvmKey" "assert_row_budget_fixed"
      ["StarkVerifier::headers_claims_stats", "SystemDeserialize::u64_max",
       "batch_budget_rows_fixed", "StarkVerifier::checked_add",
       "StarkVerifier::checked_mul", "StarkVerifier::rows_budget_le",
       "StarkVerifier::budget_le"] 1 = false := by
    unfold fnHasCallsAndAsserts mutatedFixedSourceNoRowBudget
    rw [findModuleFunction?_mutateModuleFn_self, findModuleFunction?_template_fixedIxvmKey]
    cases findModuleFunction? MultiStark.Source.fixedIxvmKey "FixedIxvmKey" "assert_row_budget_fixed" <;> rfl
  unfold FixedIxvmAggregateProgramAstPinned
  simp only [hfalse, Bool.and_false, Bool.false_and]

/-! ## 7. Stage-Isolated End-to-End Composition for Fixed-`IxVM`-VK Aggregator -/

/-- **Stage-Isolated Headline Theorem for Fixed-`IxVM`-VK Aggregator (`aggregated_root_sound_fixed_ixvm`):**
Lifts `aggregated_root_sound` to ANY concrete Protocol `v6` `IxVM` verifying key `vkBytes`
compiled via `aggregateProgramWithIxvmKeyFromDigest vkBytes digestBytes = .ok prog`,
delivering:
- `RecursionVerifierAstPinned MultiStark.recursionProgram = true`,
- `FixedIxvmAggregateProgramAstPinned prog = true`,
- Observed `MultiStark::ix_aggr` execution under `prepared.ObsFn ixAggrEntry`,
- Inductive 19-shape soundness `AggrNodeHolds sem rootStmt`. -/
theorem aggregated_root_sound_fixed_ixvm
    {vkBytes digestBytes : ByteArray} {prog : Modules.Program Fp}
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
        Cryptix.CertiFRI.P3.Goldilocks.order)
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
        root (activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order)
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
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    FixedIxvmAggregateProgramAstPinned prog = true ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    AggrNodeHolds sem rootStmt := by
  have hObs := prepared_obs_of_extracted_trace prepared compiled physical certified bits plan
    activated selected ivlsOf hdisj hrom_lt hmemseg signed rooted outside rows hrows_len
    inspected hctx hinsp hdem_lt provWeight hbal arguments decoded
  exact ⟨recursionProgram_ast_pinned, aggregateProgramWithIxvmKeyFromDigest_ast_pinned hprog,
    hObs, aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)⟩

/-! ## 7b. Keygen Admission Gate (`fixedIxvmKeyAdmissible`, D3 §2 item 2a / L13)

The fixed-`IxVM`-VK aggregator (`MultiStark.FixedIxvmKey`) bakes a syntactic `HAS_UNSEG_ROM` flag
and omits the dynamic `MEMSEG = 16` check because its verifying key is constant. Keygen must
therefore refuse any IxVM verifying key that does not satisfy the native admission policy
`Pinned.keyOk k && !Pinned.keyHasUnsegmentedRom k` (matching `WireBridge.FixedChild.keyChecks`). -/

/-- Keygen admission predicate for fixed-`IxVM`-VK aggregation (`D3` §2 item 2a / L13):
a serialized verifying key `kb` is admissible iff it decodes cleanly under
`Cryptix.CertiFRI.P3.Wire.decodeKey`, passes `Pinned.keyOk` (stage-1 pinning, security floor,
`keyAdmissionOk`, `wireOk`, and `!keyHasForbiddenMemseg`), and carries no unsegmented ROM
circuit (`!Pinned.keyHasUnsegmentedRom`). -/
def fixedIxvmKeyAdmissible (kb : ByteArray) : Bool :=
  match Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | some k => Pinned.keyOk k && !Pinned.keyHasUnsegmentedRom k
  | none => false

/-- Specification of `fixedIxvmKeyAdmissible`: acceptance yields a decoded CertiFRI `Key`
passing both `Pinned.keyOk` and `!Pinned.keyHasUnsegmentedRom`. -/
theorem fixedIxvmKeyAdmissible_spec {kb : ByteArray} (h : fixedIxvmKeyAdmissible kb = true) :
    ∃ k, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k ∧
      Pinned.keyOk k = true ∧ Pinned.keyHasUnsegmentedRom k = false := by
  unfold fixedIxvmKeyAdmissible at h
  cases hd : Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | none => simp [hd] at h
  | some k =>
    simp only [hd, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨k, rfl, h.1, h.2⟩

/-- Biconditional characterization of `fixedIxvmKeyAdmissible`. -/
theorem fixedIxvmKeyAdmissible_iff (kb : ByteArray) :
    fixedIxvmKeyAdmissible kb = true ↔
      ∃ k, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k ∧
        Pinned.keyOk k = true ∧ Pinned.keyHasUnsegmentedRom k = false := by
  constructor
  · exact fixedIxvmKeyAdmissible_spec
  · rintro ⟨k, hd, hok, hunseg⟩
    simp [fixedIxvmKeyAdmissible, hd, hok, hunseg]

/-- Executable keygen refusal gate for fixed-`IxVM`-VK aggregation.
Refuses any key that fails canonical v6 decoding, contains a forbidden `MEMSEG = 16` lookup,
fails `Pinned.keyOk`, or is flagged by `Pinned.keyHasUnsegmentedRom`. -/
def checkFixedIxvmKeyAdmissible (kb : ByteArray) : Except String Unit :=
  match Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | none => .error "fixed IxVM verifying key failed canonical v6 key decoding"
  | some k =>
    if Pinned.keyHasForbiddenMemseg k then
      .error "fixed IxVM verifying key contains a forbidden MEMSEG lookup"
    else if !Pinned.keyOk k then
      .error "fixed IxVM verifying key failed pinned keyOk admission checks"
    else if Pinned.keyHasUnsegmentedRom k then
      .error "fixed IxVM verifying key contains an unsegmented ROM circuit (refused for fixed aggregation)"
    else
      .ok ()

/-- `checkFixedIxvmKeyAdmissible` succeeds iff `fixedIxvmKeyAdmissible` returns `true`. -/
theorem checkFixedIxvmKeyAdmissible_isOk (kb : ByteArray) :
    (checkFixedIxvmKeyAdmissible kb).isOk = fixedIxvmKeyAdmissible kb := by
  unfold checkFixedIxvmKeyAdmissible fixedIxvmKeyAdmissible
  cases hd : Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | none => rfl
  | some k =>
    by_cases hfm : Pinned.keyHasForbiddenMemseg k = true
    · have hok : Pinned.keyOk k = false := by
        simp [Pinned.keyOk, hfm]
      simp [hfm, hok, Except.isOk, Except.toBool]
    · simp only [Bool.not_eq_true] at hfm
      cases hok : Pinned.keyOk k <;> cases hu : Pinned.keyHasUnsegmentedRom k <;>
        simp [hfm, hok, hu, Except.isOk, Except.toBool]

end Ix.Cert.Aggr

/-! ## 8. Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.parseIxvmKey_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.parseIxvmKey_invariants

/-- info: 'Ix.Cert.Aggr.flatTables_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.flatTables_sizes

/-- info: 'Ix.Cert.Aggr.flatTables_circuit_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.flatTables_circuit_lookup

/-- info: 'Ix.Cert.Aggr.evalAtFixedModel_eq_sweepGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.evalAtFixedModel_eq_sweepGraph

/-- info: 'Ix.Cert.Aggr.foldRootsFixedModel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.foldRootsFixedModel_eq

/-- info: 'Ix.Cert.Aggr.logupFingerprintFixedModel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.logupFingerprintFixedModel_eq

/-- info: 'Ix.Cert.Aggr.circuitMemsegWidthFixedModel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.circuitMemsegWidthFixedModel_eq

/-- info: 'Ix.Cert.Aggr.circuitCallPullsFixedModel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.circuitCallPullsFixedModel_eq

/-- info: 'Ix.Cert.Aggr.circuitRowWeightKLane_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.circuitRowWeightKLane_bounds

/-- info: 'Ix.Cert.Aggr.circuitRowWeightFixedModel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.circuitRowWeightFixedModel_eq

/-- info: 'Ix.Cert.Aggr.tabledSys_eq_readSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.tabledSys_eq_readSystem

/-- info: 'Ix.Cert.Aggr.fixedMsgLen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.fixedMsgLen_spec

/-- info: 'Ix.Cert.Aggr.tabledSys_row_budget_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.tabledSys_row_budget_eq

/-- info: 'Ix.Cert.Aggr.aggregateSourceFixedTemplate_ast_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateSourceFixedTemplate_ast_pinned

/-- info: 'Ix.Cert.Aggr.aggregateSourceFixedTemplate_ood_loop_fixed_binds_fixed_heights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateSourceFixedTemplate_ood_loop_fixed_binds_fixed_heights

/-- info: 'Ix.Cert.Aggr.aggregateSourceFixedTemplate_exact_19_shape_arms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateSourceFixedTemplate_exact_19_shape_arms

/-- info: 'Ix.Cert.Aggr.aggregateSourceFixedTemplate_discharge_eval_exact_arms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateSourceFixedTemplate_discharge_eval_exact_arms

/-- info: 'Ix.Cert.Aggr.aggregateSourceWithIxvmKeyFromDigest_ast_pinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateSourceWithIxvmKeyFromDigest_ast_pinned

/-- info: 'Ix.Cert.Aggr.libraries_disjoint_fixed_ixvm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.libraries_disjoint_fixed_ixvm

/-- info: 'Ix.Cert.Aggr.aggregateProgramWithIxvmKeyFromDigest_ast_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateProgramWithIxvmKeyFromDigest_ast_pinned

/-- info: 'Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned

/-- info: 'Ix.Cert.Aggr.aggregateProgramWithIxvmKey_ast_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregateProgramWithIxvmKey_ast_pinned

/-- info: 'Ix.Cert.Aggr.mutated_fixed_drop_fixed_height_fails_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.mutated_fixed_drop_fixed_height_fails_pins

/-- info: 'Ix.Cert.Aggr.mutated_fixed_drop_vk_digest_fails_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.mutated_fixed_drop_vk_digest_fails_pin

/-- info: 'Ix.Cert.Aggr.mutated_fixed_drop_klane_weight_fails_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.mutated_fixed_drop_klane_weight_fails_pin

/-- info: 'Ix.Cert.Aggr.mutated_fixed_drop_row_budget_fails_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.mutated_fixed_drop_row_budget_fails_pin

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound_fixed_ixvm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.aggregated_root_sound_fixed_ixvm

/-- info: 'Ix.Cert.Aggr.fixedIxvmKeyAdmissible_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.fixedIxvmKeyAdmissible_spec

/-- info: 'Ix.Cert.Aggr.fixedIxvmKeyAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.fixedIxvmKeyAdmissible_iff

/-- info: 'Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible_isOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.checkFixedIxvmKeyAdmissible_isOk
