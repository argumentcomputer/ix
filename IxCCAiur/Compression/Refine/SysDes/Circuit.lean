import IxCCAiur.Compression.Refine.SysDes.CircuitRecord
import IxCCAiur.Compression.Refine.SysDes.VkCircuit
import IxCCAiur.Compression.Refine.StarkVerifier.OodQd
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsLists

/-! Parsing the circuit list, circuit-graph validation (`validate_sys_circuit`), Vector A/D/E
admissibility invariants (plain prefix, stage-2 column bounds, preprocessed height bound, zeta
degree upper bound, and pinning round-budget checks), and canonical verifying-key material. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<Field>»)
open Refine.StarkVerifier (u64Nat u64Nat_lt u64Ok_ofNat u64Nat_ofNat u64BytesOfNat_u64Nat)

/-! ## `validate_sys_circuit` pure bridges -/

theorem sysQuotientDegreeOf_eq (md : Nat) :
    sysQuotientDegreeOf md = CompressWrapPure.quotientDegreeOf md := rfl

/-- Every child index referenced by `nd` is `< idx`, and any `Var` node has `src < 3`. -/
def NodeWellFormed (idx : Nat) : SysNode → Prop
  | .add a b => a < idx ∧ b < idx
  | .sub a b => a < idx ∧ b < idx
  | .mul a b => a < idx ∧ b < idx
  | .neg a => a < idx
  | .var s _ _ => s < 3
  | _ => True

/-- Every node at offset `idx + k` in `ns` is acyclic and has `Var` source `< 3`. -/
def NodesWellFormed : SysNodeList → Nat → Prop
  | .nil, _ => True
  | .cons nd rest, idx => NodeWellFormed idx nd ∧ NodesWellFormed rest (idx + 1)

/-- Stage-2 column bound checked during `SystemDeserialize::node_deg` (Vector D). -/
def NodeS2BoundOk (s2w : Nat) : SysNode → Prop
  | .var 2 _ col => col < s2w
  | _ => True

private theorem readU8_ok01 (s : ByteList) : (readU8 s).ok = 0 ∨ (readU8 s).ok = 1 := by
  cases s with
  | nil => left; rfl
  | cons b _ => simp only [readU8]; split_ifs <;> simp

private theorem readU16LE_ok01 (s : ByteList) : (readU16LE s).ok = 0 ∨ (readU16LE s).ok = 1 := by
  cases s with
  | nil => left; rfl
  | cons b0 r =>
    cases r with
    | nil => left; rfl
    | cons b1 _ => simp only [readU16LE]; split_ifs <;> simp

private theorem readGlCanonical_ok01 (s : ByteList) :
    (readGlCanonical s).ok = 0 ∨ (readGlCanonical s).ok = 1 := by
  unfold readGlCanonical
  dsimp +zetaHave only
  split_ifs
  · right; rfl
  · left; rfl

private theorem readOneSysNode_ok01 (s : ByteList) (idx : Nat) :
    (readOneSysNode s idx).ok = 0 ∨ (readOneSysNode s idx).ok = 1 := by
  unfold readOneSysNode
  dsimp +zetaHave only
  by_cases h0 : ((readU8 s).ok == 0) = true; · simp [h0]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases ht0 : ((readU8 s).val == 0) = true; · simp only [ht0, ↓reduceIte]; exact readU16LE_ok01 _
  simp only [ht0, Bool.false_eq_true, ↓reduceIte]
  by_cases ht1 : ((readU8 s).val == 1) = true; · simp only [ht1, ↓reduceIte]; exact readGlCanonical_ok01 _
  simp only [ht1, Bool.false_eq_true, ↓reduceIte]
  by_cases ht2 : ((readU8 s).val == 2) = true; · simp only [ht2, ↓reduceIte]; exact readU8_ok01 _
  simp only [ht2, Bool.false_eq_true, ↓reduceIte]
  by_cases ht3 : ((readU8 s).val == 3) = true; · simp [ht3]
  simp only [ht3, Bool.false_eq_true, ↓reduceIte]
  by_cases ht4 : ((readU8 s).val == 4) = true; · simp [ht4]
  simp only [ht4, Bool.false_eq_true, ↓reduceIte]
  by_cases ht5 : ((readU8 s).val == 5) = true; · simp [ht5]
  simp only [ht5, Bool.false_eq_true, ↓reduceIte]
  by_cases ht9 : (readU8 s).val < 9
  · simp only [ht9, ↓reduceIte]; split <;> simp
  simp only [ht9, ↓reduceIte]
  by_cases hteq9 : ((readU8 s).val == 9) = true
  · simp only [hteq9, ↓reduceIte]; split <;> simp
  simp only [hteq9, Bool.false_eq_true, ↓reduceIte]
  by_cases ht16 : (readU8 s).val < 16
  · simp only [ht16, ↓reduceIte]; exact readU16LE_ok01 _
  · simp [ht16]

theorem readOneSysNode_wellFormed (s : ByteList) (idx : Nat)
    (hok : (readOneSysNode s idx).ok = 1) :
    NodeWellFormed idx (readOneSysNode s idx).val := by
  unfold readOneSysNode at hok ⊢
  dsimp +zetaHave only at hok ⊢
  by_cases h0 : ((readU8 s).ok == 0) = true; · simp [h0] at hok
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht0 : ((readU8 s).val == 0) = true; · simp [ht0, NodeWellFormed]
  simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht1 : ((readU8 s).val == 1) = true; · simp [ht1, NodeWellFormed]
  simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht2 : ((readU8 s).val == 2) = true; · simp [ht2, NodeWellFormed]
  simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht3 : ((readU8 s).val == 3) = true; · simp [ht3, NodeWellFormed]
  simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht4 : ((readU8 s).val == 4) = true; · simp [ht4, NodeWellFormed]
  simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht5 : ((readU8 s).val == 5) = true; · simp [ht5, NodeWellFormed]
  simp only [ht5, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht9 : (readU8 s).val < 9
  · simp only [ht9, ↓reduceIte] at hok ⊢
    by_cases hcond : ((readU16LE (readU8 s).rest).ok *
        (readU16LE (readU16LE (readU8 s).rest).rest).ok == 1 &&
        decide ((readU16LE (readU8 s).rest).val < idx) &&
        decide ((readU16LE (readU16LE (readU8 s).rest).rest).val < idx)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      by_cases h6 : ((readU8 s).val == 6) = true
      · simp only [h6, ↓reduceIte, NodeWellFormed]; exact ⟨hcond.1.2, hcond.2⟩
      · simp only [h6, Bool.false_eq_true, ↓reduceIte]
        by_cases h7 : ((readU8 s).val == 7) = true
        · simp only [h7, ↓reduceIte, NodeWellFormed]; exact ⟨hcond.1.2, hcond.2⟩
        · simp only [h7, Bool.false_eq_true, ↓reduceIte, NodeWellFormed]; exact ⟨hcond.1.2, hcond.2⟩
    · simp [hcond] at hok
  simp only [ht9, ↓reduceIte] at hok ⊢
  by_cases hteq9 : ((readU8 s).val == 9) = true
  · simp only [hteq9, ↓reduceIte] at hok ⊢
    by_cases hcond : ((readU16LE (readU8 s).rest).ok == 1 &&
        decide ((readU16LE (readU8 s).rest).val < idx)) = true
    · simp only [hcond, ↓reduceIte, NodeWellFormed]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact hcond.2
    · simp [hcond] at hok
  simp only [hteq9, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases ht16 : (readU8 s).val < 16
  · simp only [ht16, ↓reduceIte, NodeWellFormed]
    have hne9 : (readU8 s).val ≠ 9 := by simpa using hteq9
    omega
  · simp [ht16] at hok

theorem readSysNodesN_wellFormed : ∀ (n idx : Nat) (s : ByteList),
    (readSysNodesN s n idx).ok = 1 → NodesWellFormed (readSysNodesN s n idx).val idx
  | 0, _, _, _ => by simp [readSysNodesN, NodesWellFormed]
  | n + 1, idx, s, hok => by
    simp only [readSysNodesN] at hok ⊢
    split at hok
    · simp at hok
    · rename_i hne0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, NodesWellFormed]
      have hr1 : (readOneSysNode s idx).ok = 1 :=
        (readOneSysNode_ok01 s idx).resolve_left (by simpa using hne0)
      exact ⟨readOneSysNode_wellFormed s idx hr1, readSysNodesN_wellFormed n (idx + 1) _ hok⟩

theorem readSysNodesN_len : ∀ (n idx : Nat) (bs : ByteList),
    (readSysNodesN bs n idx).ok = 1 → (readSysNodesN bs n idx).val.toL.length = n
  | 0, _, _, _ => by simp [readSysNodesN, SysNodeList.toL]
  | n + 1, idx, bs, hok => by
    simp only [readSysNodesN] at hok ⊢
    split at hok
    · simp at hok
    · rename_i hne0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, SysNodeList.toL, List.length_cons]
      have := readSysNodesN_len n (idx + 1) _ hok
      omega

theorem readNodeIdsN_len : ∀ (n : Nat) (bs : ByteList),
    (readNodeIdsN bs n).ok = 1 → (readNodeIdsN bs n).val.toL.length = n
  | 0, _, _ => by simp [readNodeIdsN, NatList.toL]
  | n + 1, bs, hok => by
    simp only [readNodeIdsN] at hok ⊢
    split at hok
    · simp at hok
    · rename_i hne0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, NatList.toL, List.length_cons]
      have := readNodeIdsN_len n _ hok
      omega

private theorem readU16LE_val_lt (bs : ByteList) (hok : (readU16LE bs).ok = 1) :
    (readU16LE bs).val < 2 ^ 16 := by
  cases bs with
  | nil => simp [readU16LE] at hok
  | cons b0 r0 =>
    cases r0 with
    | nil => simp [readU16LE] at hok
    | cons b1 r1 =>
      simp only [readU16LE] at hok ⊢
      by_cases h : (b0 / 256 + b1 / 256 == 0) = true
      · simp only [h, ↓reduceIte]
        simp only [beq_iff_eq] at h
        omega
      · simp [h] at hok

private theorem readNodeIdsN_ok01 : ∀ (k : Nat) (s : ByteList),
    (readNodeIdsN s k).ok = 0 ∨ (readNodeIdsN s k).ok = 1
  | 0, _ => .inr rfl
  | k + 1, s => by
    simp only [readNodeIdsN]; split
    · left; rfl
    · exact readNodeIdsN_ok01 k _

theorem readSysLookupsN_args_lt : ∀ (n : Nat) (bs : ByteList),
    (readSysLookupsN bs n).ok = 1 →
    ∀ lk ∈ (readSysLookupsN bs n).val.toL, lk.args.toL.length < 2 ^ 16
  | 0, _, _ => by simp [readSysLookupsN, SysLookupList.toL]
  | n + 1, bs, hok => by
    simp only [readSysLookupsN] at hok ⊢
    split at hok
    · simp at hok
    · rename_i hne0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, SysLookupList.toL, List.mem_cons]
      rintro lk (rfl | hmem)
      · unfold readSysLookup at hne0 ⊢
        dsimp +zetaHave only at hne0 ⊢
        split at hne0
        · simp at hne0
        · rename_i hrm
          simp only [hrm, Bool.false_eq_true, ↓reduceIte]
          split at hne0
          · simp at hne0
          · rename_i hrac
            simp only [hrac, Bool.false_eq_true, ↓reduceIte]
            have hrac1 : (readU16LE (readU16LE bs).rest).ok = 1 :=
              (readU16LE_ok01 _).resolve_left (by simpa using hrac)
            have hargs1 : (readNodeIdsN (readU16LE (readU16LE bs).rest).rest
                (readU16LE (readU16LE bs).rest).val).ok = 1 :=
              (readNodeIdsN_ok01 _ _).resolve_left (by simpa using hne0)
            rw [readNodeIdsN_len _ _ hargs1]
            exact readU16LE_val_lt _ hrac1
      · exact readSysLookupsN_args_lt n _ hok lk hmem

theorem nodesColBoundsOk_of_parts {pw mw s2w : Nat} : ∀ {ns : SysNodeList} {idx : Nat},
    NodesWellFormed ns idx →
    (∀ nd ∈ ns.toL, NodeReadBoundsOk pw mw nd) →
    (∀ nd ∈ ns.toL, NodeS2BoundOk s2w nd) →
    nodesColBoundsOk pw mw s2w ns = true
  | .nil, _, _, _, _ => rfl
  | .cons nd rest, idx, ⟨hwf, hwfR⟩, hrb, hs2 => by
    simp only [nodesColBoundsOk, Bool.and_eq_true]
    refine ⟨?_, nodesColBoundsOk_of_parts hwfR
      (fun x hx => hrb x (by simp [SysNodeList.toL, hx]))
      (fun x hx => hs2 x (by simp [SysNodeList.toL, hx]))⟩
    have hr := hrb nd (by simp [SysNodeList.toL])
    have hs := hs2 nd (by simp [SysNodeList.toL])
    cases nd with
    | pub i =>
      simp only [nodeColBoundsOk, decide_eq_true_eq]
      exact hr
    | var s off col =>
      simp only [NodeWellFormed] at hwf
      have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs012 with rfl | rfl | rfl
      · simpa [nodeColBoundsOk, NodeReadBoundsOk] using hr
      · simpa [nodeColBoundsOk, NodeReadBoundsOk] using hr
      · simpa [nodeColBoundsOk, NodeS2BoundOk] using hs
    | _ => rfl

private theorem vkPrior_cons_lt (v : Nat) (xs : NatList) (idx j : Nat) (hj : j < idx) :
    vkPrior (.cons v xs) (idx + 1) j = vkPrior xs idx j := by
  simp only [vkPrior]
  have heq : idx + 1 - 1 - j = (idx - 1 - j) + 1 := by omega
  rw [heq]
  rfl

private theorem vkPrior_cons_self (v : Nat) (xs : NatList) (idx : Nat) :
    vkPrior (.cons v xs) (idx + 1) idx = v := by
  simp only [vkPrior]
  have heq : idx + 1 - 1 - idx = 0 := by omega
  rw [heq]
  rfl

private theorem sysBuildS2Flags_preserves : ∀ (ns : SysNodeList) (s2s : NatList) (idx j : Nat),
    j < idx →
    vkPrior (sysBuildS2Flags ns s2s idx) (idx + ns.toL.length) j = vkPrior s2s idx j
  | .nil, _, _, _, _ => by simp [sysBuildS2Flags, SysNodeList.toL]
  | .cons nd rest, s2s, idx, j, hj => by
    simp only [sysBuildS2Flags, SysNodeList.toL, List.length_cons]
    rw [show idx + (rest.toL.length + 1) = (idx + 1) + rest.toL.length by omega]
    rw [sysBuildS2Flags_preserves rest _ (idx + 1) j (by omega)]
    exact vkPrior_cons_lt _ s2s idx j hj

theorem plainPrefixLenAux_le : ∀ (ns : SysNodeList) (idx : Nat),
    plainPrefixLenAux ns idx ≤ idx + ns.toL.length
  | .nil, idx => by simp [plainPrefixLenAux, SysNodeList.toL]
  | .cons nd rest, idx => by
    simp only [plainPrefixLenAux, SysNodeList.toL, List.length_cons]
    split_ifs
    · have := plainPrefixLenAux_le rest (idx + 1); omega
    · omega

theorem sysBuildS2Flags_zero_of_lt_plainPrefix :
    ∀ (ns : SysNodeList) (s2s : NatList) (idx : Nat),
      NodesWellFormed ns idx →
      (∀ j < idx, vkPrior s2s idx j = 0) →
      ∀ z < plainPrefixLenAux ns idx,
        vkPrior (sysBuildS2Flags ns s2s idx) (idx + ns.toL.length) z = 0
  | .nil, s2s, idx, _, hprev, z, hz => by
    simpa [plainPrefixLenAux, sysBuildS2Flags, SysNodeList.toL] using hprev z hz
  | .cons nd rest, s2s, idx, ⟨hwf, hwfR⟩, hprev, z, hz => by
    simp only [sysBuildS2Flags, SysNodeList.toL, List.length_cons]
    rw [show idx + (rest.toL.length + 1) = (idx + 1) + rest.toL.length by omega]
    simp only [plainPrefixLenAux] at hz
    split_ifs at hz with hpl
    · have hnd0 : sysNodeHasS2 nd s2s idx = 0 := by
        cases nd with
        | var s off col =>
          simp only [nodePlainOk, bne_iff_ne, ne_eq] at hpl
          simp [sysNodeHasS2, hpl]
        | add a b =>
          simp only [NodeWellFormed] at hwf
          simp [sysNodeHasS2, hprev a hwf.1, hprev b hwf.2]
        | sub a b =>
          simp only [NodeWellFormed] at hwf
          simp [sysNodeHasS2, hprev a hwf.1, hprev b hwf.2]
        | mul a b =>
          simp only [NodeWellFormed] at hwf
          simp [sysNodeHasS2, hprev a hwf.1, hprev b hwf.2]
        | neg a =>
          simp only [NodeWellFormed] at hwf
          simp [sysNodeHasS2, hprev a hwf]
        | _ => rfl
      have hprev' : ∀ j < idx + 1, vkPrior (.cons (sysNodeHasS2 nd s2s idx) s2s) (idx + 1) j = 0 := by
        intro j hj
        by_cases hjeq : j = idx
        · subst hjeq; rw [vkPrior_cons_self, hnd0]
        · rw [vkPrior_cons_lt _ s2s idx j (by omega)]; exact hprev j (by omega)
      exact sysBuildS2Flags_zero_of_lt_plainPrefix rest _ (idx + 1) hwfR hprev' z hz
    · rw [sysBuildS2Flags_preserves rest _ (idx + 1) z (by omega)]
      rw [vkPrior_cons_lt _ s2s idx z hz]
      exact hprev z hz

/-- Running maximum of node degrees (`SystemDeserialize::build_degs` second output). -/
def sysBuildDegsMax (ns : SysNodeList) (ds : NatList) (idx maxD : Nat) : Nat :=
  match ns with
  | .nil => maxD
  | .cons nd rest =>
    let d := vkNodeDegree nd ds idx
    sysBuildDegsMax rest (.cons d ds) (idx + 1) (max maxD d)

/-- Uncapped `IsTransition`-degree of a node (`SystemDeserialize::node_tdeg`). -/
def sysNodeTdegUncapped (nd : SysNode) (ts : NatList) (idx : Nat) : Nat :=
  match nd with
  | .isTransition => 1
  | .add a b | .sub a b => max (vkPrior ts idx a) (vkPrior ts idx b)
  | .mul a b => vkPrior ts idx a + vkPrior ts idx b
  | .neg a => vkPrior ts idx a
  | _ => 0

/-- Uncapped `build_tdegs` with running maximum (`SystemDeserialize::build_tdegs`). -/
def sysBuildTdegsUncapped (ns : SysNodeList) (ts : NatList) (idx maxT : Nat) : NatList × Nat :=
  match ns with
  | .nil => (ts, maxT)
  | .cons nd rest =>
    let d := sysNodeTdegUncapped nd ts idx
    sysBuildTdegsUncapped rest (.cons d ts) (idx + 1) (max maxT d)

theorem sysBuildTdegsUncapped_min_eq :
    ∀ (ns : SysNodeList) (tsU tsC : NatList) (idx maxT cap : Nat),
      1 ≤ cap → NodesWellFormed ns idx →
      (∀ j < idx, min (vkPrior tsU idx j) cap = vkPrior tsC idx j) →
      ∀ z < idx + ns.toL.length,
        min (vkPrior (sysBuildTdegsUncapped ns tsU idx maxT).1 (idx + ns.toL.length) z) cap =
          vkPrior (sysBuildTdegs ns tsC idx cap) (idx + ns.toL.length) z
  | .nil, tsU, tsC, idx, _, cap, _, _, hprev, z, hz => by
    simpa [sysBuildTdegsUncapped, sysBuildTdegs, SysNodeList.toL] using hprev z hz
  | .cons nd rest, tsU, tsC, idx, maxT, cap, hcap1, ⟨hwf, hwfR⟩, hprev, z, hz => by
    simp only [sysBuildTdegsUncapped, sysBuildTdegs, SysNodeList.toL, List.length_cons] at hz ⊢
    rw [show idx + (rest.toL.length + 1) = (idx + 1) + rest.toL.length by omega]
    have hstep : min (sysNodeTdegUncapped nd tsU idx) cap = sysNodeTdeg nd tsC idx cap := by
      cases nd with
      | isTransition =>
        simp only [sysNodeTdegUncapped, sysNodeTdeg]; omega
      | add a b =>
        simp only [NodeWellFormed] at hwf
        simp only [sysNodeTdegUncapped, sysNodeTdeg, ← hprev a hwf.1, ← hprev b hwf.2]
        omega
      | sub a b =>
        simp only [NodeWellFormed] at hwf
        simp only [sysNodeTdegUncapped, sysNodeTdeg, ← hprev a hwf.1, ← hprev b hwf.2]
        omega
      | mul a b =>
        simp only [NodeWellFormed] at hwf
        simp only [sysNodeTdegUncapped, sysNodeTdeg, ← hprev a hwf.1, ← hprev b hwf.2]
        split_ifs <;> omega
      | neg a =>
        simp only [NodeWellFormed] at hwf
        simp only [sysNodeTdegUncapped, sysNodeTdeg, ← hprev a hwf]
      | _ =>
        simp only [sysNodeTdegUncapped, sysNodeTdeg]; omega
    have hprev' : ∀ j < idx + 1,
        min (vkPrior (.cons (sysNodeTdegUncapped nd tsU idx) tsU) (idx + 1) j) cap =
          vkPrior (.cons (sysNodeTdeg nd tsC idx cap) tsC) (idx + 1) j := by
      intro j hj
      by_cases hjeq : j = idx
      · subst hjeq; rw [vkPrior_cons_self, vkPrior_cons_self, hstep]
      · rw [vkPrior_cons_lt _ tsU idx j (by omega), vkPrior_cons_lt _ tsC idx j (by omega)]
        exact hprev j (by omega)
    exact sysBuildTdegsUncapped_min_eq rest _ _ (idx + 1) _ cap hcap1 hwfR hprev' z (by omega)

/-! ## `validate_sys_circuit` refinement -/

private theorem prior_with_lt {ds : NatList} {n i : Nat} {dp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hds : RepNatList h ds dp) (hd : VkDigest.DegreesSmall ds)
    (hn : Canon n) (hi : Canon i)
    (ob : ObsFn W "VkDigest::prior" [dp, natV n, natV i] h r h' cs) :
    h' = h ∧ i < n ∧ vkPrior ds n i < 2 ^ 32 ∧ r = natV (vkPrior ds n i) := by
  obtain ⟨_, _, _, _, _, _, cmp, eq, subOne, subChild, lookup, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«VkDigest::prior».obs ob
  obtain ⟨hlt, rfl⟩ := lessThanFields_one hi hn cmp eq
  obtain rfl := VkDigest.subNat (a := n) (b := 1) (by omega) (by simpa [natV] using subOne)
  obtain rfl := VkDigest.subNat (a := n - 1) (b := i) (by omega) subChild
  have hj : Canon (n - 1 - i) := by unfold Canon at hn ⊢; omega
  obtain ⟨rfl, hb, ⟨rfl, _⟩⟩ := VkDigest.lookup_jumps 12 (by decide) hj hds lookup
  rw [vkPrior, VkDigest.vkGet_eq_get hb]
  exact ⟨rfl, hlt, hd _ (List.getElem_mem _), rfl⟩

private theorem node_deg_obs {nd : SysNode} {ds : NatList} {idx s2w : Nat}
    {v dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon idx) (hs2w : Canon s2w) (hd : VkDigest.DegreesSmall ds)
    (hnd : RepSysNode h nd v) (hds : RepNatList h ds dp)
    (ob : ObsFn W "SystemDeserialize::node_deg" [v, dp, natV idx, natV s2w] h r h' cs) :
    h' = h ∧ r = natV (vkNodeDegree nd ds idx) ∧ vkNodeDegree nd ds idx < 2 ^ 32 ∧
      NodeS2BoundOk s2w nd := by
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::node_deg».obs ob with
    ⟨_, htag, rfl, rfl, _⟩ |
    ⟨src, _, col, _, _, _, _, htag, hseg, rfl, rfl, _⟩ |
    ⟨_, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, _, _, htag, rfl, rfl, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, add, check, rfl, rfl, _⟩ |
    ⟨x, _, _, _, _, _, _, _, _, _, _, htag, ca, _⟩
  all_goals cases nd <;> simp [sysNodeV] at htag
  · exact ⟨rfl, rfl, by simp [vkNodeDegree], trivial⟩
  · obtain ⟨rfl, rfl, rfl⟩ := htag
    rcases hseg with ⟨_, _, _, _, _, _, hsub, hiz, hlt, hlt1, _, rfl, _⟩ |
      ⟨_, _, _, _, hsub, hiz, hne, _, rfl, _⟩
    · simp only [natV, sub_field, Except.ok.injEq] at hsub; subst hsub
      obtain ⟨_, rfl⟩ := isZero_obs hiz
      obtain ⟨hcolLt, rfl⟩ := lessThanFields_one hc.2.2 hs2w hlt hlt1
      refine ⟨rfl, rfl, by simp [vkNodeDegree], ?_⟩
      dsimp only [NodeS2BoundOk]
      split
      · rename_i heq; injection heq with _ _ hcol; subst hcol; exact hcolLt
      · trivial
    · simp only [natV, sub_field, Except.ok.injEq] at hsub; subst hsub
      obtain ⟨hizv, rfl⟩ := isZero_obs hiz
      refine ⟨rfl, rfl, by simp [vkNodeDegree], ?_⟩
      dsimp only [NodeS2BoundOk]
      split
      · rename_i heq
        injection heq with hsrc _ _
        subst hsrc
        exfalso
        apply hne
        rw [hizv]
        simp
      · trivial
  · exact ⟨rfl, rfl, by simp [vkNodeDegree], trivial⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree], trivial⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree], trivial⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree], trivial⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hds hd hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb, trivial⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hds hd hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb, trivial⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hds hd hn hc.2 cb
    obtain rfl := natV_add add
    obtain ⟨rfl, hsum, _⟩ := VkDigest.checkedWord (by
      unfold Canon; change _ < 18446744069414584321; omega) check
    exact ⟨rfl, rfl, hsum, trivial⟩
  · subst x
    obtain ⟨rfl, hi, rfl⟩ := VkDigest.prior hds hd hn hc ca
    exact ⟨rfl, rfl, hi, trivial⟩

private theorem build_degs_obs : ∀ (ns : SysNodeList) {ds : NatList} {idx s2w maxD : Nat}
    {np dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + ns.toL.length < 2 ^ 32 → Canon s2w → maxD < 2 ^ 32 → VkDigest.DegreesSmall ds →
    RepSysNodeList h ns np → RepNatList h ds dp →
    ObsFn W "SystemDeserialize::build_degs" [np, dp, natV idx, natV s2w, natV maxD] h r h' cs →
    Heap.Extends h h' ∧ (sysBuildDegs ns ds idx).ok = 1 ∧
      sysBuildDegsMax ns ds idx maxD < 2 ^ 32 ∧
      (∀ nd ∈ ns.toL, NodeS2BoundOk s2w nd) ∧
      ∃ dp', r = .tuple [dp', natV (sysBuildDegsMax ns ds idx maxD)] ∧
        RepNatList h' (sysBuildDegs ns ds idx).val dp' ∧
        VkDigest.DegreesSmall (sysBuildDegs ns ds idx).val := by
  intro ns
  induction ns with
  | nil =>
    intro ds idx s2w maxD np dp r h h' cs _ _ hmaxD hd hn hds ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_degs».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨Heap.Extends.refl _, rfl, hmaxD, by simp [SysNodeList.toL],
        dp, rfl, hds, hd⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
  | cons nd rest ih =>
    intro ds idx s2w maxD np dp r h h' cs hidx hs2w hmaxD hd hn hds ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_degs».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, m1, _, _, _, _, m2, m3, _, ld, ed, hmem, hadd, efm, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hn ld
    · obtain ⟨hrNd, hrRest⟩ := VkDigest.repConsParts hn ld
      have hiC : Canon idx := canon_of_lt32 (by simp [SysNodeList.toL] at hidx; omega)
      obtain ⟨rfl, rfl, hsmall, hs2b⟩ := node_deg_obs hiC hs2w hd hrNd hds ed
      obtain rfl := natV_add_one hadd
      obtain ⟨hm3, rfl⟩ := VkDigest.fieldMax hmaxD hsmall efm
      subst m3
      have hsmall' : VkDigest.DegreesSmall (.cons (vkNodeDegree nd ds idx) ds) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hsmall
        · exact hd _ htail
      have ext1 : Heap.Extends m1 m2 := by rw [hmem]; exact Heap.Extends.snoc _ _
      have hds' : RepNatList m2 (.cons (vkNodeDegree nd ds idx) ds)
          (.ptr (.enum «Lists::Node<Field>») m1.length) := by
        rw [hmem]
        unfold RepNatList at hds ⊢
        rw [fieldNodeEnum_eq] at hds ⊢
        exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 hsmall⟩ hds
      rw [← sysNodeNodeEnum_eq] at hrRest
      obtain ⟨ext2, hok, hmaxD', hs2R, dp', hr, hrep, hsm⟩ :=
        ih (by simp [SysNodeList.toL] at hidx; omega) hs2w (max_lt hmaxD hsmall) hsmall'
          (repSysNodeList_mono ext1 hrRest) hds' erec
      refine ⟨ext1.trans ext2, ?_, hmaxD', ?_, dp', hr, ?_, ?_⟩
      · dsimp +zetaHave only [sysBuildDegs]
        split_ifs with h
        · cases nd <;> simp at h; omega
        · exact hok
      · intro x hx
        simp only [SysNodeList.toL, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hs2b
        · exact hs2R x hx'
      · dsimp +zetaHave only [sysBuildDegs]
        split_ifs with h
        · cases nd <;> simp at h; omega
        · exact hrep
      · dsimp +zetaHave only [sysBuildDegs]
        split_ifs with h
        · cases nd <;> simp at h; omega
        · exact hsm

private theorem node_tdeg_obs {nd : SysNode} {ts : NatList} {idx : Nat}
    {v tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon idx) (ht : VkDigest.DegreesSmall ts)
    (hnd : RepSysNode h nd v) (hts : RepNatList h ts tp)
    (ob : ObsFn W "SystemDeserialize::node_tdeg" [v, tp, natV idx] h r h' cs) :
    h' = h ∧ r = natV (sysNodeTdegUncapped nd ts idx) ∧ sysNodeTdegUncapped nd ts idx < 2 ^ 32 := by
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::node_tdeg».obs ob with
    ⟨htag, rfl, rfl, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, hadd, hchk, rfl, rfl, _⟩ |
    ⟨x, _, _, _, _, _, htag, ca, _⟩ |
    ⟨hneT, hneA, hneS, hneM, hneN, rfl, rfl, _⟩
  · cases nd <;> simp [sysNodeV] at htag
    exact ⟨rfl, rfl, by simp [sysNodeTdegUncapped]⟩
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hts ht hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hts ht hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb⟩
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hts ht hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hts ht hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb⟩
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hts ht hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hts ht hn hc.2 cb
    obtain rfl := natV_add hadd
    obtain ⟨rfl, hsum, _⟩ := VkDigest.checkedWord (by
      unfold Canon; change _ < 18446744069414584321; omega) hchk
    exact ⟨rfl, rfl, hsum⟩
  · cases nd <;> simp [sysNodeV] at htag
    subst x
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hts ht hn hc ca
    exact ⟨rfl, rfl, ha⟩
  · cases nd with
    | isTransition => exact (hneT [] rfl (by simp [sysNodeV])).elim
    | add ma mb => exact (hneA [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | sub ma mb => exact (hneS [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | mul ma mb => exact (hneM [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | neg ma => exact (hneN [natV ma] rfl (by simp [sysNodeV])).elim
    | _ => exact ⟨rfl, by simp [sysNodeTdegUncapped, natV], by simp [sysNodeTdegUncapped]⟩

private theorem build_tdegs_obs : ∀ (ns : SysNodeList) {ts : NatList} {idx maxT : Nat}
    {np tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + ns.toL.length < 2 ^ 32 → maxT < 2 ^ 32 → VkDigest.DegreesSmall ts →
    RepSysNodeList h ns np → RepNatList h ts tp →
    ObsFn W "SystemDeserialize::build_tdegs" [np, tp, natV idx, natV maxT] h r h' cs →
    Heap.Extends h h' ∧
      (sysBuildTdegsUncapped ns ts idx maxT).2 < 2 ^ 32 ∧
      ∃ tp', r = .tuple [tp', natV (sysBuildTdegsUncapped ns ts idx maxT).2] ∧
        RepNatList h' (sysBuildTdegsUncapped ns ts idx maxT).1 tp' ∧
        VkDigest.DegreesSmall (sysBuildTdegsUncapped ns ts idx maxT).1 := by
  intro ns
  induction ns with
  | nil =>
    intro ts idx maxT np tp r h h' cs _ hmaxT ht hn hts ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_tdegs».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨Heap.Extends.refl _, hmaxT, tp, rfl, hts, ht⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
  | cons nd rest ih =>
    intro ts idx maxT np tp r h h' cs hidx hmaxT ht hn hts ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_tdegs».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, m1, _, _, _, _, m2, m3, _, ld, et, hmem, hadd, efm, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hn ld
    · obtain ⟨hrNd, hrRest⟩ := VkDigest.repConsParts hn ld
      have hiC : Canon idx := canon_of_lt32 (by simp [SysNodeList.toL] at hidx; omega)
      obtain ⟨rfl, rfl, hlt⟩ := node_tdeg_obs hiC ht hrNd hts et
      obtain rfl := natV_add_one hadd
      obtain ⟨hm3, rfl⟩ := VkDigest.fieldMax hmaxT hlt efm
      subst m3
      have ht' : VkDigest.DegreesSmall (.cons (sysNodeTdegUncapped nd ts idx) ts) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hlt
        · exact ht x htail
      have ext1 : Heap.Extends m1 m2 := by rw [hmem]; exact Heap.Extends.snoc _ _
      have hts' : RepNatList m2 (.cons (sysNodeTdegUncapped nd ts idx) ts)
          (.ptr (.enum «Lists::Node<Field>») m1.length) := by
        rw [hmem]
        unfold RepNatList at hts ⊢
        rw [fieldNodeEnum_eq] at hts ⊢
        exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 hlt⟩ hts
      rw [← sysNodeNodeEnum_eq] at hrRest
      obtain ⟨ext2, hmaxT', tp', hr, hrep, hbd⟩ :=
        ih (by simp [SysNodeList.toL] at hidx; omega) (max_lt hmaxT hlt) ht'
          (repSysNodeList_mono ext1 hrRest) hts' erec
      exact ⟨ext1.trans ext2, hmaxT', tp', hr, hrep, hbd⟩

/-- **`SystemDeserialize::plain_prefix_len`** refines `StarkWire.plainPrefixLenAux` (Vector A). -/
private theorem plain_prefix_len_obs : ∀ (ns : SysNodeList) {idx : Nat}
    {np r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + ns.toL.length < 2 ^ 32 →
    RepSysNodeList h ns np →
    ObsFn W "SystemDeserialize::plain_prefix_len" [np, natV idx] h r h' cs →
    h' = h ∧ r = natV (plainPrefixLenAux ns idx) ∧
      plainPrefixLenAux ns idx ≤ idx + ns.toL.length := by
  intro ns
  induction ns with
  | nil =>
    intro idx np r h h' cs _ hn ob
    unfold RepSysNodeList at hn; rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::plain_prefix_len».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, ld, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, ld, _⟩ | ⟨_, _, ld, _⟩ | ⟨_, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, by simp [plainPrefixLenAux, SysNodeList.toL]⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
  | cons nd rest ih =>
    intro idx np r h h' cs hidx hn ob
    unfold RepSysNodeList at hn; rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::plain_prefix_len».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, ld, hsub, hiz, rfl, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, ld, hsub, hiz, hne, hadd, erec, _⟩ |
      ⟨_, _, ld, rfl, rfl, _⟩ |
      ⟨_, _, _, _, ld, hneV, hneP, hadd, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hn ld
    · obtain ⟨⟨hnd, hc⟩, _⟩ := VkDigest.repConsParts hn ld
      cases nd with
      | var s off col =>
        simp only [sysNodeV, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hnd
        obtain ⟨rfl, rfl, rfl⟩ := hnd
        simp only [natV, sub_field, Except.ok.injEq] at hsub; subst hsub
        obtain ⟨hizv, rfl⟩ := isZero_obs hiz
        have hs2 : s = 2 := by
          have h0 : (s : F) - 2 = 0 := by
            by_contra hnz
            simp [hnz] at hizv
          exact natCast_inj hc.1 (canon_of_lt32 (by omega)) (by simpa using sub_eq_zero.mp h0)
        subst hs2
        exact ⟨rfl, by simp [plainPrefixLenAux, nodePlainOk], by simp [plainPrefixLenAux, nodePlainOk]⟩
      | _ => simp [sysNodeV] at hnd
    · obtain ⟨⟨hnd, hc⟩, hrest⟩ := VkDigest.repConsParts hn ld
      cases nd with
      | var s off col =>
        simp only [sysNodeV, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hnd
        obtain ⟨rfl, rfl, rfl⟩ := hnd
        simp only [natV, sub_field, Except.ok.injEq] at hsub; subst hsub
        obtain ⟨hizv, rfl⟩ := isZero_obs hiz
        have hsne2 : s ≠ 2 := by
          rintro rfl
          apply hne
          rw [hizv]; simp
        obtain rfl := natV_add_one hadd
        rw [← sysNodeNodeEnum_eq] at hrest
        obtain ⟨rfl, hr, hle⟩ := ih (by simp [SysNodeList.toL] at hidx; omega) hrest erec
        refine ⟨rfl, ?_, ?_⟩
        · simp [plainPrefixLenAux, nodePlainOk, hsne2, hr]
        · simp only [plainPrefixLenAux, nodePlainOk, bne_iff_ne, ne_eq, hsne2, not_false_eq_true,
            ↓reduceIte, SysNodeList.toL, List.length_cons]
          omega
      | _ => simp [sysNodeV] at hnd
    · obtain ⟨⟨hnd, _⟩, _⟩ := VkDigest.repConsParts hn ld
      cases nd with
      | pub i =>
        exact ⟨rfl, by simp [plainPrefixLenAux, nodePlainOk], by simp [plainPrefixLenAux, nodePlainOk]⟩
      | _ => simp [sysNodeV] at hnd
    · obtain ⟨⟨hnd, _⟩, hrest⟩ := VkDigest.repConsParts hn ld
      have hpl : nodePlainOk nd = true := by
        cases nd with
        | var s off col => exact (hneV [natV s, natV off, natV col] rfl (by simpa [sysNodeV] using hnd)).elim
        | pub i => exact (hneP [natV i] rfl (by simpa [sysNodeV] using hnd)).elim
        | _ => rfl
      obtain rfl := natV_add_one hadd
      rw [← sysNodeNodeEnum_eq] at hrest
      obtain ⟨rfl, hr, hle⟩ := ih (by simp [SysNodeList.toL] at hidx; omega) hrest erec
      refine ⟨rfl, ?_, ?_⟩
      · simp [plainPrefixLenAux, hpl, hr]
      · simp only [plainPrefixLenAux, hpl, ↓reduceIte, SysNodeList.toL, List.length_cons]; omega

private theorem check_zeros_obs : ∀ (zs : NatList) {degs tdegsU tdegsC s2s : NatList}
    {n plainLen cap acc : Nat} {zp dp tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → plainLen ≤ n → cap < 2 ^ 32 → acc < 2 ^ 32 →
    VkDigest.DegreesSmall degs → VkDigest.DegreesSmall tdegsU →
    (∀ z < plainLen, vkPrior s2s n z = 0) →
    (∀ z < n, min (vkPrior tdegsU n z) cap = vkPrior tdegsC n z) →
    RepNatList h zs zp → RepNatList h degs dp → RepNatList h tdegsU tp →
    ObsFn W "SystemDeserialize::check_zeros"
      [zp, dp, tp, natV n, natV plainLen, natV cap, natV acc] h r h' cs →
    h' = h ∧ vkIdsBelow zs plainLen = true ∧
      (sysCheckZeros zs degs tdegsC s2s n cap acc).ok = 1 ∧
      (sysCheckZeros zs degs tdegsC s2s n cap acc).val < 2 ^ 32 ∧
      r = natV (sysCheckZeros zs degs tdegsC s2s n cap acc).val := by
  intro zs
  induction zs with
  | nil =>
    intro degs tdegsU tdegsC s2s n plainLen cap acc zp dp tp r h h' cs _ _ _ hacc _ _ _ _ hz _ _ ob
    unfold RepNatList at hz; rw [fieldNodeEnum_eq] at hz
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::check_zeros».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, rfl, hacc, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hz ld; cases eq
  | cons z rest ih =>
    intro degs tdegsU tdegsC s2s n plainLen cap acc zp dp tp r h h' cs
      hn hplLe hcap hacc hd ht hs2z htmin hz hdp htp ob
    unfold RepNatList at hz; rw [fieldNodeEnum_eq] at hz
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::check_zeros».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, hplt, hplt1, pt, htlt, htlt1, pd, hmax, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hz ld
    · obtain ⟨⟨rfl, hzc⟩, hrest⟩ := VkDigest.repConsParts hz ld
      have hplC : Canon plainLen := by unfold Canon at hn ⊢; omega
      obtain ⟨hzPl, rfl⟩ := lessThanFields_one hzc hplC hplt hplt1
      have hzn : z < n := by omega
      have hs2_zero : vkPrior s2s n z = 0 := hs2z z hzPl
      obtain ⟨rfl, _, htsm, rfl⟩ := prior_with_lt htp ht hn hzc pt
      obtain ⟨htltU, rfl⟩ := lessThanFields_one (canon_of_lt32 htsm) (canon_of_lt32 hcap) htlt htlt1
      have htltC : vkPrior tdegsC n z < cap := by
        rw [← htmin z hzn]; omega
      obtain ⟨rfl, _, hdsm, rfl⟩ := prior_with_lt hdp hd hn hzc pd
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hacc hdsm hmax
      rw [← fieldNodeEnum_eq] at hrest
      obtain ⟨rfl, hbelow, hok, hval, hr⟩ :=
        ih hn hplLe hcap (max_lt hacc hdsm) hd ht hs2z htmin hrest hdp htp erec
      have hcond : (decide (z ≥ n) || (vkPrior s2s n z != 0) || decide (vkPrior tdegsC n z ≥ cap)) = false := by
        simp [hs2_zero]; omega
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [vkIdsBelow, hzPl, hbelow]
      · simp [sysCheckZeros, hcond, hok]
      · simpa [sysCheckZeros, hcond] using hval
      · simpa [sysCheckZeros, hcond] using hr

private theorem args_max_deg_obs : ∀ (args : NatList) {degs : NatList} {n acc : Nat}
    {ap dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → acc < 2 ^ 32 → VkDigest.DegreesSmall degs →
    RepNatList h args ap → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::args_max_deg" [ap, dp, natV n, natV acc] h r h' cs →
    h' = h ∧ (sysArgsMaxDeg args degs n acc).ok = 1 ∧
      (sysArgsMaxDeg args degs n acc).val < 2 ^ 32 ∧
      r = natV (sysArgsMaxDeg args degs n acc).val := by
  intro args
  induction args with
  | nil =>
    intro degs n acc ap dp r h h' cs _ hacc _ ha _ ob
    unfold RepNatList at ha; rw [fieldNodeEnum_eq] at ha
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::args_max_deg».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, hacc, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv ha ld; cases eq
  | cons a rest ih =>
    intro degs n acc ap dp r h h' cs hn hacc hd ha hdp ob
    unfold RepNatList at ha; rw [fieldNodeEnum_eq] at ha
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::args_max_deg».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, pa, hmax, erec, _⟩
    · cases StarkVerifier.repList_nil_inv ha ld
    · obtain ⟨⟨rfl, hac⟩, hrest⟩ := VkDigest.repConsParts ha ld
      obtain ⟨rfl, halt, hda, rfl⟩ := prior_with_lt hdp hd hn hac pa
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hacc hda hmax
      rw [← fieldNodeEnum_eq] at hrest
      obtain ⟨rfl, hok, hval, hr⟩ := ih hn (max_lt hacc hda) hd hrest hdp erec
      have hge : ¬ (a ≥ n) := by omega
      exact ⟨rfl, by simp [sysArgsMaxDeg, hge, hok], by simpa [sysArgsMaxDeg, hge] using hval,
        by simpa [sysArgsMaxDeg, hge] using hr⟩

private theorem lookup_group_pass1_obs : ∀ (rem : Nat) {lks : SysLookupList} {degs : NatList}
    {n sum : Nat} {lp dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    rem < 2 ^ 32 → sum < 2 ^ 32 → Canon n → VkDigest.DegreesSmall degs →
    RepSysLookupList h lks lp → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::lookup_group_pass1" [lp, natV rem, dp, natV n, natV sum] h r h' cs →
    let out := sysLookupGroupPass1 lks rem degs n sum
    Heap.Extends h h' ∧ out.ok = 1 ∧ out.total < 2 ^ 32 ∧ sum ≤ out.total ∧
      (∀ x ∈ out.mds.toL, x ≤ out.total) ∧
      (rem > 0 → lks ≠ .nil → sysLookupListLen out.after < sysLookupListLen lks) ∧
      ∃ av mv, r = .tuple [av, mv, natV out.total] ∧
        RepSysLookupList h' out.after av ∧ RepNatList h' out.mds mv := by
  intro rem
  induction rem with
  | zero =>
    intro lks degs n sum lp dp r h h' cs _ hsum _ _ hl _ ob
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass1».obs ob with
      ⟨m1, _, hr, hm, hh, _⟩ | ⟨_, hne, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩
    · subst hr hm hh
      have ext := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [])
      refine ⟨ext, rfl, hsum, le_refl _, by simp [sysLookupGroupPass1, NatList.toL],
        by intro h0; omega, lp, _, rfl, repList_heapMono₂ _ repSysLookup_mono ext hl, ?_⟩
      unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
    · exact (hne (by simp [natV])).elim
    · exact (hne (by simp [natV])).elim
  | succ rem' ih =>
    intro lks degs n sum lp dp r h h' cs hrem hsum hn hd hl hdp ob
    have hremC : Canon (rem' + 1) := canon_of_lt32 hrem
    cases lks with
    | nil =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass1».obs ob with
        ⟨_, h0, _⟩ | ⟨m1, _, _, hr, hm, hh, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
      · exact absurd h0 (natV_succ_ne_zero hremC)
      · subst hr hm hh
        have ext := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [])
        refine ⟨ext, rfl, hsum, le_refl _, by simp [sysLookupGroupPass1, NatList.toL],
          by intro _ hne; exact (hne rfl).elim, lp, _, rfl, ?_, ?_⟩
        · unfold RepSysLookupList; rw [sysLookupNodeEnum_eq]
          exact repList_heapMono₂ _ repSysLookup_mono ext hl
        · unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
      · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
    | cons lk rest =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass1».obs ob with
        ⟨_, h0, _⟩ | ⟨_, _, ld, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, mR, _, _, x_after, x_mds, _, _, _, ld, eargs, hadd, hchk, hsub, erec, hr, hm, hh, _⟩
      · exact absurd h0 (natV_succ_ne_zero hremC)
      · cases StarkVerifier.repList_nil_inv hl ld
      · obtain ⟨⟨av0, hmk, _, hargs⟩, hrest⟩ := VkDigest.repConsParts hl ld
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
        obtain ⟨rfl, rfl⟩ := hmk
        rw [field_zero_natV] at eargs
        obtain ⟨rfl, hokA, hvalA, rfl⟩ := args_max_deg_obs lk.args hn (by omega) hd hargs hdp eargs
        obtain rfl := natV_add hadd
        obtain ⟨rfl, hsum1, _⟩ := VkDigest.checkedWord (by
          unfold Canon; change sum + (sysArgsMaxDeg lk.args degs n 0).val < 18446744069414584321; omega) hchk
        obtain rfl := natV_sub_one hsub
        rw [← sysLookupNodeEnum_eq] at hrest
        obtain ⟨extR, hokR, htotR, hleSum, hmdsR, hltAfter, av, mv, hrR, hrepAfter, hrepMds⟩ :=
          ih (by omega) hsum1 hn hd hrest hdp erec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrR
        obtain ⟨rfl, rfl, rfl⟩ := hrR
        subst hr hm hh
        have extS := Heap.Extends.snoc mR (.construct «Lists::Node<Field>» "Cons" [natV (sysArgsMaxDeg lk.args degs n 0).val, x_mds])
        have hcond : ((sysArgsMaxDeg lk.args degs n 0).ok == 0 ||
            decide (sum + (sysArgsMaxDeg lk.args degs n 0).val ≥ 4294967296)) = false := by
          simp [hokA]; omega
        have hlenDec : sysLookupListLen (sysLookupGroupPass1 rest rem' degs n (sum + (sysArgsMaxDeg lk.args degs n 0).val)).after <
            sysLookupListLen (.cons lk rest) := by
          have hleLen : ∀ (r : Nat) (l : SysLookupList) (s : Nat),
              (sysLookupGroupPass1 l r degs n s).ok = 1 →
              sysLookupListLen (sysLookupGroupPass1 l r degs n s).after ≤ sysLookupListLen l := by
            intro r
            induction r with
            | zero => intro l s _; simp [sysLookupGroupPass1]
            | succ r' ih' =>
              intro l s hok'
              cases l with
              | nil => simp [sysLookupGroupPass1]
              | cons _ t =>
                simp only [sysLookupGroupPass1] at hok' ⊢
                split at hok'
                · simp at hok'
                · rename_i hcf
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                  have := ih' t _ hok'
                  simp only [sysLookupListLen]; omega
          have := hleLen rem' rest (sum + (sysArgsMaxDeg lk.args degs n 0).val) hokR
          simp only [sysLookupListLen]; omega
        refine ⟨extR.trans extS, by simp [sysLookupGroupPass1, hcond, hokR],
          by simpa [sysLookupGroupPass1, hcond] using htotR,
          by simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte]; omega,
          ?_, by intro _ _; simpa [sysLookupGroupPass1, hcond] using hlenDec,
          x_after, Value.ptr (.enum «Lists::Node<Field>») mR.length,
          by simp [sysLookupGroupPass1, hcond],
          by
            simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte]
            unfold RepSysLookupList at hrepAfter ⊢
            rw [sysLookupNodeEnum_eq] at hrepAfter ⊢
            exact repList_heapMono₂ _ repSysLookup_mono extS hrepAfter, ?_⟩
        · intro x hx
          simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte, NatList.toL,
            List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · omega
          · exact hmdsR x hx'
        · simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte]
          unfold RepNatList at hrepMds ⊢
          rw [fieldNodeEnum_eq] at hrepMds ⊢
          exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 hvalA⟩ hrepMds

private theorem lookup_group_pass2_obs : ∀ (mds : NatList) {lks : SysLookupList} {degs : NatList}
    {n total best : Nat} {lp mp dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → total < 2 ^ 32 → best < 2 ^ 32 → VkDigest.DegreesSmall degs →
    (∀ x ∈ mds.toL, x ≤ total) →
    RepSysLookupList h lks lp → RepNatList h mds mp → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::lookup_group_pass2"
      [lp, mp, dp, natV n, natV total, natV best] h r h' cs →
    h' = h ∧ (sysLookupGroupPass2 lks mds degs n total best).ok = 1 ∧
      (sysLookupGroupPass2 lks mds degs n total best).val < 2 ^ 32 ∧
      r = natV (sysLookupGroupPass2 lks mds degs n total best).val := by
  intro mds
  induction mds with
  | nil =>
    intro lks degs n total best lp mp dp r h h' cs _ _ hbest _ _ _ hm _ ob
    unfold RepNatList at hm; rw [fieldNodeEnum_eq] at hm
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass2».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, hbest, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hm ld; cases eq
  | cons mdL mrest ih =>
    intro lks degs n total best lp mp dp r h h' cs hn htot hbest hd hmds hl hm hdp ob
    unfold RepNatList at hm; rw [fieldNodeEnum_eq] at hm
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass2».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldM, ldL, pm, hsub, hadd, hchk, hmax, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hm ld
    · obtain ⟨⟨rfl, _⟩, hmrest⟩ := VkDigest.repConsParts hm ldM
      cases lks with
      | nil =>
        unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
        obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ldL; cases eq
      | cons lk lrest =>
        unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
        obtain ⟨⟨_, hmk, hmc, _⟩, hlrest⟩ := VkDigest.repConsParts hl ldL
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
        obtain ⟨rfl, rfl⟩ := hmk
        obtain ⟨rfl, hmlt, hdm, rfl⟩ := prior_with_lt hdp hd hn hmc pm
        have hmdLe : mdL ≤ total := hmds mdL (by simp [NatList.toL])
        obtain rfl := VkDigest.subNat hmdLe hsub
        obtain rfl := natV_add hadd
        obtain ⟨rfl, hterm, _⟩ := VkDigest.checkedWord (by
          unfold Canon; change vkPrior degs n lk.multNode + (total - mdL) < 18446744069414584321; omega) hchk
        obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hbest hterm hmax
        rw [← sysLookupNodeEnum_eq] at hlrest
        rw [← fieldNodeEnum_eq] at hmrest
        have hmds' : ∀ x ∈ mrest.toL, x ≤ total := fun x hx => hmds x (by simp [NatList.toL, hx])
        obtain ⟨rfl, hok, hval, hr⟩ := ih hn htot (max_lt hbest hterm) hd hmds' hlrest hmrest hdp erec
        have hnotGe : ¬ (lk.multNode ≥ n) := by omega
        have hnotOvf : ¬ (vkPrior degs n lk.multNode + (total - mdL) ≥ 4294967296) := by omega
        exact ⟨rfl, by simp [sysLookupGroupPass2, hnotGe, hnotOvf, hok],
          by simpa [sysLookupGroupPass2, hnotGe, hnotOvf] using hval,
          by simpa [sysLookupGroupPass2, hnotGe, hnotOvf] using hr⟩

private theorem derive_lookup_deg_obs : ∀ (fuel : Nat) {lks : SysLookupList} {degs : NatList}
    {k n best : Nat} {lp dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    sysLookupListLen lks ≤ fuel → 1 ≤ k → k < 2 ^ 32 → Canon n → best < 2 ^ 32 →
    VkDigest.DegreesSmall degs →
    RepSysLookupList h lks lp → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::derive_lookup_deg" [lp, natV k, dp, natV n, natV best] h r h' cs →
    Heap.Extends h h' ∧ (sysDeriveLookupDegFuel fuel lks k degs n best).ok = 1 ∧
      (sysDeriveLookupDegFuel fuel lks k degs n best).val < 2 ^ 32 ∧
      r = natV (sysDeriveLookupDegFuel fuel lks k degs n best).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro lks degs k n best lp dp r h h' cs hfl _ _ _ hbest _ hl _ ob
    cases lks with
    | nil =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::derive_lookup_deg».obs ob with
        ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
      · exact ⟨Heap.Extends.refl _, rfl, hbest, rfl⟩
      · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
    | cons _ _ => simp [sysLookupListLen] at hfl
  | succ fuel' ih =>
    intro lks degs k n best lp dp r h h' cs hfl hk1 hk32 hn hbest hd hl hdp ob
    cases lks with
    | nil =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::derive_lookup_deg».obs ob with
        ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
      · exact ⟨Heap.Extends.refl _, rfl, hbest, rfl⟩
      · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
    | cons lk rest =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::derive_lookup_deg».obs ob with
        ⟨ld, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, ep1, hadd1, hchk1, hmax1, ep2, erec, _⟩
      · cases StarkVerifier.repList_nil_inv hl ld
      · rw [← sysLookupNodeEnum_eq] at hl
        rw [field_zero_natV] at ep1
        obtain ⟨ext1, hok1, htot1, _, hmds1, hlt1, av, mv, hr1, hrepAfter, hrepMds⟩ :=
          lookup_group_pass1_obs k hk32 (by omega) hn hd hl hdp ep1
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
        obtain ⟨rfl, rfl, rfl⟩ := hr1
        obtain rfl := natV_add_one hadd1
        obtain ⟨rfl, hprod, _⟩ := VkDigest.checkedWord (by
          unfold Canon; change (sysLookupGroupPass1 (.cons lk rest) k degs n 0).total + 1 < 18446744069414584321; omega) hchk1
        obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hbest hprod hmax1
        obtain ⟨rfl, hok2, hval2, rfl⟩ := lookup_group_pass2_obs _ hn htot1 (max_lt hbest hprod) hd hmds1
          (repList_heapMono₂ _ repSysLookup_mono ext1 hl) hrepMds (repNatList_mono ext1 hdp) ep2
        have hfl' : sysLookupListLen (sysLookupGroupPass1 (.cons lk rest) k degs n 0).after ≤ fuel' := by
          have := hlt1 (by omega) (by simp)
          omega
        obtain ⟨ext2, hokR, hvalR, hrR⟩ :=
          ih hfl' hk1 hk32 hn hval2 hd hrepAfter (repNatList_mono ext1 hdp) erec
        have hcond1 : ¬ ((sysLookupGroupPass1 (.cons lk rest) k degs n 0).ok = 0 ∨
            4294967295 ≤ (sysLookupGroupPass1 (.cons lk rest) k degs n 0).total) := by
          omega
        refine ⟨ext1.trans ext2, ?_, ?_, ?_⟩
        · dsimp +zetaHave only [sysDeriveLookupDegFuel]
          simp [hok2, hcond1, hokR]
        · dsimp +zetaHave only [sysDeriveLookupDegFuel]
          simpa [hok2, hcond1] using hvalR
        · dsimp +zetaHave only [sysDeriveLookupDegFuel]
          simpa [hok2, hcond1] using hrR

/-- **`SystemDeserialize::validate_sys_circuit`** refines `StarkWire.validateSysCircuit` and also
returns `(max_d, max_t)`, enforces Vector A (`vkIdsBelow zs (plainPrefixLenAux ns 0)`), and
enforces Vector D stage-2 column bounds (`NodeS2BoundOk s2w`). -/
theorem validate_sys_circuit_obs {ns : SysNodeList} {nc : Nat} {zs : NatList}
    {lks : SysLookupList} {k md s2w : Nat} {np zp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hnsLen : ns.toL.length = nc) (hnc32 : nc < 2 ^ 32) (hwf : NodesWellFormed ns 0)
    (hk1 : 1 ≤ k) (hk32 : k < 2 ^ 32) (hmd : md < 2 ^ 32) (hs2w : Canon s2w)
    (hnp : RepSysNodeList h ns np) (hzp : RepNatList h zs zp) (hlp : RepSysLookupList h lks lp)
    (ob : ObsFn W "SystemDeserialize::validate_sys_circuit"
      [np, natV nc, zp, lp, natV k, natV md, natV s2w] h r h' cs) :
    Heap.Extends h h' ∧
      r = .tuple [natV (sysBuildDegsMax ns .nil 0 0), natV (sysBuildTdegsUncapped ns .nil 0 0).2] ∧
      sysBuildDegsMax ns .nil 0 0 < 2 ^ 32 ∧
      (sysBuildTdegsUncapped ns .nil 0 0).2 < 2 ^ 32 ∧
      validateSysCircuit ns nc zs lks k md = 1 ∧
      vkIdsBelow zs (plainPrefixLenAux ns 0) = true ∧
      (∀ nd ∈ ns.toL, NodeS2BoundOk s2w nd) := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::validate_sys_circuit».obs ob with
  | run _ _ _ _ _ m0 _ _ mD _ mD0 _ _ mT _ mT0 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      eqd hcap hcap1 hltMd hltMd1 hmemD ebd hmemT ebt epl ecz eld efmax hmdEq hr hh _ =>
  obtain ⟨rfl, rfl⟩ := StarkVerifier.quotient_degree_of_refines (canon_of_lt32 hmd) eqd.erase
  rw [← sysQuotientDegreeOf_eq] at hcap
  have hqdLe : sysQuotientDegreeOf md ≤ 32 := by unfold sysQuotientDegreeOf; split_ifs <;> omega
  obtain rfl := natV_add_one hcap
  obtain rfl := natV_add_one hcap1
  obtain ⟨hmdLt, rfl⟩ := lessThanFields_one (canon_of_lt32 hmd) (canon_of_lt32 (by omega)) hltMd hltMd1
  have extD0 : Heap.Extends m0 mD0 := by rw [hmemD]; exact Heap.Extends.snoc _ _
  have hnilD : RepNatList mD0 .nil (.ptr (.enum «Lists::Node<Field>») m0.length) := by
    rw [hmemD]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
  rw [field_zero_natV] at ebd
  obtain ⟨extD, hokD, hmaxD, hs2B, dp', hrD, hrepD, hsmD⟩ :=
    build_degs_obs ns (by omega) hs2w (by omega) (by simp [VkDigest.DegreesSmall, NatList.toL])
      (repSysNodeList_mono extD0 hnp) hnilD ebd
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrD
  obtain ⟨rfl, rfl⟩ := hrD
  have ext1 := extD0.trans extD
  have extT0 : Heap.Extends mD mT0 := by rw [hmemT]; exact Heap.Extends.snoc _ _
  have hnilT : RepNatList mT0 .nil (.ptr (.enum «Lists::Node<Field>») mD.length) := by
    rw [hmemT]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
  rw [field_zero_natV] at ebt
  obtain ⟨extT, hmaxT, tp', hrT, hrepT, hsmT⟩ :=
    build_tdegs_obs ns (by omega) (by omega) (by simp [VkDigest.DegreesSmall, NatList.toL])
      (repSysNodeList_mono (ext1.trans extT0) hnp) hnilT ebt
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrT
  obtain ⟨rfl, rfl⟩ := hrT
  have ext2 := ext1.trans (extT0.trans extT)
  rw [field_zero_natV] at epl
  obtain ⟨rfl, rfl, hplLe⟩ := plain_prefix_len_obs ns (by omega) (repSysNodeList_mono ext2 hnp) epl
  have hs2z : ∀ z < plainPrefixLenAux ns 0,
      vkPrior (sysBuildS2Flags ns .nil 0) nc z = 0 := by
    intro z hz
    have h := sysBuildS2Flags_zero_of_lt_plainPrefix ns .nil 0 hwf (by intro _ h0; omega) z hz
    simpa [hnsLen] using h
  have htmin : ∀ z < nc,
      min (vkPrior (sysBuildTdegsUncapped ns .nil 0 0).1 nc z) (sysQuotientDegreeOf md + 1) =
        vkPrior (sysBuildTdegs ns .nil 0 (sysQuotientDegreeOf md + 1)) nc z := by
    intro z hz
    have h := sysBuildTdegsUncapped_min_eq ns .nil .nil 0 0 (sysQuotientDegreeOf md + 1)
      (by omega) hwf (by intro _ h0; omega) z (by omega)
    simpa [hnsLen] using h
  rw [field_zero_natV] at ecz
  obtain ⟨rfl, hbelow, hokZ, hvalZ, rfl⟩ := check_zeros_obs zs (canon_of_lt32 hnc32)
    (by omega) (by omega) (by omega) hsmD hsmT hs2z htmin
    (repNatList_mono ext2 hzp) (repNatList_mono (extT0.trans extT) hrepD) hrepT ecz
  rw [show (Value.field 1 : SourceValue F) = natV 1 by simp [natV]] at eld
  obtain ⟨extL, hokL, hvalL, rfl⟩ := derive_lookup_deg_obs (sysLookupListLen lks) (le_refl _) hk1 hk32
    (canon_of_lt32 hnc32) (by omega) hsmD (repList_heapMono₂ _ repSysLookup_mono ext2 hlp)
    (repNatList_mono (extT0.trans extT) hrepD) eld
  obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hvalZ hvalL efmax
  subst hr hh
  have hmdEqNat : md = max (sysCheckZeros zs (sysBuildDegs ns .nil 0).val
      (sysBuildTdegs ns .nil 0 (sysQuotientDegreeOf md + 1)) (sysBuildS2Flags ns .nil 0) nc
      (sysQuotientDegreeOf md + 1) 0).val
      (sysDeriveLookupDegFuel (sysLookupListLen lks) lks k (sysBuildDegs ns .nil 0).val nc 1).val :=
    natCast_inj (canon_of_lt32 hmd) (canon_of_lt32 (max_lt hvalZ hvalL)) (Value.field.inj hmdEq)
  refine ⟨ext2.trans extL, rfl, hmaxD, hmaxT, ?_, hbelow, hs2B⟩
  dsimp +zetaHave only [validateSysCircuit]
  have hnotGe : ¬ (md ≥ sysQuotientDegreeOf md + 1 + 1) := by omega
  have hbeq : (md == max (sysCheckZeros zs (sysBuildDegs ns .nil 0).val
      (sysBuildTdegs ns .nil 0 (sysQuotientDegreeOf md + 1)) (sysBuildS2Flags ns .nil 0) nc
      (sysQuotientDegreeOf md + 1) 0).val
      (sysDeriveLookupDegFuel (sysLookupListLen lks) lks k (sysBuildDegs ns .nil 0).val nc 1).val) = true :=
    beq_iff_eq.mpr hmdEqNat
  simp only [hnotGe, ↓reduceIte, hokD, hokZ, hokL, hbeq, Nat.reduceBEq, Bool.false_eq_true]

/-! ## Vector E: `u64_max`, `circuit_zeta_ub`, `assert_pinning_budget`, `assert_pinning_ok` -/

private theorem glToBytes_canon {n : Nat} (hn : Canon n) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "Goldilocks::gl_to_bytes" [natV n] h r h' cs) :
    h' = h ∧ r = u64V (u64BytesOfNat n) := by
  obtain ⟨rfl, rfl⟩ := Refine.Goldilocks.gl_to_bytes_refines ob.erase
  rw [ZMod.val_natCast_of_lt hn]
  exact ⟨rfl, rfl⟩

private theorem u64AddChecked_lt (a b : Nat) : (RowBudgetSpec.u64AddChecked a b).1 < 2 ^ 64 := by
  unfold RowBudgetSpec.u64AddChecked; split
  · assumption
  · exact Nat.mod_lt _ (by decide)

private theorem u64MulChecked_lt (a b : Nat) : (RowBudgetSpec.u64MulChecked a b).1 < 2 ^ 64 := by
  unfold RowBudgetSpec.u64MulChecked; split
  · assumption
  · exact Nat.mod_lt _ (by decide)

private theorem u64AddChecked_ok_le (a b : Nat) : (RowBudgetSpec.u64AddChecked a b).2 ≤ 1 := by
  unfold RowBudgetSpec.u64AddChecked; split <;> simp

private theorem u64MulChecked_ok_le (a b : Nat) : (RowBudgetSpec.u64MulChecked a b).2 ≤ 1 := by
  unfold RowBudgetSpec.u64MulChecked; split <;> simp

private theorem u64AddChecked_ok_eq_one {a b : Nat}
    (h : (RowBudgetSpec.u64AddChecked a b).2 = 1) :
    a + b < 2 ^ 64 ∧ (RowBudgetSpec.u64AddChecked a b).1 = a + b := by
  unfold RowBudgetSpec.u64AddChecked at h ⊢
  split at h
  · rename_i hlt; simp [hlt]
  · simp at h

private theorem u64MulChecked_ok_eq_one {a b : Nat}
    (h : (RowBudgetSpec.u64MulChecked a b).2 = 1) :
    a * b < 2 ^ 64 ∧ (RowBudgetSpec.u64MulChecked a b).1 = a * b := by
  unfold RowBudgetSpec.u64MulChecked at h ⊢
  split at h
  · rename_i hlt; simp [hlt]
  · simp at h

private theorem natV_mul_eq {a b : Nat} {r : SourceValue F}
    (h : evalBinOp .mul (natV a) (natV b) = .ok r) : r = natV (a * b) := by
  simp only [natV, mul_field, Except.ok.injEq] at h
  rw [← h, natV, Nat.cast_mul]

private theorem bit_mul_eq_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 ∧ b = 1 := by
  have ha1 : a = 1 := by
    by_contra hne
    have ha0 : a = 0 := by omega
    rw [ha0] at h
    simp at h
  have hb1 : b = 1 := by
    by_contra hne
    have hb0 : b = 0 := by omega
    rw [hb0] at h
    simp at h
  exact ⟨ha1, hb1⟩

/-- **`SystemDeserialize::u64_max(a, b)`** returns the `U64Bytes` encoding of `max (u64Nat a) (u64Nat b)`. -/
theorem u64_max_obs {a b : U64Bytes} (ha : U64Ok a) (hb : U64Ok b) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "SystemDeserialize::u64_max" [u64V a, u64V b] h r h' cs) :
    h' = h ∧ r = u64V (u64BytesOfNat (max (u64Nat a) (u64Nat b))) := by
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::u64_max».obs ob with
    ⟨_, _, hle, rfl, rfl, _⟩ | ⟨_, _, _, hle, hne, rfl, rfl, _⟩
  · obtain ⟨rfl, h1⟩ := StarkVerifier.bytes8_le_refines ha hb hle
    have hle1 : u64BytesLe a b = 1 :=
      natCast_inj (canon_of_lt32 (by have := StarkVerifier.u64BytesLe_le_one a b; omega))
        (canon_of_lt32 (by omega)) (by simpa [natV] using (Value.field.inj h1).symm)
    have hnat : u64Nat a ≤ u64Nat b :=
      (CompressWrapSpec.u64BytesLe_eq_one_iff ha hb).mp hle1
    rw [max_eq_right hnat, u64BytesOfNat_u64Nat hb]
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := StarkVerifier.bytes8_le_refines ha hb hle
    have hle0 : u64BytesLe a b ≠ 1 := fun e => hne (by simp [e, natV])
    have hnat : ¬ (u64Nat a ≤ u64Nat b) := fun hle' =>
      hle0 ((CompressWrapSpec.u64BytesLe_eq_one_iff ha hb).mpr hle')
    rw [max_eq_left (Nat.le_of_not_ge hnat), u64BytesOfNat_u64Nat ha]
    exact ⟨rfl, rfl⟩

/-- Sound upper bound on `Admissible.zetaDegree c n n` using `(maxD, maxT)`:
`max ((k + 1) * max (maxD * n + maxT * (n - 1)) n) (n * (qd + 1))`. -/
def circuitZetaUbNat (maxD maxT k qd n : Nat) : Nat :=
  let nodeUb := maxD * n + maxT * (n - 1)
  let baseUb := max nodeUb n
  max ((k + 1) * baseUb) (n * (qd + 1))

/-- **`SystemDeserialize::circuit_zeta_ub`** computes `circuitZetaUbNat` in checked `u64` arithmetic. -/
theorem circuit_zeta_ub_obs {maxD maxT k qd n : Nat} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hn1 : 1 ≤ n) (hn : Canon n) (hmd : Canon maxD) (hmt : Canon maxT)
    (hk1 : Canon (k + 1)) (hqd1 : Canon (qd + 1))
    (ob : ObsFn W "SystemDeserialize::circuit_zeta_ub"
      [natV maxD, natV maxT, natV k, natV qd, natV n] h r h' cs) :
    h' = h ∧ ∃ zv ok, r = .tuple [u64V zv, natV ok] ∧ U64Ok zv ∧ ok ≤ 1 ∧
      (ok = 1 → circuitZetaUbNat maxD maxT k qd n < 2 ^ 64 ∧
        u64Nat zv = circuitZetaUbNat maxD maxT k qd n) := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::circuit_zeta_ub».obs ob with
  | run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      egN hsubN egNm1 egMd ecm1 egMt ecm2 eca3 emax1 haddK egK ecm4 haddQd egQd ecm5
      hr emax2 hm1 hm2 hm3 hm4 hh _ =>
  have hn64 : n < 2 ^ 64 := by unfold Canon at hn; change n < 18446744069414584321 at hn; omega
  have hnm1C : Canon (n - 1) := by unfold Canon at hn ⊢; omega
  have hnm164 : n - 1 < 2 ^ 64 := by omega
  have hmd64 : maxD < 2 ^ 64 := by unfold Canon at hmd; change maxD < 18446744069414584321 at hmd; omega
  have hmt64 : maxT < 2 ^ 64 := by unfold Canon at hmt; change maxT < 18446744069414584321 at hmt; omega
  have hk164 : k + 1 < 2 ^ 64 := by unfold Canon at hk1; change k + 1 < 18446744069414584321 at hk1; omega
  have hqd164 : qd + 1 < 2 ^ 64 := by unfold Canon at hqd1; change qd + 1 < 18446744069414584321 at hqd1; omega
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hn egN
  obtain rfl := VkDigest.subNat (a := n) (b := 1) hn1 (by simpa [natV] using hsubN)
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hnm1C egNm1
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hmd egMd
  obtain ⟨rfl, hcm1⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat maxD) (u64Ok_ofNat n) ecm1.erase
  rw [u64Nat_ofNat hmd64, u64Nat_ofNat hn64] at hcm1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm1
  obtain ⟨rfl, rfl⟩ := hcm1
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hmt egMt
  obtain ⟨rfl, hcm2⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat maxT) (u64Ok_ofNat (n - 1)) ecm2.erase
  rw [u64Nat_ofNat hmt64, u64Nat_ofNat hnm164] at hcm2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm2
  obtain ⟨rfl, rfl⟩ := hcm2
  obtain ⟨rfl, hca3⟩ := StarkVerifier.checked_add_refines (u64Ok_ofNat _) (u64Ok_ofNat _) eca3.erase
  rw [u64Nat_ofNat (u64MulChecked_lt maxD n), u64Nat_ofNat (u64MulChecked_lt maxT (n - 1))] at hca3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hca3
  obtain ⟨rfl, rfl⟩ := hca3
  obtain ⟨rfl, rfl⟩ := u64_max_obs (u64Ok_ofNat _) (u64Ok_ofNat n) emax1
  rw [u64Nat_ofNat (u64AddChecked_lt _ _), u64Nat_ofNat hn64] at *
  obtain rfl := natV_add_one haddK
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hk1 egK
  obtain ⟨rfl, hcm4⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat (k + 1)) (u64Ok_ofNat _) ecm4.erase
  have hbase64 : max (RowBudgetSpec.u64AddChecked (RowBudgetSpec.u64MulChecked maxD n).1
      (RowBudgetSpec.u64MulChecked maxT (n - 1)).1).1 n < 2 ^ 64 :=
    max_lt (u64AddChecked_lt _ _) hn64
  rw [u64Nat_ofNat hk164, u64Nat_ofNat hbase64] at hcm4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm4
  obtain ⟨rfl, rfl⟩ := hcm4
  obtain rfl := natV_add_one haddQd
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hqd1 egQd
  obtain ⟨rfl, hcm5⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat n) (u64Ok_ofNat (qd + 1)) ecm5.erase
  rw [u64Nat_ofNat hn64, u64Nat_ofNat hqd164] at hcm5
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm5
  obtain ⟨rfl, rfl⟩ := hcm5
  obtain ⟨rfl, rfl⟩ := u64_max_obs (u64Ok_ofNat _) (u64Ok_ofNat _) emax2
  rw [u64Nat_ofNat (u64MulChecked_lt _ _), u64Nat_ofNat (u64MulChecked_lt _ _)] at *
  obtain rfl := natV_mul_eq hm1
  obtain rfl := natV_mul_eq hm2
  obtain rfl := natV_mul_eq hm3
  obtain rfl := natV_mul_eq hm4
  subst hr hh
  set ok1 := (RowBudgetSpec.u64MulChecked maxD n).2
  set ok2 := (RowBudgetSpec.u64MulChecked maxT (n - 1)).2
  set ok3 := (RowBudgetSpec.u64AddChecked (RowBudgetSpec.u64MulChecked maxD n).1
      (RowBudgetSpec.u64MulChecked maxT (n - 1)).1).2
  set ok4 := (RowBudgetSpec.u64MulChecked (k + 1)
      (max (RowBudgetSpec.u64AddChecked (RowBudgetSpec.u64MulChecked maxD n).1
        (RowBudgetSpec.u64MulChecked maxT (n - 1)).1).1 n)).2
  set ok5 := (RowBudgetSpec.u64MulChecked n (qd + 1)).2
  have h1 : ok1 ≤ 1 := u64MulChecked_ok_le _ _
  have h2 : ok2 ≤ 1 := u64MulChecked_ok_le _ _
  have h3 : ok3 ≤ 1 := u64AddChecked_ok_le _ _
  have h4 : ok4 ≤ 1 := u64MulChecked_ok_le _ _
  have h5 : ok5 ≤ 1 := u64MulChecked_ok_le _ _
  have p1 : ok1 * ok2 ≤ 1 := Nat.mul_le_mul h1 h2
  have p2 : ok1 * ok2 * ok3 ≤ 1 := Nat.mul_le_mul p1 h3
  have p3 : ok1 * ok2 * ok3 * ok4 ≤ 1 := Nat.mul_le_mul p2 h4
  have p4 : ok1 * ok2 * ok3 * ok4 * ok5 ≤ 1 := Nat.mul_le_mul p3 h5
  refine ⟨rfl, _, ok1 * ok2 * ok3 * ok4 * ok5, rfl, u64Ok_ofNat _, p4, ?_⟩
  intro hprod1
  obtain ⟨h1234, hok5⟩ := bit_mul_eq_one p3 h5 hprod1
  obtain ⟨h123, hok4⟩ := bit_mul_eq_one p2 h4 h1234
  obtain ⟨h12, hok3⟩ := bit_mul_eq_one p1 h3 h123
  obtain ⟨hok1, hok2⟩ := bit_mul_eq_one h1 h2 h12
  obtain ⟨_, hv1⟩ := u64MulChecked_ok_eq_one hok1
  obtain ⟨_, hv2⟩ := u64MulChecked_ok_eq_one hok2
  dsimp only [ok3] at hok3
  rw [hv1, hv2] at hok3
  obtain ⟨_, hv3⟩ := u64AddChecked_ok_eq_one hok3
  dsimp only [ok4] at hok4
  rw [hv1, hv2, hv3] at hok4
  obtain ⟨hlt4, hv4⟩ := u64MulChecked_ok_eq_one hok4
  obtain ⟨hlt5, hv5⟩ := u64MulChecked_ok_eq_one hok5
  have hltMax : circuitZetaUbNat maxD maxT k qd n < 2 ^ 64 := by
    unfold circuitZetaUbNat; exact max_lt hlt4 hlt5
  refine ⟨hltMax, ?_⟩
  rw [hv1, hv2, hv3, hv4, hv5]
  exact u64Nat_ofNat hltMax

/-- Protocol v6 pinning round-budget inequalities enforced by
`SystemDeserialize::assert_pinning_budget` (Vector E):
- `L * (maxCb - 1) ≤ shardRoundBudget`
- `L * zb + numCircuits * 2^35 ≤ shardRoundBudget`
- `393216 * lenBound ≤ shardRoundBudget`. -/
def PinningBudgetOk (zb numCircuits maxCb lenBound listSize : Nat) : Prop :=
  listSize * (maxCb - 1) ≤ CompressWrapPure.shardRoundBudget ∧
  listSize * zb + numCircuits * 34359738368 ≤ CompressWrapPure.shardRoundBudget ∧
  393216 * lenBound ≤ CompressWrapPure.shardRoundBudget

/-- **`SystemDeserialize::assert_pinning_budget`** enforces `PinningBudgetOk`. -/
theorem assert_pinning_budget_obs {zb : U64Bytes} {numCircuits maxCb lenBound listSize : Nat}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hzb : U64Ok zb) (hnc : Canon numCircuits) (hcb : Canon maxCb)
    (hlen : Canon lenBound) (hL : Canon listSize)
    (ob : ObsFn W "SystemDeserialize::assert_pinning_budget"
      [u64V zb, natV numCircuits, natV maxCb, natV lenBound, natV listSize] h r h' cs) :
    h' = h ∧ r = .field 1 ∧ PinningBudgetOk (u64Nat zb) numCircuits maxCb lenBound listSize := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::assert_pinning_budget».obs ob with
  | run _ m1 _ vcbm1 m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      egL hsegCb egCb ecm1 ecm2 egNc egCos ecm3 eca4 eg393 egLen ecm5
      hm1 hm2 hm3 hm4 ebud1 hm5 ebud2 hm6 ebud3 hm7 hfin hr hh _ =>
  have hL64 : listSize < 2 ^ 64 := by unfold Canon at hL; change listSize < 18446744069414584321 at hL; omega
  have hnc64 : numCircuits < 2 ^ 64 := by unfold Canon at hnc; change numCircuits < 18446744069414584321 at hnc; omega
  have hcbm1C : Canon (maxCb - 1) := by unfold Canon at hcb ⊢; omega
  have hcbm164 : maxCb - 1 < 2 ^ 64 := by unfold Canon at hcb; change maxCb < 18446744069414584321 at hcb; omega
  have hlen64 : lenBound < 2 ^ 64 := by unfold Canon at hlen; change lenBound < 18446744069414584321 at hlen; omega
  have hcosC : Canon 34359738368 := by unfold Canon; change 34359738368 < 18446744069414584321; omega
  have h393C : Canon 393216 := canon_of_lt32 (by omega)
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hL egL
  have hseg : vcbm1 = natV (maxCb - 1) ∧ m2 = m1 := by
    rcases hsegCb with ⟨h0, hv, hm, _⟩ | ⟨hne0, hm, hsub, _⟩
    · have hcb0 : maxCb = 0 :=
        natCast_inj hcb (canon_of_lt32 (by omega)) (by simpa [natV] using Value.field.inj h0)
      subst hcb0
      exact ⟨by rw [hv]; simp [natV], hm⟩
    · have hcbPos : 1 ≤ maxCb := by
        by_contra h0
        have hcb0 : maxCb = 0 := by omega
        rw [hcb0] at hne0
        exact hne0 (by simp [natV])
      exact ⟨VkDigest.subNat (a := maxCb) (b := 1) hcbPos (by simpa [natV] using hsub), hm⟩
  obtain ⟨rfl, rfl⟩ := hseg
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hcbm1C egCb
  obtain ⟨rfl, hcm1⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat listSize) (u64Ok_ofNat (maxCb - 1)) ecm1.erase
  rw [u64Nat_ofNat hL64, u64Nat_ofNat hcbm164] at hcm1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm1
  obtain ⟨rfl, rfl⟩ := hcm1
  obtain ⟨rfl, hcm2⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat listSize) hzb ecm2.erase
  rw [u64Nat_ofNat hL64] at hcm2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm2
  obtain ⟨rfl, rfl⟩ := hcm2
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hnc egNc
  rw [show (Value.field 34359738368 : SourceValue F) = natV 34359738368 by simp [natV]] at egCos
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hcosC egCos
  obtain ⟨rfl, hcm3⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat numCircuits) (u64Ok_ofNat 34359738368) ecm3.erase
  rw [u64Nat_ofNat hnc64, u64Nat_ofNat (by omega)] at hcm3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm3
  obtain ⟨rfl, rfl⟩ := hcm3
  obtain ⟨rfl, hca4⟩ := StarkVerifier.checked_add_refines (u64Ok_ofNat _) (u64Ok_ofNat _) eca4.erase
  rw [u64Nat_ofNat (u64MulChecked_lt _ _), u64Nat_ofNat (u64MulChecked_lt _ _)] at hca4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hca4
  obtain ⟨rfl, rfl⟩ := hca4
  rw [show (Value.field 393216 : SourceValue F) = natV 393216 by simp [natV]] at eg393
  obtain ⟨rfl, rfl⟩ := glToBytes_canon h393C eg393
  obtain ⟨rfl, rfl⟩ := glToBytes_canon hlen egLen
  obtain ⟨rfl, hcm5⟩ := StarkVerifier.checked_mul_refines (u64Ok_ofNat 393216) (u64Ok_ofNat lenBound) ecm5.erase
  rw [u64Nat_ofNat (by omega), u64Nat_ofNat hlen64] at hcm5
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcm5
  obtain ⟨rfl, rfl⟩ := hcm5
  obtain ⟨rfl, rfl⟩ := StarkVerifier.budget_le_refines (u64Ok_ofNat _) ebud1.erase
  obtain ⟨rfl, rfl⟩ := StarkVerifier.budget_le_refines (u64Ok_ofNat _) ebud2.erase
  obtain ⟨rfl, rfl⟩ := StarkVerifier.budget_le_refines (u64Ok_ofNat _) ebud3.erase
  obtain rfl := natV_mul_eq hm1
  obtain rfl := natV_mul_eq hm2
  obtain rfl := natV_mul_eq hm3
  obtain rfl := natV_mul_eq hm4
  obtain rfl := natV_mul_eq hm5
  obtain rfl := natV_mul_eq hm6
  obtain rfl := natV_mul_eq hm7
  subst hr hh
  set ok1 := (RowBudgetSpec.u64MulChecked listSize (maxCb - 1)).2
  set ok2 := (RowBudgetSpec.u64MulChecked listSize (u64Nat zb)).2
  set ok3 := (RowBudgetSpec.u64MulChecked numCircuits 34359738368).2
  set ok4 := (RowBudgetSpec.u64AddChecked (RowBudgetSpec.u64MulChecked listSize (u64Nat zb)).1
      (RowBudgetSpec.u64MulChecked numCircuits 34359738368).1).2
  set ok5 := (RowBudgetSpec.u64MulChecked 393216 lenBound).2
  set b1 := if u64Nat (u64BytesOfNat (RowBudgetSpec.u64MulChecked listSize (maxCb - 1)).1) ≤ CompressWrapPure.shardRoundBudget then 1 else 0
  set b2 := if u64Nat (u64BytesOfNat (RowBudgetSpec.u64AddChecked (RowBudgetSpec.u64MulChecked listSize (u64Nat zb)).1 (RowBudgetSpec.u64MulChecked numCircuits 34359738368).1).1) ≤ CompressWrapPure.shardRoundBudget then 1 else 0
  set b3 := if u64Nat (u64BytesOfNat (RowBudgetSpec.u64MulChecked 393216 lenBound).1) ≤ CompressWrapPure.shardRoundBudget then 1 else 0
  have h1 : ok1 ≤ 1 := u64MulChecked_ok_le _ _
  have h2 : ok2 ≤ 1 := u64MulChecked_ok_le _ _
  have h3 : ok3 ≤ 1 := u64MulChecked_ok_le _ _
  have h4 : ok4 ≤ 1 := u64AddChecked_ok_le _ _
  have h5 : ok5 ≤ 1 := u64MulChecked_ok_le _ _
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have p1 : ok1 * ok2 ≤ 1 := Nat.mul_le_mul h1 h2
  have p2 : ok1 * ok2 * ok3 ≤ 1 := Nat.mul_le_mul p1 h3
  have p3 : ok1 * ok2 * ok3 * ok4 ≤ 1 := Nat.mul_le_mul p2 h4
  have p4 : ok1 * ok2 * ok3 * ok4 * ok5 ≤ 1 := Nat.mul_le_mul p3 h5
  have p5 : ok1 * ok2 * ok3 * ok4 * ok5 * b1 ≤ 1 := Nat.mul_le_mul p4 hb1
  have p6 : ok1 * ok2 * ok3 * ok4 * ok5 * b1 * b2 ≤ 1 := Nat.mul_le_mul p5 hb2
  have p7 : ok1 * ok2 * ok3 * ok4 * ok5 * b1 * b2 * b3 ≤ 1 := Nat.mul_le_mul p6 hb3
  have hprod1 : ok1 * ok2 * ok3 * ok4 * ok5 * b1 * b2 * b3 = 1 :=
    natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt32 (by omega))
      (by simpa [natV] using Value.field.inj hfin)
  obtain ⟨q6, hbud3⟩ := bit_mul_eq_one p6 hb3 hprod1
  obtain ⟨q5, hbud2⟩ := bit_mul_eq_one p5 hb2 q6
  obtain ⟨q4, hbud1⟩ := bit_mul_eq_one p4 hb1 q5
  obtain ⟨q3, hok5⟩ := bit_mul_eq_one p3 h5 q4
  obtain ⟨q2, hok4⟩ := bit_mul_eq_one p2 h4 q3
  obtain ⟨q1, hok3⟩ := bit_mul_eq_one p1 h3 q2
  obtain ⟨hok1, hok2⟩ := bit_mul_eq_one h1 h2 q1
  obtain ⟨hlt1, hv1⟩ := u64MulChecked_ok_eq_one hok1
  obtain ⟨_, hv2⟩ := u64MulChecked_ok_eq_one hok2
  obtain ⟨_, hv3⟩ := u64MulChecked_ok_eq_one hok3
  dsimp only [ok4] at hok4
  rw [hv2, hv3] at hok4
  obtain ⟨hlt4, hv4⟩ := u64AddChecked_ok_eq_one hok4
  obtain ⟨hlt5, hv5⟩ := u64MulChecked_ok_eq_one hok5
  dsimp only [b1, b2, b3] at hbud1 hbud2 hbud3
  rw [hv1, u64Nat_ofNat hlt1] at hbud1
  rw [hv2, hv3, hv4, u64Nat_ofNat hlt4] at hbud2
  rw [hv5, u64Nat_ofNat hlt5] at hbud3
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · by_contra hgt; simp [hgt] at hbud1
  · by_contra hgt; simp [hgt] at hbud2
  · by_contra hgt; simp [hgt] at hbud3

private theorem lookup_args_max_sys_obs : ∀ (lks : SysLookupList) {acc : Nat}
    {lp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    acc < 2 ^ 32 → (∀ lk ∈ lks.toL, lk.args.toL.length < 2 ^ 16) →
    RepSysLookupList h lks lp →
    ObsFn W "StarkVerifier::lookup_args_max" [lp, natV acc] h r h' cs →
    h' = h ∧ r = natV (CompressWrapPure.lookupArgsMax lks acc) ∧
      CompressWrapPure.lookupArgsMax lks acc < 2 ^ 32 := by
  intro lks
  induction lks with
  | nil =>
    intro acc lp r h h' cs hacc _ hl ob
    unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_args_max».obs ob with
      ⟨_, hr, hh, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ld, _⟩
    · subst hr; exact ⟨hh, by simp [CompressWrapPure.lookupArgsMax], by simpa [CompressWrapPure.lookupArgsMax] using hacc⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
  | cons lk0 rest0 ih =>
    intro acc lp r h h' cs hacc hargs hl ob
    unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_args_max».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ld, len, fm, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hl ld
    · obtain ⟨⟨av, hmk, _, ha⟩, hrest⟩ := VkDigest.repConsParts hl ld
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨_, rfl⟩ := hmk
      rw [StarkVerifier.fieldLength_name] at len
      unfold RepNatList at ha
      obtain ⟨rfl, rfl⟩ := StarkVerifier.listLength_obs .field ha len
      have hn : lk0.args.toL.length < 2 ^ 16 := hargs lk0 (by simp [SysLookupList.toL])
      rw [show (Value.field ((lk0.args.toL.length : Nat) : F) : SourceValue F) = natV lk0.args.toL.length from rfl] at fm
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hacc (by omega) fm
      rw [← sysLookupNodeEnum_eq] at hrest
      have hargs' : ∀ lk ∈ rest0.toL, lk.args.toL.length < 2 ^ 16 :=
        fun lk hm => hargs lk (by simp [SysLookupList.toL, hm])
      obtain ⟨rfl, hr, hlt⟩ := ih (max_lt hacc (by omega)) hargs' hrest erec
      have hmaxEq : max acc lk0.args.toL.length =
          (if acc < CompressWrapPure.budgetNatListLenAux lk0.args 0 then
            CompressWrapPure.budgetNatListLenAux lk0.args 0 else acc) := by
        rw [CompressWrapPure.budgetNatListLenAux_eq, Nat.add_zero, StarkVerifier.natListLen_toL]
        split_ifs <;> omega
      refine ⟨rfl, ?_, ?_⟩
      · simpa [CompressWrapPure.lookupArgsMax, hmaxEq] using hr
      · simpa [CompressWrapPure.lookupArgsMax, hmaxEq] using hlt

private theorem ite_lt_eq_max (a b : Nat) : (if a < b then b else a) = max a b := by
  split_ifs <;> omega

theorem lookupArgsMax_max_left : ∀ (lks : SysLookupList) (a b : Nat),
    CompressWrapPure.lookupArgsMax lks (max a b) = max a (CompressWrapPure.lookupArgsMax lks b)
  | .nil, _, _ => rfl
  | .cons lk rest, a, b => by
    simp only [CompressWrapPure.lookupArgsMax, ite_lt_eq_max, max_assoc]
    exact lookupArgsMax_max_left rest a (max b (CompressWrapPure.budgetNatListLenAux lk.args 0))

/-- Per-circuit zeta degree upper bound from `(build_degs, build_tdegs)` at trace height `nVal`. -/
def circuitZetaBoundOf (c : SysCircuit) (nVal : Nat) : Nat :=
  let maxD := sysBuildDegsMax c.nodes .nil 0 0
  let maxT := (sysBuildTdegsUncapped c.nodes .nil 0 0).2
  circuitZetaUbNat maxD maxT c.lookupGroupSize (sysQuotientDegreeOf c.maxDegree) nVal

/-- Maximum per-circuit zeta degree bound across `cs` at trace height `nVal`. -/
def circuitsMaxZetaBound : SysCircuitList → Nat → Nat
  | .nil, _ => 0
  | .cons c rest, nVal => max (circuitZetaBoundOf c nVal) (circuitsMaxZetaBound rest nVal)

/-- Maximum per-circuit constraint-plus-stage2 count across `cs`. -/
def circuitsMaxCb : SysCircuitList → Nat
  | .nil => 0
  | .cons c rest => max (c.zeros.toL.length + c.stage2Width) (circuitsMaxCb rest)

/-- Maximum lookup message length (floored at `3`) across `cs`. -/
def circuitsMaxLen : SysCircuitList → Nat
  | .nil => 3
  | .cons c rest => max (CompressWrapPure.lookupArgsMax c.lookups 3) (circuitsMaxLen rest)

private theorem circuitsMaxLen_ge_three : ∀ cs : SysCircuitList, 3 ≤ circuitsMaxLen cs
  | .nil => le_refl _
  | .cons _ rest => Nat.le_trans (circuitsMaxLen_ge_three rest) (le_max_right _ _)

/-- Per-circuit size bounds ensuring all field arithmetic inside `circuits_pinning_stats` fits `< 2^32`. -/
def CircuitStatsSmall (c : SysCircuit) : Prop :=
  c.nodes.toL.length < 2 ^ 32 ∧
  c.lookupGroupSize + 1 < 2 ^ 32 ∧
  c.zeros.toL.length + c.stage2Width < 2 ^ 32 ∧
  ∀ lk ∈ c.lookups.toL, lk.args.toL.length < 2 ^ 16

theorem circuits_pinning_stats_obs : ∀ (cs : SysCircuitList) {nVal maxCb maxLen : Nat}
    {zb : U64Bytes} {cp r : SourceValue F} {h h' : Heap F} {calls : List (Call F)},
    1 ≤ nVal → Canon nVal → U64Ok zb → maxCb < 2 ^ 32 → 3 ≤ maxLen → maxLen < 2 ^ 32 →
    (∀ c ∈ cs.toL, CircuitStatsSmall c) →
    RepSysCircuitList h cs cp →
    ObsFn W "SystemDeserialize::circuits_pinning_stats"
      [cp, natV nVal, u64V zb, natV maxCb, natV maxLen] h r h' calls →
    Heap.Extends h h' ∧ ∃ zbOut ok,
      r = .tuple [u64V zbOut, natV (max maxCb (circuitsMaxCb cs)),
        natV (max maxLen (circuitsMaxLen cs)), natV ok] ∧
      U64Ok zbOut ∧ ok ≤ 1 ∧
      (ok = 1 →
        circuitsMaxZetaBound cs nVal < 2 ^ 64 ∧
        u64Nat zbOut = max (u64Nat zb) (circuitsMaxZetaBound cs nVal)) := by
  intro cs
  induction cs with
  | nil =>
    intro nVal maxCb maxLen zb cp r h h' calls _ _ hzb _ hml3 _ _ hcp ob
    unfold RepSysCircuitList at hcp; rw [sysCircuitNodeEnum_eq] at hcp
    cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::circuits_pinning_stats».obs ob with
    | Nil _ hr hh _ =>
      subst hr hh
      refine ⟨Heap.Extends.refl _, zb, 1, ?_, hzb, le_refl _, fun _ => ⟨by simp [circuitsMaxZetaBound], by simp [circuitsMaxZetaBound]⟩⟩
      simp [circuitsMaxCb, circuitsMaxLen, max_eq_left hml3, natV]
    | Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hcp ld; cases eq
  | cons c rest ih =>
    intro nVal maxCb maxLen zb cp r h h' calls hn1 hn hzb hcb hml3 hml32 hsm hcp ob
    unfold RepSysCircuitList at hcp; rw [sysCircuitNodeEnum_eq] at hcp
    cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::circuits_pinning_stats».obs ob with
    | Nil ld _ _ _ => cases StarkVerifier.repList_nil_inv hcp ld
    | Cons _ _ _ _ _ _ _ _ _ _ _ mD _ mD0 _ _ mT _ mT0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ld hmemD ebd hmemT ebt eqd ezeta emaxZ elenZ haddCb emaxCb elam erec hr hmulOk hh _ =>
      obtain ⟨⟨_, _, _, hmk, hrepN, hrepZ, hrepL, _, hmdC, hkC, _, _, _, hs2wC⟩, hrest⟩ :=
        VkDigest.repConsParts hcp ld
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
      have hsmC : CircuitStatsSmall c := hsm c (by simp [SysCircuitList.toL])
      have hsmR : ∀ c' ∈ rest.toL, CircuitStatsSmall c' :=
        fun c' hm => hsm c' (by simp [SysCircuitList.toL, hm])
      have extD0 : Heap.Extends h mD0 := by rw [hmemD]; exact Heap.Extends.snoc _ _
      have hnilD : RepNatList mD0 .nil (.ptr (.enum «Lists::Node<Field>») h.length) := by
        rw [hmemD]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
      rw [field_zero_natV] at ebd
      obtain ⟨extD, _, hmaxD, _, _, hrD, _, _⟩ :=
        build_degs_obs c.nodes (by have := hsmC.1; omega) hs2wC (by omega)
          (by simp [VkDigest.DegreesSmall, NatList.toL]) (repSysNodeList_mono extD0 hrepN) hnilD ebd
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrD
      obtain ⟨rfl, rfl⟩ := hrD
      have ext1 := extD0.trans extD
      have extT0 : Heap.Extends mD mT0 := by rw [hmemT]; exact Heap.Extends.snoc _ _
      have hnilT : RepNatList mT0 .nil (.ptr (.enum «Lists::Node<Field>») mD.length) := by
        rw [hmemT]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
      rw [field_zero_natV] at ebt
      obtain ⟨extT, hmaxT, _, hrT, _, _⟩ :=
        build_tdegs_obs c.nodes (by have := hsmC.1; omega) (by omega)
          (by simp [VkDigest.DegreesSmall, NatList.toL])
          (repSysNodeList_mono (ext1.trans extT0) hrepN) hnilT ebt
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrT
      obtain ⟨rfl, rfl⟩ := hrT
      have ext2 := ext1.trans (extT0.trans extT)
      obtain ⟨rfl, rfl⟩ := StarkVerifier.quotient_degree_of_refines hmdC eqd.erase
      rw [← sysQuotientDegreeOf_eq] at ezeta
      have hqdLe : sysQuotientDegreeOf c.maxDegree ≤ 32 := by unfold sysQuotientDegreeOf; split_ifs <;> omega
      obtain ⟨rfl, zv, ok1, hrZ, hzvOk, hok1Le, hok1Imp⟩ :=
        circuit_zeta_ub_obs hn1 hn (canon_of_lt32 hmaxD) (canon_of_lt32 hmaxT)
          (canon_of_lt32 hsmC.2.1) (canon_of_lt32 (by omega)) ezeta
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrZ
      obtain ⟨rfl, rfl⟩ := hrZ
      obtain ⟨rfl, rfl⟩ := u64_max_obs hzb hzvOk emaxZ
      rw [StarkVerifier.fieldLength_name] at elenZ
      have hrepZ2 := repNatList_mono ext2 hrepZ
      unfold RepNatList at hrepZ2
      obtain ⟨rfl, rfl⟩ := StarkVerifier.listLength_obs .field hrepZ2 elenZ
      rw [show (Value.field ((c.zeros.toL.length : Nat) : F) : SourceValue F) = natV c.zeros.toL.length from rfl] at haddCb
      obtain rfl := natV_add haddCb
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hcb hsmC.2.2.1 emaxCb
      obtain ⟨rfl, rfl, hlen1Lt⟩ := lookup_args_max_sys_obs c.lookups hml32 hsmC.2.2.2
        (repList_heapMono₂ _ repSysLookup_mono ext2 hrepL) elam
      have hlen1Eq : CompressWrapPure.lookupArgsMax c.lookups maxLen =
          max maxLen (CompressWrapPure.lookupArgsMax c.lookups 3) := by
        rw [← lookupArgsMax_max_left c.lookups maxLen 3, max_eq_left hml3]
      have hlen1Ge3 : 3 ≤ CompressWrapPure.lookupArgsMax c.lookups maxLen := by
        rw [hlen1Eq]; exact Nat.le_trans hml3 (le_max_left _ _)
      rw [← sysCircuitNodeEnum_eq] at hrest
      obtain ⟨extR, zbOut, ok2, hrR, hzbOutOk, hok2Le, hok2Imp⟩ :=
        ih hn1 hn (u64Ok_ofNat _) (max_lt hcb hsmC.2.2.1) hlen1Ge3 hlen1Lt hsmR
          (repSysCircuitList_mono ext2 hrest) erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrR
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrR
      obtain rfl := natV_mul_eq hmulOk
      subst hr hh
      have hprodLe : ok1 * ok2 ≤ 1 := Nat.mul_le_mul hok1Le hok2Le
      refine ⟨ext2.trans extR, zbOut, ok1 * ok2, ?_, hzbOutOk, hprodLe, ?_⟩
      · simp only [circuitsMaxCb, circuitsMaxLen, hlen1Eq, max_assoc]
      · intro hprod1
        obtain ⟨hok1', hok2'⟩ := bit_mul_eq_one hok1Le hok2Le hprod1
        obtain ⟨hz1Lt, hz1Eq⟩ := hok1Imp hok1'
        obtain ⟨hzRLt, hzREq⟩ := hok2Imp hok2'
        have hzbMaxLt : max (u64Nat zb) (u64Nat zv) < 2 ^ 64 := max_lt (u64Nat_lt hzb) (u64Nat_lt hzvOk)
        rw [u64Nat_ofNat hzbMaxLt, hz1Eq] at hzREq
        refine ⟨max_lt hz1Lt hzRLt, ?_⟩
        simp only [circuitsMaxZetaBound, circuitZetaBoundOf]
        rw [hzREq, max_assoc]

private theorem sysCircuitLength_name :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::length<SystemDeserialize::SysCircuit>» =
      (Instance.mk "Lists::length" [.named "SystemDeserialize::SysCircuit" []]).symbol := by
  decide +kernel

/-- **`SystemDeserialize::assert_pinning_ok`** enforces `PinningBudgetOk` at arbitrary Johnson list
size `listSize` (`L = 5, 8, 10`) for `1 ≤ logBlowup ≤ 4`. -/
theorem assert_pinning_ok_obs {cs : SysCircuitList} {lb listSize : Nat}
    {cp r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (hlb1 : 1 ≤ lb) (hlb4 : lb ≤ 4) (hL : Canon listSize)
    (hcsLen : cs.toL.length < 2 ^ 32)
    (hsm : ∀ c ∈ cs.toL, CircuitStatsSmall c)
    (hcp : RepSysCircuitList h cs cp)
    (ob : ObsFn W "SystemDeserialize::assert_pinning_ok" [cp, natV lb, natV listSize] h r h' calls) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      circuitsMaxZetaBound cs (2 ^ (32 - lb)) < 2 ^ 64 ∧
      PinningBudgetOk (circuitsMaxZetaBound cs (2 ^ (32 - lb))) cs.toL.length
        (circuitsMaxCb cs) (circuitsMaxLen cs) listSize := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::assert_pinning_ok».obs ob with
  | run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsub epow estats hok1 elen ebud _ =>
  obtain rfl := VkDigest.subNat (a := 32) (b := lb) (by omega) (by simpa [natV] using hsub)
  obtain ⟨rfl, rfl⟩ := StarkVerifier.pow2_refines_b (32 - lb) (canon_of_lt32 (by omega)) epow
  rw [StarkVerifier.pow2NatExact_eq] at estats
  have hn1 : 1 ≤ 2 ^ (32 - lb) := Nat.one_le_two_pow
  have hn32 : 2 ^ (32 - lb) < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hz64 : (Value.tuple [.field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0] : SourceValue F) =
      u64V u64Zero := by simp [u64V, u64Zero, natV]
  rw [hz64, field_zero_natV, show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at estats
  have hzOk : U64Ok u64Zero := by simp [U64Ok, u64Zero]
  have hzVal : u64Nat u64Zero = 0 := rfl
  obtain ⟨ext, zbOut, ok, hrS, hzbOutOk, hokLe, hokImp⟩ :=
    circuits_pinning_stats_obs cs hn1 (canon_of_lt32 hn32) hzOk (by omega) (by omega) (by omega) hsm hcp estats
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrS
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hrS
  have hokNat : ok = 1 :=
    natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt32 (by omega))
      (by simpa [natV] using Value.field.inj hok1)
  obtain ⟨hzLt, hzEq⟩ := hokImp hokNat
  rw [hzVal, Nat.zero_max] at hzEq
  rw [Nat.zero_max, max_eq_right (circuitsMaxLen_ge_three cs)] at ebud
  rw [sysCircuitLength_name] at elen
  have hcp' := repSysCircuitList_mono ext hcp
  unfold RepSysCircuitList at hcp'
  obtain ⟨rfl, rfl⟩ := StarkVerifier.listLength_obs (.named "SystemDeserialize::SysCircuit" []) hcp' elen
  rw [show (Value.field ((cs.toL.length : Nat) : F) : SourceValue F) = natV cs.toL.length from rfl] at ebud
  have hcbC : Canon (circuitsMaxCb cs) := by
    have hlt : ∀ l : SysCircuitList, (∀ c ∈ l.toL, CircuitStatsSmall c) → circuitsMaxCb l < 2 ^ 32 := by
      intro l; induction l with
      | nil => intro _; simp [circuitsMaxCb]
      | cons c r ih =>
        intro hs
        have h1 := (hs c (by simp [SysCircuitList.toL])).2.2.1
        have h2 := ih (fun c' hm => hs c' (by simp [SysCircuitList.toL, hm]))
        simp only [circuitsMaxCb]; omega
    exact canon_of_lt32 (hlt cs hsm)
  have hlenC : Canon (circuitsMaxLen cs) := by
    have hlam : ∀ (lks : SysLookupList) (acc : Nat), acc < 2 ^ 32 →
        (∀ lk ∈ lks.toL, lk.args.toL.length < 2 ^ 16) → CompressWrapPure.lookupArgsMax lks acc < 2 ^ 32 := by
      intro lks; induction lks with
      | nil => intro _ ha _; exact ha
      | cons lk r ih =>
        intro acc ha hl
        simp only [CompressWrapPure.lookupArgsMax, ite_lt_eq_max,
          CompressWrapPure.budgetNatListLenAux_eq, Nat.add_zero, StarkVerifier.natListLen_toL]
        have h1 := hl lk (by simp [SysLookupList.toL])
        exact ih _ (by omega) (fun x hx => hl x (by simp [SysLookupList.toL, hx]))
    have hlt : ∀ l : SysCircuitList, (∀ c ∈ l.toL, CircuitStatsSmall c) → circuitsMaxLen l < 2 ^ 32 := by
      intro l; induction l with
      | nil => intro _; simp [circuitsMaxLen]
      | cons c r ih =>
        intro hs
        have h1 := hlam c.lookups 3 (by omega) (hs c (by simp [SysCircuitList.toL])).2.2.2
        have h2 := ih (fun c' hm => hs c' (by simp [SysCircuitList.toL, hm]))
        simp only [circuitsMaxLen]; omega
    exact canon_of_lt32 (hlt cs hsm)
  obtain ⟨rfl, hr, hbud⟩ :=
    assert_pinning_budget_obs hzbOutOk (canon_of_lt32 hcsLen) hcbC hlenC hL ebud
  rw [hzEq] at hbud
  exact ⟨ext, hr, hzLt, hbud⟩

/-! ## `read_sys_circuit` and `read_sys_circuits_n` -/

/-- **`read_sys_circuit(s, max_h)`** reads a circuit, its seven transcript limbs, and its pinning
stats `(zdeg, cb, c_len)`, enforcing Vectors A, D, and E (`circuitPlainBoundsOk`,
`prepHeight ≤ maxH`, `NodesConstBigOk`, `circuitZetaBoundOf c maxH < 2^64`). -/
theorem read_sys_circuit_step {maxH : Nat} {l : List UInt8}
    {s x lv s' lpv zdegV cbV clenV : SourceValue F} {h m : Heap F} {cs : List (Call F)}
    (hmaxH1 : 1 ≤ maxH) (hmaxH32 : maxH + 1 < 2 ^ 32) (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_sys_circuit" [s, natV maxH] h
      (.tuple [x, lv, s', lpv, zdegV, cbV, clenV]) m cs) :
    Heap.Extends h m ∧ ∃ c w0 w1 w2 w3 w4 w5 w6 l' lp,
      readSysCircuit (ofBytes l) =
        { ok := 1, val := c, limbs := list7 w0 w1 w2 w3 w4 w5 w6, rest := ofBytes l', prefixLen := lp } ∧
      c.prepHeight ≤ maxH ∧
      circuitPlainBoundsOk c = true ∧
      circuitZetaBoundOf c maxH < 2 ^ 64 ∧
      c.zeros.toL.length + c.stage2Width < 2 ^ 32 ∧
      CompressWrapPure.lookupArgsMax c.lookups 3 < 2 ^ 32 ∧
      RepSysCircuit m c x ∧
      lv = .tuple [u64V w0, u64V w1, u64V w2, u64V w3, u64V w4, u64V w5, u64V w6] ∧
      U64Ok w0 ∧ U64Ok w1 ∧ U64Ok w2 ∧ U64Ok w3 ∧ U64Ok w4 ∧ U64Ok w5 ∧ U64Ok w6 ∧
      Stream m l' s' ∧ lpv = natV lp ∧ Canon lp ∧
      zdegV = u64V (u64BytesOfNat (circuitZetaBoundOf c maxH)) ∧
      cbV = natV (c.zeros.toL.length + c.stage2Width) ∧
      clenV = natV (CompressWrapPure.lookupArgsMax c.lookups 3) := by
  cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuit».obs ev with
  | run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ v_zlqagted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 hmwz_ev hmwz_eq h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      h18 h19 h20 hmaxAdd hmaxLt hmaxLt1 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
      h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 hval_ev hqd_ev hzeta_ev hzeta_ok h42
      hlmax_ev h43 h44 h45 h46 h47 _ =>
  -- widths and the preprocessed height
  obtain ⟨rfl, a0, a1, l1, rfl, rfl, rfl, q1⟩ := vk_u16_limb_step hs h1
  obtain ⟨_, hmw0, rfl⟩ := isZero_natV (canonU16 a0 a1) hmwz_ev
  have hmw : u16 a0 a1 ≠ 0 := hmw0.mp hmwz_eq
  obtain ⟨rfl, c0, c1, l2, rfl, rfl, rfl, q2⟩ := vk_u16_limb_step q1 h2
  obtain ⟨rfl, d0, d1, d2, d3, l3, rfl, rfl, rfl, q3⟩ := vk_u32_limb_step q2 h3
  obtain ⟨rfl, rfl⟩ := isZero_obs h4
  obtain ⟨rfl, rfl⟩ := isZero_obs h5
  have hcph : Canon (le4 d0 d1 d2 d3) := canon_of_lt32 (le4_lt d0 d1 d2 d3)
  have hpz := field_isZero_eq (canonU16 c0 c1) hcph h6
  rw [u64V_limb32] at h7 h9 h12 h15
  obtain rfl := (Except.ok.inj h7).symm
  obtain rfl := (Except.ok.inj h9).symm
  obtain rfl := (Except.ok.inj h12).symm
  obtain rfl := (Except.ok.inj h15).symm
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h8
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h10
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h13
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h16
  obtain rfl := natV_add h11
  obtain rfl := natV_add h14
  obtain rfl := natV_add h17
  simp only [natV, sub_field, Except.ok.injEq] at h18
  subst h18
  simp only [natV, mul_field, Except.ok.injEq] at h19
  subst h19
  have hpopc : Canon (bytePopcount d0.toNat + bytePopcount d1.toNat + bytePopcount d2.toNat +
      bytePopcount d3.toNat) := canon_of_lt32 (by
    have := bytePopcount_le d0.toNat; have := bytePopcount_le d1.toNat
    have := bytePopcount_le d2.toNat; have := bytePopcount_le d3.toNat; omega)
  have hpop1 := le_one_of_mul_pred hpopc (Value.field.inj h20)
  obtain rfl := natV_add_one hmaxAdd
  obtain ⟨hphLtMax, rfl⟩ := lessThanFields_one hcph (canon_of_lt32 hmaxH32) hmaxLt hmaxLt1
  -- degree, lookup group size, node count and lookup prefix
  obtain ⟨rfl, e0, e1, l4, rfl, rfl, rfl, q4⟩ := vk_u16_limb_step q3 h21
  obtain ⟨rfl, kb, l5, rfl, rfl, q5⟩ := vk_tag_step q4 h22
  have hkc : Canon kb.toNat := canon_of_lt32 (by have := kb.toNat_lt; omega)
  obtain ⟨_, hk0, rfl⟩ := isZero_natV hkc h23
  have hk : kb.toNat ≠ 0 := hk0.mp h24
  rw [field_nine_natV] at h25
  obtain ⟨hk9, rfl⟩ := lessThanFields_one hkc (canon_of_lt32 (by omega)) h25 h26
  obtain ⟨rfl, g0, g1, l6, rfl, rfl, q6⟩ := vk_u16_step q5 h27
  obtain ⟨rfl, j0, j1, l7, rfl, rfl, q7⟩ := vk_u16_step q6 h28
  obtain rfl := natV_add_one h29
  obtain ⟨hlp, rfl⟩ := lessThanFields_one (canonU16 j0 j1)
    (canon_of_lt32 (by have := u16_lt g0 g1; omega)) h30 h31
  -- nodes, zero constraints and lookups
  rw [field_zero_natV] at h32 h37
  obtain ⟨ext1, ns, l8, nv, q, hmn, hrbN, _hcbN, hrn, hrepn, q8⟩ :=
    read_nodes_n_obs (u16 g0 g1) (idx := 0) (by have := u16_lt g0 g1; omega)
      (canonU16 c0 c1) (canonU16 a0 a1) q7 h32
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrn
  obtain ⟨rfl, rfl⟩ := hrn
  obtain ⟨rfl, z0, z1, l9, rfl, rfl, q9⟩ := vk_u16_step q8 h33
  obtain ⟨ext2, zs, l10, zv, q', hmz, hrz, hrepz, q10⟩ :=
    read_node_ids_n_obs (u16 z0 z1) (canonU16 z0 z1) q9 h34
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrz
  obtain ⟨rfl, rfl⟩ := hrz
  obtain ⟨rfl, f0, f1, l11, rfl, rfl, q11⟩ := vk_u16_step q10 h35
  obtain ⟨ext3, lks, l12, lkv, q'', hml, hrl, hrepl, q12⟩ :=
    read_sys_lookups_n_obs (u16 f0 f1) (canonU16 f0 f1) q11 h36
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrl
  obtain ⟨rfl, rfl⟩ := hrl
  -- the stage-2 width (computed before `validate_sys_circuit`)
  obtain ⟨rfl, rfl⟩ := lookup_groups_count_obs (u16 f0 f1) (canonU16 f0 f1) (by omega)
    (by have := kb.toNat_lt; omega) h37
  have hgle := lookupGroupsCount_le (u16 f0 f1) 0 kb.toNat
  have hgc : Canon (lookupGroupsCount (u16 f0 f1) 0 kb.toNat) :=
    canon_of_lt32 (by have := u16_lt f0 f1; omega)
  obtain ⟨hgz1, hgz0, rfl⟩ := isZero_natV hgc h38
  have hvgs : v_zlqagted = natV (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) := by
    by_cases hg0 : lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0
    · rw [hgz1.mpr hg0] at h39
      simp only [natV, add_field, Except.ok.injEq] at h39
      rw [← h39]; simp [hg0]
    · rw [hgz0.mpr hg0] at h39
      simp only [natV, add_field, Except.ok.injEq] at h39
      rw [← h39]; simp [hg0]
  rw [hvgs] at h40 h41
  obtain rfl := natV_add h40
  obtain rfl := natV_add h41
  have hgsle : (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) ≤ 65536 := by
    have := u16_lt f0 f1; split <;> omega
  generalize hGS : (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) = GS at *
  -- circuit-graph validation (`validate_sys_circuit`)
  have hnsLen : ns.toL.length = u16 g0 g1 := by
    have := readSysNodesN_len (u16 g0 g1) 0 (ofBytes l7) (by rw [hmn])
    rw [hmn] at this; exact this
  have hwf : NodesWellFormed ns 0 := by
    have := readSysNodesN_wellFormed (u16 g0 g1) 0 (ofBytes l7) (by rw [hmn])
    rw [hmn] at this; exact this
  have hzsLen : zs.toL.length = u16 z0 z1 := by
    have := readNodeIdsN_len (u16 z0 z1) (ofBytes l9) (by rw [hmz])
    rw [hmz] at this; exact this
  have hlksArgs : ∀ lk ∈ lks.toL, lk.args.toL.length < 2 ^ 16 := by
    have := readSysLookupsN_args_lt (u16 f0 f1) (ofBytes l11) (by rw [hml])
    rw [hml] at this; exact this
  obtain ⟨extVal, hrVal, hmaxD, hmaxT, hval1, hbelow, hs2B⟩ :=
    validate_sys_circuit_obs hnsLen (by have := u16_lt g0 g1; omega) hwf (by omega)
      (by have := kb.toNat_lt; omega) (by have := u16_lt e0 e1; omega)
      (canon_of_lt32 (by omega))
      (repSysNodeList_mono (ext2.trans ext3) hrepn) (repNatList_mono ext3 hrepz) hrepl hval_ev
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrVal
  obtain ⟨rfl, rfl⟩ := hrVal
  -- zeta degree upper bound & lookup args max
  obtain ⟨rfl, rfl⟩ := StarkVerifier.quotient_degree_of_refines (canonU16 e0 e1) hqd_ev.erase
  rw [← sysQuotientDegreeOf_eq] at hzeta_ev
  have hqdLe : sysQuotientDegreeOf (u16 e0 e1) ≤ 32 := by unfold sysQuotientDegreeOf; split_ifs <;> omega
  obtain ⟨rfl, zv, okZ, hrZeta, hzvOk, hokZLe, hokZImp⟩ :=
    circuit_zeta_ub_obs hmaxH1 (canon_of_lt32 (by omega)) (canon_of_lt32 hmaxD)
      (canon_of_lt32 hmaxT) (canon_of_lt32 (by omega)) (canon_of_lt32 (by omega)) hzeta_ev
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrZeta
  obtain ⟨rfl, rfl⟩ := hrZeta
  have hokZ1 : okZ = 1 :=
    natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt32 (by omega))
      (by simpa [natV] using Value.field.inj hzeta_ok)
  obtain ⟨hzetaLt, hzetaEq⟩ := hokZImp hokZ1
  have hzvEq : zv = u64BytesOfNat (circuitZetaUbNat (sysBuildDegsMax ns .nil 0 0)
      (sysBuildTdegsUncapped ns .nil 0 0).2 kb.toNat (sysQuotientDegreeOf (u16 e0 e1)) maxH) := by
    rw [← hzetaEq, u64BytesOfNat_u64Nat hzvOk]
  subst hzvEq
  obtain rfl := natV_add h42
  rw [show (Value.field 3 : SourceValue F) = natV 3 by simp [natV]] at hlmax_ev
  obtain ⟨rfl, rfl, hclenLt⟩ := lookup_args_max_sys_obs lks (by omega) hlksArgs
    (repList_heapMono₂ _ repSysLookup_mono extVal hrepl) hlmax_ev
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (by have := u16_lt z0 z1; omega) h43
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (by omega) h44
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (n := kb.toNat) (by have := kb.toNat_lt; omega) h45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h46
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h46
  subst h47
  -- assemble the mirror and admissibility predicates
  have ext := ext1.trans (ext2.trans (ext3.trans extVal))
  have hcolBounds : nodesColBoundsOk (u16 c0 c1) (u16 a0 a1) (GS + GS + GS) ns = true :=
    nodesColBoundsOk_of_parts hwf hrbN hs2B
  refine ⟨ext, SysCircuit.mk ns (u16 g0 g1) zs (u16 e0 e1) lks kb.toNat (u16 a0 a1) (u16 c0 c1)
      (le4 d0 d1 d2 d3) (GS + GS + GS),
    u64BytesOfU32 (u16 z0 z1 + (GS + GS + GS)), limb16 e0 e1, limb32 d0 d1 d2 d3, limb16 c0 c1,
    limb16 a0 a1, u64BytesOfU32 (GS + GS + GS), u64BytesOfU32 kb.toNat, l12, u16 j0 j1, ?_,
    by dsimp; omega, by simp [circuitPlainBoundsOk, hcolBounds, hbelow], hzetaLt,
    by dsimp; rw [hzsLen]; have := u16_lt z0 z1; omega, hclenLt,
    ⟨_, _, _, rfl,
      repSysNodeList_mono (ext2.trans (ext3.trans extVal)) hrepn,
      repNatList_mono (ext3.trans extVal) hrepz,
      repList_heapMono₂ _ repSysLookup_mono extVal hrepl,
      canonU16 g0 g1, canonU16 e0 e1, hkc, canonU16 a0 a1, canonU16 c0 c1, hcph,
      canon_of_lt32 (show GS + GS + GS < 4294967296 by omega)⟩, rfl, ?_, u64Ok_limb16 e0 e1,
    u64Ok_limb32 d0 d1 d2 d3, u64Ok_limb16 c0 c1, u64Ok_limb16 a0 a1, ?_, ?_,
    stream_mono extVal q12, rfl, canonU16 j0 j1, rfl, by rw [hzsLen], rfl⟩
  · have hpz' : (u16 c0 c1 == 0) = (le4 d0 d1 d2 d3 == 0) := by
      by_cases e : u16 c0 c1 = 0
      · simp [e, hpz.mp e]
      · have e' : le4 d0 d1 d2 d3 ≠ 0 := fun e2 => e (hpz.mpr e2)
        simp [e, e']
    have hk9' : ¬ 9 ≤ kb.toNat := by omega
    have hlp' : ¬ u16 g0 g1 < u16 j0 j1 := by omega
    have hpop' : ¬ 1 < bytePopcount d0.toNat + bytePopcount d1.toNat + bytePopcount d2.toNat +
        bytePopcount d3.toNat := by omega
    simp only [readSysCircuit, readU16Limb_bytes, readU32Limb_bytes, readU8_cons,
      readU16LE_bytes, hmn, hmz, hml, limb32]
    simp [hmw, hk, hk9', hlp', hpz', hpop', hval1, list7, hGS]
  · simp only [U64Ok, u64BytesOfU32]; omega
  · simp only [U64Ok, u64BytesOfU32]; omega
  · simp only [U64Ok, u64BytesOfU32]; omega

/-- Parse the circuits together with the valid canonical material supplied to the key hash,
Vector A/D admissibility (`circuitsPlainBoundsOk`, `prepHeight ≤ maxH`), and Vector E running
pinning stats (`circuitsMaxZetaBound`, `circuitsMaxCb`, `circuitsMaxLen`). -/
theorem read_sys_circuits_n_obs : ∀ (c : Nat) {maxH : Nat} {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon c → 1 ≤ maxH → maxH + 1 < 2 ^ 32 → Stream h l s →
    ObsFn W "SystemDeserialize::read_sys_circuits_n" [s, natV c, natV maxH] h r h' cs →
    Heap.Extends h h' ∧ ∃ cl lim l' cv lv q material mp,
      readSysCircuitsN (ofBytes l) c =
        { ok := 1, val := cl, limbs := lim, rest := ofBytes l', material := ⟨true, material⟩ } ∧
      circuitsPlainBoundsOk cl = true ∧
      (∀ circ ∈ cl.toL, circ.prepHeight ≤ maxH) ∧
      circuitsMaxZetaBound cl maxH < 2 ^ 64 ∧
      circuitsMaxCb cl < 2 ^ 32 ∧
      circuitsMaxLen cl < 2 ^ 32 ∧
      r = .tuple [cv, lv, q, mp,
        u64V (u64BytesOfNat (circuitsMaxZetaBound cl maxH)),
        natV (circuitsMaxCb cl), natV (circuitsMaxLen cl)] ∧
      RepSysCircuitList h' cl cv ∧ RepU64List h' lim lv ∧
      Stream h' l' q ∧ RepBytes h' material mp := by
  intro c
  induction c with
  | zero =>
    intro maxH l s r h h' cs _ _ _ hs ev
    cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
    | n0 m1 m2 m3 _ hr h1 h2 h3 hout _ =>
      subst h1 h2 h3 hout hr
      have e1 := Heap.Extends.snoc h
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" [])
      have e2 := Heap.Extends.snoc (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" [])
      have e3 := Heap.Extends.snoc
        (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []] ++
          [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [])
      refine ⟨e1.trans (e2.trans e3), .nil, .nil, l,
        .ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>») h.length,
        .ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>»)
          (h ++ [Value.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []]).length,
        s, .nil,
        .ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
          (h ++ [Value.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []] ++
            [Value.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" []]).length,
        rfl, rfl, by simp [SysCircuitList.toL], by simp [circuitsMaxZetaBound],
        by simp [circuitsMaxCb], by simp [circuitsMaxLen], ?_, ?_, ?_,
        stream_mono (e1.trans (e2.trans e3)) hs, ?_⟩
      · simp [circuitsMaxZetaBound, circuitsMaxCb, circuitsMaxLen, u64V, u64BytesOfNat, natV]
      · unfold RepSysCircuitList
        rw [sysCircuitNodeEnum_eq]
        exact repList_heapMono₂ _ repSysCircuit_mono (e2.trans e3) (repList_nil_snoc _ _ h)
      · unfold RepU64List
        rw [u64NodeEnum_eq]
        exact repList_heapMono₂ _ repU64_mono e3 (repList_nil_snoc _ _ _)
      · exact Refine.StarkVerifier.repBytes_nil_snoc _
    | other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nz _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (by simp) nz
  | succ c ih =>
    intro maxH l s r h h' cs hc hmaxH1 hmaxH32 hs ev
    cases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
    | n0 _ _ _ zero _ _ _ _ _ _ =>
      exact absurd zero (natV_succ_ne_zero hc)
    | other m1 _ xx xl j lpv zdegV cbV clenV m2 _ sub cr lr j2 tp zbR cbR lenR
        lv mp zbOut cbOut lenOut m3 m4 _ m5 _ m6 _ m7 _ m8 _
        _ readRec subOne readRest hr hcons shape encode emaxZ emaxCb emaxLen hout _ =>
      obtain ⟨ext1, cc, w0, w1, w2, w3, w4, w5, w6, l1, lp, hread, hphLe, hplOk, hzLt, hcbLt,
        hlenLt, hcc, rfl, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hnext, rfl, hlp, rfl, rfl, rfl⟩ :=
        read_sys_circuit_step hmaxH1 hmaxH32 hs readRec
      obtain rfl := natV_sub_one subOne
      obtain ⟨ext2, cl, lim, l', cv, lw, q, material, materialV, htail, hplTail, hphTail, hzTailLt,
        hcbTailLt, hlenTailLt, hrTail, hcl, hlw, hq, hmaterial⟩ :=
        ih (Nat.lt_of_succ_lt hc) hmaxH1 hmaxH32 hnext readRest
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrTail
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrTail
      have grow3 : Heap.Extends m2 m3 := ⟨_, hcons⟩
      subst hcons
      obtain ⟨grow4, hshape⟩ := cons_shape7_obs hw0 hw1 hw2 hw3 hw4 hw5 hw6
        (repU64List_mono grow3 hlw) shape
      have grow34 := grow3.trans grow4
      have grow5 := encode.heap_extends
      have ⟨ok, bytes⟩ := Refine.VkDigest.circuit_onto hread hlp (repSysCircuit_mono (ext2.trans grow34) hcc)
        (RepBytes.mono grow34 hmaterial) encode
      obtain ⟨rfl, rfl⟩ := u64_max_obs (u64Ok_ofNat _) (u64Ok_ofNat _) emaxZ
      rw [u64Nat_ofNat hzLt, u64Nat_ofNat hzTailLt] at hr
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hcbLt hcbTailLt emaxCb
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hlenLt hlenTailLt emaxLen
      subst hout hr
      refine ⟨ext1.trans (ext2.trans (grow34.trans grow5)), .cons cc cl,
        u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) lim, l', _, _, _, _, _,
        ?_, by simp [circuitsPlainBoundsOk, hplOk, hplTail], ?_,
        max_lt hzLt hzTailLt, max_lt hcbLt hcbTailLt, max_lt hlenLt hlenTailLt,
        rfl, ?_, repU64List_mono grow5 hshape, stream_mono (grow34.trans grow5) hq, bytes⟩
      · simp [readSysCircuitsN, hread, htail, ok]
      · intro circ hmem
        simp only [SysCircuitList.toL, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact hphLe
        · exact hphTail circ hmem'
      · unfold RepSysCircuitList at hcl ⊢
        rw [sysCircuitNodeEnum_eq] at hcl ⊢
        exact repList_heapMono₂ _ repSysCircuit_mono (grow4.trans grow5)
          (repList_cons_snoc repSysCircuit_mono (repSysCircuit_mono ext2 hcc) hcl)

end Refine.SysDes

namespace Refine.SystemDeserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.SysDes

/-- **`SystemDeserialize::assert_pinning_ok`** refines `PinningBudgetOk` at arbitrary Johnson list
size `listSize` (`L = 5, 8, 10`). -/
theorem assert_pinning_ok_refines {cs : SysCircuitList} {lb listSize : Nat}
    {cp r : SourceValue F} {h h' : Heap F}
    (hlb1 : 1 ≤ lb) (hlb4 : lb ≤ 4) (hL : Canon listSize)
    (hcsLen : cs.toL.length < 2 ^ 32)
    (hsm : ∀ c ∈ cs.toL, CircuitStatsSmall c)
    (hcp : RepSysCircuitList h cs cp)
    (ev : EvalFn W "SystemDeserialize::assert_pinning_ok" [cp, natV lb, natV listSize] h r h') :
    Heap.Extends h h' ∧ r = .field 1 ∧
      circuitsMaxZetaBound cs (2 ^ (32 - lb)) < 2 ^ 64 ∧
      PinningBudgetOk (circuitsMaxZetaBound cs (2 ^ (32 - lb))) cs.toL.length
        (circuitsMaxCb cs) (circuitsMaxLen cs) listSize := by
  obtain ⟨_, ob⟩ := ev.observe
  exact assert_pinning_ok_obs hlb1 hlb4 hL hcsLen hsm hcp ob

end Refine.SystemDeserialize
