import IxCCAiur.Compression.Refine.Aggr.ShapesAxioms
import IxCCAiur.Compression.Refine.Aggr.ShapesWrap
import IxCCAiur.Compression.Refine.Outer.Transfer
import IxCCAiur.Compression.Refine.StarkVerifier.OodU8
import IxCCAiur.Compression.AggregateSpec
import Ix.Cert.MultiStarkSource.Obs.MAggrHint2

/-! # Structural assumption discharge and pair-shape refinement (`Refine.Aggregation`)

This module extends the aggregation-shape refinement stack (`ShapesRep`–`ShapesAxioms`,
`ShapesWrap`) to the structural Merkle-path discharge helpers and the two pair shapes
(`Aggregation::aggr_pair`, shapes `2–5`, and `Aggregation::aggr_pair_structural`, shapes `6–9`),
against the pure mirror `AggregatePure` and its semantic lemmas in `AggregateSpec`:

* **Unconditional bounded-call loaders** (`load_preimage_bounded`, `load_canonical_tree_bounded`,
  `load_optional_tree_bounded`, `assert_axioms_merge_bounded`): replace `ReadByteStreamLeaf`'s
  `l.length ≤ callBound` assumption with `Refine.Outer.read_byte_stream_bounded`
  (`l.length ≤ 8 * callBound + 7` directly from `FieldArgsBounded cs callBound`, matching
  `Refine.Aggr.FixedPair.preimage`).
* **Structural Merkle-path discharge** (`fold_path_refines`, `discharge_choice_refines`,
  `discharge_choice_sound`, `assert_structural_difference_refines`,
  `assert_structural_difference_refines'`, `assert_structural_difference_sound`): refines
  `Aggregation::aggr_fold_path`, `Aggregation::aggr_discharge_choice`, and
  `Aggregation::aggr_assert_structural_difference` to `aggrFoldPath`,
  `aggrVerifyDischargeChoice`, and `aggrAssertStructuralDifference`. Only right-only candidates
  (`source = 2`) may be discharged, and only by a Merkle path reaching `leftRoot` (with final step
  side `1` and sibling `rightRoot`).
* **List-level set corollaries** (`assert_same_list_eq`, `assert_union_sound`,
  `assert_disjoint_sound`, `assert_disjoint_union_sound`, `assert_difference_sound`): expose
  direct `List DigestBytes` membership facts on `RepAL` from `ShapesSets`, `ShapesUnion`, and
  `ShapesDiff`.
* **Pair-shape witnesses, tail refinements, and full refinements** (`FlatPairWitness`,
  `StructuralPairWitness`, `flat_pair_tail_refines`, `structural_pair_tail_refines`,
  `aggr_pair_refines`, `aggr_pair_structural_refines`, `aggr_pair_refines_verify`,
  `aggr_pair_structural_refines_verify`): connect both the post-prefix tail calls (reusable from
  prepared fixed-key worlds via `obs_of_sharedCalls`) and full `ObsFn W` executions of
  `Aggregation::aggr_pair` and `Aggregation::aggr_pair_structural` to `AggregatePure`.
* **Semantic join relations and collision-free digest equality** (`axiomsMerge_sound`,
  `FlatPairWitness.Valid.digestJoinRel`, `FlatPairWitness.Valid.addrJoinRel`,
  `StructuralPairWitness.Valid.digestDischarge`,
  `StructuralPairWitness.Valid.addrStructuralJoinRel`, and Merkle preimage injectivity lemmas under
  finite-table collision-freeness): deliver `_root_.Aggr.JoinRel`,
  `_root_.Aggr.StructuralJoinRel`, and `_root_.Aggr.AxiomMergeRel` directly from the circuit's
  left-to-right tree-order discharge checks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure AggregateSpec
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_mono stream_nil_inv)
open WireBridge (ofBytes)

/-! ## Section 1: List, validity, byte-comparison, and `PathTable` helpers -/

/-- Every 32-byte `Address` converts to a valid mirror `DigestBytes`. -/
private theorem validDigestBytes_addrDB (a : Address) :
    CompressWrapSpec.ValidDigestBytes (addrDB a) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    exact UInt8.toNat_lt _

/-- Any heap-represented address has bytes strictly below `256`. -/
theorem repAddr_valid {h : Heap F} {d : DigestBytes} {v : SourceValue F} (hr : RepAddr h d v) :
    CompressWrapSpec.ValidDigestBytes d := by
  obtain ⟨a, rfl, -⟩ := hr
  exact validDigestBytes_addrDB a

/-- Any heap-represented address list has valid bytes at every element. -/
theorem repAL_valid {h : Heap F} {L : List DigestBytes} {v : SourceValue F} (hr : RepAL h L v) :
    ValidDigestList (ofL L) := by
  induction hr with
  | nil _ => trivial
  | cons _ hd _ ih => exact ⟨repAddr_valid hd, ih⟩

/-- Converting `ofL L` back with `AggregateSpec.digestBytesListToList` is `L`. -/
@[simp] theorem digestBytesListToList_ofL : ∀ L : List DigestBytes,
    digestBytesListToList (ofL L) = L
  | [] => rfl
  | d :: D => by simp [ofL, digestBytesListToList, digestBytesListToList_ofL D]

/-- Membership in `ofL L` under `digestBytesListMem` is standard `List` membership. -/
@[simp] theorem digestBytesListMem_ofL_iff (x : DigestBytes) (L : List DigestBytes) :
    digestBytesListMem x (ofL L) ↔ x ∈ L := by
  simp [digestBytesListMem]

/-- `AggregateSpec.digestBytesListToList` agrees with `DigestBytesList.toL`. -/
theorem digestBytesListToList_eq_toL : ∀ xs : DigestBytesList,
    digestBytesListToList xs = xs.toL
  | .nil => rfl
  | .cons _ rest => by simp [digestBytesListToList, digestBytesListToList_eq_toL rest]

/-- Membership in a `DigestBytesList` agrees with membership in its `.toL`. -/
theorem digestBytesListMem_iff_toL (x : DigestBytes) (xs : DigestBytesList) :
    digestBytesListMem x xs ↔ x ∈ xs.toL := by
  rw [digestBytesListMem, digestBytesListToList_eq_toL]

/-- Extract the optional axioms-tree pointer representation from a represented `CheckEnvCtx` tuple. -/
theorem repCtx_axioms {h : Heap F} {c : CheckEnvCtx} {sv bv av vv : SourceValue F}
    (hc : RepCtx h c (.tuple [sv, bv, av, vv])) : RepOptAddr h c.axioms av := by
  obtain ⟨s, b, o, heq, -, -, ho, -⟩ := hc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
  obtain ⟨-, -, rfl, -⟩ := heq
  exact ho

private theorem eq_of_digestBytesEq_one {a b : DigestBytes} (h : digestBytesEq a b = 1) : a = b := by
  by_contra hne
  simp [digestBytesEq_eq, hne] at h

private theorem ne_of_digestBytesEq_zero {a b : DigestBytes} (h : digestBytesEq a b = 0) : a ≠ b := by
  intro heq
  simp [digestBytesEq_eq, heq] at h

/-- A `{0, 1}` natural represented as `.field 0` is `0`. -/
private theorem eq_zero_of_natV {n : Nat} (hn : n = 0 ∨ n = 1) (e : natV n = .field 0) : n = 0 := by
  rcases hn with rfl | rfl
  · rfl
  · exact absurd (Value.field.inj e) (by simp)

/-- `UInt8::less_than(a, k) = 1` for a byte `a` and literal `k < 256` implies `a.toNat < k`. -/
private theorem u8_lt_of_one {a : UInt8} {k : Nat} (hk : k < 256) {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::less_than" [byteV a, .field (k : F)] h (.field 1) h' cs) :
    h' = h ∧ a.toNat < k := by
  obtain ⟨rfl, x, y, hx, hy, hax, hky, hres⟩ := Refine.StarkVerifier.less_than_spec ob
  have hp : (256 : Nat) ≤ p := by decide
  have hxa : a.toNat = x :=
    byte_of_to_field hx rfl (by simpa using hax)
  have hyk : k = y :=
    natCast_inj (lt_of_lt_of_le hk hp) (lt_of_lt_of_le hy hp) (Value.field.inj hky)
  subst hxa hyk
  refine ⟨rfl, ?_⟩
  by_contra hge
  simp only [hge, ↓reduceIte, Nat.cast_zero, Value.field.injEq] at hres
  exact one_ne_zero hres

/-- `UInt8::less_than(0, a) = 1` for a byte `a` implies `0 < a.toNat`. -/
private theorem u8_zero_lt_of_one {a : UInt8} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::less_than" [.field 0, byteV a] h (.field 1) h' cs) :
    h' = h ∧ 0 < a.toNat := by
  obtain ⟨rfl, x, y, hx, hy, h0x, hay, hres⟩ := Refine.StarkVerifier.less_than_spec ob
  have hp : (256 : Nat) ≤ p := by decide
  have hx0 : 0 = x :=
    natCast_inj (lt_of_lt_of_le (by decide) hp) (lt_of_lt_of_le hx hp)
      (by simpa using Value.field.inj h0x)
  have hya : a.toNat = y :=
    byte_of_to_field hy rfl (by simpa using hay)
  subst hx0 hya
  refine ⟨rfl, ?_⟩
  by_contra hge
  simp only [hge, ↓reduceIte, Nat.cast_zero, Value.field.injEq] at hres
  exact one_ne_zero hres

/-- Subtracting `1` from `natV n` for `1 ≤ n` yields `natV (n - 1)`. -/
private theorem natV_sub_one_eq {n : Nat} (hn : 1 ≤ n) :
    evalBinOp BinOp.sub (natV n) (.field 1) = .ok (natV (n - 1)) := by
  cases n with
  | zero => omega
  | succ k => simp [evalBinOp, natV, Nat.cast_succ]

/-- On valid, strictly sorted lists, `aggrNextAssumption` emits a candidate strictly smaller than
every remaining element of both `lr` and `rr`. -/
theorem aggrNextAssumption_lt_rest {left right : DigestBytesList}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right)
    {cand : DigestBytes} {src : Nat} {lr rr : DigestBytesList}
    (hna : aggrNextAssumption left right = .more cand src lr rr) :
    (∀ x, digestBytesListMem x lr → aggrAddressKey cand < aggrAddressKey x) ∧
    (∀ x, digestBytesListMem x rr → aggrAddressKey cand < aggrAddressKey x) := by
  cases left with
  | nil =>
    cases right with
    | nil => simp [aggrNextAssumption] at hna
    | cons b br =>
      simp only [aggrNextAssumption, NextAssumption.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨(fun _ hx => by cases hx), hsR.1⟩
  | cons a ar =>
    cases right with
    | nil =>
      simp only [aggrNextAssumption, NextAssumption.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨hsL.1, fun _ hx => by cases hx⟩
    | cons b br =>
      unfold aggrNextAssumption at hna
      dsimp only at hna
      by_cases h0 : aggrAddressOrder a b = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, NextAssumption.more.injEq] at hna
        obtain ⟨rfl, -, rfl, rfl⟩ := hna
        have hlt := (aggrAddressOrder_spec hvL.1 hvR.1).1.mp h0
        refine ⟨hsL.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hlt
        · exact Nat.lt_trans hlt (hsR.1 x htl)
      · have h0f : (aggrAddressOrder a b == 0) = false := beq_false_of_ne h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hna
        by_cases h1 : aggrAddressOrder a b = 1
        · simp only [h1, beq_self_eq_true, ↓reduceIte, NextAssumption.more.injEq] at hna
          obtain ⟨rfl, -, rfl, rfl⟩ := hna
          have hab := (aggrAddressOrder_spec hvL.1 hvR.1).2.1.mp h1
          rw [← hab] at hsR
          exact ⟨hsL.1, hsR.1⟩
        · have h1f : (aggrAddressOrder a b == 1) = false := beq_false_of_ne h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte, NextAssumption.more.injEq] at hna
          obtain ⟨rfl, -, rfl, rfl⟩ := hna
          have h2 : aggrAddressOrder a b = 2 := order_eq_two h0 h1
          have hgt := (aggrAddressOrder_spec hvL.1 hvR.1).2.2.mp h2
          refine ⟨fun x hx => ?_, hsR.1⟩
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hgt
          · exact Nat.lt_trans hgt (hsL.1 x htl)

private theorem aggrNextAssumption_sub {left right : DigestBytesList}
    {cand : DigestBytes} {src : Nat} {lr rr : DigestBytesList}
    (hna : aggrNextAssumption left right = .more cand src lr rr) :
    (digestBytesListMem cand left ∨ digestBytesListMem cand right) ∧
    (∀ x, digestBytesListMem x lr → digestBytesListMem x left) ∧
    (∀ x, digestBytesListMem x rr → digestBytesListMem x right) := by
  cases left with
  | nil =>
    cases right with
    | nil => simp [aggrNextAssumption] at hna
    | cons b br =>
      simp only [aggrNextAssumption, NextAssumption.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨.inr List.mem_cons_self, (fun _ h => by cases h),
        (fun _ h => List.mem_cons_of_mem _ h)⟩
  | cons a ar =>
    cases right with
    | nil =>
      simp only [aggrNextAssumption, NextAssumption.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨.inl List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, fun _ h => by cases h⟩
    | cons b br =>
      unfold aggrNextAssumption at hna
      dsimp only at hna
      split_ifs at hna <;> simp only [NextAssumption.more.injEq] at hna <;>
        obtain ⟨rfl, -, rfl, rfl⟩ := hna
      · exact ⟨.inl List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
      · exact ⟨.inl List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h,
          fun _ h => List.mem_cons_of_mem _ h⟩
      · exact ⟨.inr List.mem_cons_self, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩

/-- Prepending a fresh key absent from both `left` and `right` preserves acceptance of
`aggrAssertStructuralDifferenceFuel`. -/
private theorem aggrAssertStructuralDifferenceFuel_cons_fresh :
    ∀ (fuel : Nat) {left right : DigestBytesList} {lRoot rRoot : DigestBytes}
      {output : DigestBytesList} {paths : PathTable} {k : DigestBytes} {bs : ByteList},
      ¬ digestBytesListMem k left → ¬ digestBytesListMem k right →
      aggrAssertStructuralDifferenceFuel fuel left right lRoot rRoot output paths = 1 →
      aggrAssertStructuralDifferenceFuel fuel left right lRoot rRoot output
        (.cons ⟨k, bs⟩ paths) = 1
  | 0, _, _, _, _, _, _, _, _, _, _, hok => by
    simp [aggrAssertStructuralDifferenceFuel] at hok
  | fuel + 1, left, right, lRoot, rRoot, output, paths, k, bs, hkL, hkR, hok => by
    unfold aggrAssertStructuralDifferenceFuel at hok ⊢
    cases hna : aggrNextAssumption left right with
    | done => simpa [hna] using hok
    | more cand src lr rr =>
      simp only [hna] at hok ⊢
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption_sub hna
      have hne : k ≠ cand := by
        rintro rfl
        exact hcmem.elim hkL hkR
      have hlookup : pathTableLookup (.cons ⟨k, bs⟩ paths) cand = pathTableLookup paths cand := by
        simp [pathTableLookup, digestBytesEq_eq, hne]
      have hkLR : ¬ digestBytesListMem k lr := fun h => hkL (hlrSub k h)
      have hkRR : ¬ digestBytesListMem k rr := fun h => hkR (hrrSub k h)
      rw [hlookup]
      by_cases hdc0 : (aggrVerifyDischargeChoice cand src lRoot rRoot
          (pathTableLookup paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc0f : ((aggrVerifyDischargeChoice cand src lRoot rRoot
            (pathTableLookup paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hdc1 : (aggrVerifyDischargeChoice cand src lRoot rRoot
            (pathTableLookup paths cand)).val = 1
        · simp only [hdc1, beq_self_eq_true, ↓reduceIte] at hok ⊢
          exact aggrAssertStructuralDifferenceFuel_cons_fresh fuel hkLR hkRR hok
        · have hdc1f : ((aggrVerifyDischargeChoice cand src lRoot rRoot
              (pathTableLookup paths cand)).val == 1) = false := beq_false_of_ne hdc1
          simp only [hdc1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          cases output with
          | nil => exact hok
          | cons actual outRest =>
            dsimp only at hok ⊢
            by_cases heq : digestBytesEq cand actual = 1
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok ⊢
              exact aggrAssertStructuralDifferenceFuel_cons_fresh fuel hkLR hkRR hok
            · simp [beq_false_of_ne heq] at hok

private theorem aggrAssertStructuralDifferenceFuel_out_sub :
    ∀ (fuel : Nat) {left right : DigestBytesList} {lRoot rRoot : DigestBytes}
      {output : DigestBytesList} {paths : PathTable},
      aggrAssertStructuralDifferenceFuel fuel left right lRoot rRoot output paths = 1 →
      ∀ x, digestBytesListMem x output →
        digestBytesListMem x left ∨ digestBytesListMem x right
  | 0, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifferenceFuel] at hok
  | fuel + 1, left, right, lRoot, rRoot, output, paths, hok => by
    unfold aggrAssertStructuralDifferenceFuel at hok
    cases hna : aggrNextAssumption left right with
    | done =>
      simp only [hna] at hok
      cases output with
      | nil => intro _ hx; cases hx
      | cons _ _ => cases hok
    | more cand src lr rr =>
      simp only [hna] at hok
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption_sub hna
      have hstep : ∀ x, digestBytesListMem x lr ∨ digestBytesListMem x rr →
          digestBytesListMem x left ∨ digestBytesListMem x right :=
        fun x h => h.elim (fun hl => .inl (hlrSub x hl)) (fun hr => .inr (hrrSub x hr))
      by_cases hdc0 : (aggrVerifyDischargeChoice cand src lRoot rRoot
          (pathTableLookup paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc0f : ((aggrVerifyDischargeChoice cand src lRoot rRoot
            (pathTableLookup paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hdc1 : (aggrVerifyDischargeChoice cand src lRoot rRoot
            (pathTableLookup paths cand)).val = 1
        · simp only [hdc1, beq_self_eq_true, ↓reduceIte] at hok
          exact fun x hx => hstep x (aggrAssertStructuralDifferenceFuel_out_sub fuel hok x hx)
        · have hdc1f : ((aggrVerifyDischargeChoice cand src lRoot rRoot
              (pathTableLookup paths cand)).val == 1) = false := beq_false_of_ne hdc1
          simp only [hdc1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            dsimp only at hok
            by_cases heq : digestBytesEq cand actual = 1
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              have hca : cand = actual := eq_of_digestBytesEq_one heq
              subst hca
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact hcmem
              · exact hstep x (aggrAssertStructuralDifferenceFuel_out_sub fuel hok x htl)
            · simp [beq_false_of_ne heq] at hok

/-- `aggrAssertStructuralDifferenceFuel` preserves strict ascending order on its output list
whenever its two input lists are valid and strictly sorted. -/
private theorem aggrAssertStructuralDifferenceFuel_strictSorted :
    ∀ (fuel : Nat) {left right : DigestBytesList} {lRoot rRoot : DigestBytes}
      {output : DigestBytesList} {paths : PathTable},
      ValidDigestList left → ValidDigestList right →
      StrictSorted left → StrictSorted right →
      aggrAssertStructuralDifferenceFuel fuel left right lRoot rRoot output paths = 1 →
      StrictSorted output
  | 0, _, _, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifferenceFuel] at hok
  | fuel + 1, left, right, lRoot, rRoot, output, paths, hvL, hvR, hsL, hsR, hok => by
    unfold aggrAssertStructuralDifferenceFuel at hok
    have hnext := aggrNextAssumption_spec hvL hvR hsL hsR
    cases hna : aggrNextAssumption left right with
    | done =>
      simp only [hna] at hok
      cases output with
      | nil => trivial
      | cons _ _ => cases hok
    | more cand src lr rr =>
      simp only [hna] at hok hnext
      obtain ⟨-, hvlr, hvrr, hslr, hsrr, -, -, -⟩ := hnext
      obtain ⟨hltL, hltR⟩ := aggrNextAssumption_lt_rest hvL hvR hsL hsR hna
      by_cases hdc0 : (aggrVerifyDischargeChoice cand src lRoot rRoot
          (pathTableLookup paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc0f : ((aggrVerifyDischargeChoice cand src lRoot rRoot
            (pathTableLookup paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hdc1 : (aggrVerifyDischargeChoice cand src lRoot rRoot
            (pathTableLookup paths cand)).val = 1
        · simp only [hdc1, beq_self_eq_true, ↓reduceIte] at hok
          exact aggrAssertStructuralDifferenceFuel_strictSorted fuel hvlr hvrr hslr hsrr hok
        · have hdc1f : ((aggrVerifyDischargeChoice cand src lRoot rRoot
              (pathTableLookup paths cand)).val == 1) = false := beq_false_of_ne hdc1
          simp only [hdc1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            dsimp only at hok
            by_cases heq : digestBytesEq cand actual = 1
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              have hca : cand = actual := eq_of_digestBytesEq_one heq
              subst hca
              have hsub := aggrAssertStructuralDifferenceFuel_out_sub fuel hok
              exact ⟨fun b hb => (hsub b hb).elim (hltL b) (hltR b),
                aggrAssertStructuralDifferenceFuel_strictSorted fuel hvlr hvrr hslr hsrr hok⟩
            · simp [beq_false_of_ne heq] at hok

/-- `aggrAssertStructuralDifference` preserves strict ascending order on its output list. -/
theorem aggrAssertStructuralDifference_strictSorted {left right : DigestBytesList}
    {lRoot rRoot : DigestBytes} {output : DigestBytesList} {paths : PathTable}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right)
    (hok : aggrAssertStructuralDifference left right lRoot rRoot output paths = 1) :
    StrictSorted output :=
  aggrAssertStructuralDifferenceFuel_strictSorted _ hvL hvR hsL hsR hok

local macro "fab_sub " h:ident ", " hb:ident : tactic =>
  `(tactic| (exact FieldArgsBounded.mono (fun _ hx => by
    rw [$h:ident]
    repeat first
      | exact hx
      | apply List.mem_cons_of_mem
      | exact List.mem_append_left _ hx
      | apply List.mem_append_right) $hb))

/-! ## Section 2: Unconditional bounded-call loaders (`FieldArgsBounded cs callBound`) -/

/-- **`Aggregation::aggr_load_preimage`** under `FieldArgsBounded cs callBound` (no
`ReadByteStreamLeaf` hypothesis): returns a byte stream of length `≤ 8 * callBound + 7` whose
packed BLAKE3 digest equals `dg`. -/
theorem load_preimage_bounded {dg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r ∧
      dg = digestWV (packDigest (blake3HashBytes (ofBytes l))) := by
  obtain ⟨k, idx, len, v, m1, cs1, vp, m2, cs2, vh, m3, cs3, -, -, ev1, evh, evp, hvp, rfl, rfl,
    hcs⟩ := «Aggregation::aggr_load_preimage».obs ob
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded ev1 (by fab_sub hcs, hb)
  obtain ⟨e2, hpk⟩ := pack_hash_spec hs (lt_of_le_of_lt hll (by decide)) evh.erase evp.erase
  exact ⟨e1.trans e2, l, hll, stream_mono e2 hs, hvp.symm.trans hpk⟩

/-- **`Aggregation::aggr_load_canonical_tree(root)`** under `FieldArgsBounded cs callBound`:
reads bytes accepted by `aggrCheckCanonicalTree d` and returns a `RepAL` of its leaves. -/
theorem load_canonical_tree_bounded {d : DigestBytes} {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAddr h d x)
    (ob : ObsFn W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List DigestBytes),
      aggrCheckCanonicalTree d (ofBytes tb) = ⟨1, ofL L, .nil⟩ ∧ RepAL h' L r := by
  obtain ⟨v0, k, v1, m1, cs1, idx, len, vs, m2, cs2, m3, cs3, tag, body, vt, m4, cs4, m5, cs5,
    leaves, stop, ve, m6, cs6, vss, m7, cs7, vroot, m8, cs8, veq, m9, cs9, ld, atf, -, -, ev, rb,
    tf, e226, pt, lstop, ie, e0, ss, cr, ae, e1, rfl, rfl, hcs⟩ :=
    «Aggregation::aggr_load_canonical_tree».obs ob
  have eA := atf.heap_extends
  obtain ⟨e2, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded ev (by fab_sub hcs, hb)
  obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
  have hb226 : b.toNat = 226 := byte_of_to_field (by decide) rfl (by rw [e226]; simp)
  obtain ⟨e5, L, l', lv, rest, hpar, hv, hL, hrest, -⟩ :=
    parse_tree_body_refines (l1.length + 1) l1 (by omega) hl1 pt
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := stream_nil_inv hrest lstop
  obtain ⟨hve, rfl⟩ := is_empty_addr hL ie
  have hne : L ≠ [] := by
    intro hL0; subst hL0; rw [e0] at hve; simp at hve
  obtain ⟨hsort, rfl⟩ := assert_strict_sorted_refines L hL ss
  obtain ⟨e8, hroot⟩ := canonical_root_refines hne hL cr
  obtain ⟨hreq, rfl⟩ := address_eq_refines hroot (hx.mono (eA.trans (e2.trans (e5.trans e8)))) ae
  subst hreq
  have heq := eq_one_of_natV (digestBytesEq_01 _ _) e1
  refine ⟨eA.trans (e2.trans (e5.trans e8)), b :: l1, L, ?_, repAL_mono e8 hL⟩
  obtain ⟨g, G, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [ofL] at hsort heq hpar ⊢
  unfold aggrCheckCanonicalTree
  rw [readU8_ofBytes_cons]
  simp [hb226, byteListLen_ofBytes, hpar, hsort, heq, WireBridge.ofBytes]

/-- **`Aggregation::aggr_load_optional_tree(o)`** under `FieldArgsBounded cs callBound`:
returns `[]` for `None` and a validated canonical tree for `Some root`. -/
theorem load_optional_tree_bounded {o : OptAddr} {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr h o x)
    (ob : ObsFn W "Aggregation::aggr_load_optional_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List DigestBytes),
      aggrCheckOptionalTree o (ofBytes tb) = ⟨1, ofL L, .nil⟩ ∧ RepAL h' L r := by
  rcases «Aggregation::aggr_load_optional_tree».obs ob with
    ⟨ex, rfl, rfl, -⟩ | ⟨a, cs1, -, ex, lt, hcs⟩
  · subst ex
    obtain rfl := repOptAddr_none_eq hx
    exact ⟨Heap.Extends.snoc _ _, [], [], rfl, repAL_store_nil h⟩
  · subst ex
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    exact load_canonical_tree_bounded hd lt (by fab_sub hcs, hb)

/-- **`Aggregation::aggr_assert_axioms_merge(l, m, o)`** under `FieldArgsBounded cs callBound`:
`aggrAssertAxiomsMerge l m o` accepts on the tree bytes read (empty when the fast path fires). -/
theorem assert_axioms_merge_bounded {l m o : OptAddr} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr h l x)
    (hy : RepOptAddr h m y) (hz : RepOptAddr h o z)
    (ob : ObsFn W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ tl tm to_ : List UInt8,
      aggrAssertAxiomsMerge l m o (ofBytes tl) (ofBytes tm) (ofBytes to_) = 1 := by
  rcases «Aggregation::aggr_assert_axioms_merge».obs ob with
    ⟨v, m1, cs1, ex, ev, hv, rfl, rfl, -⟩ |
    ⟨la, v, m1, cs1, -, ex, ey, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, m1, cs1, v, m2, cs2, -, ex, -, ey, eq1, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, v, m1, cs1, oa, v1, m2, cs2, v2, m3, cs3, v3, m4, cs4, cs5, -, ex, -, ey, eq1, hne, ez,
      t1, t2, t3, un, hcs⟩
  · subst ex hv
    obtain rfl := repOptAddr_none_eq hx
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines hy hz ev
    have h1 := eq_one_of_natV (optAddrEq_01 _ _) hr.symm
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge, h1]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain rfl := repOptAddr_none_eq hy
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines (o := .some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have h1 := eq_one_of_natV (optAddrEq_01 _ _) hr.symm
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge, h1]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr_some_eq hy
    obtain ⟨hr, rfl⟩ := address_eq_refines hd he eq1
    have hde := eq_one_of_natV (digestBytesEq_01 _ _) hr.symm
    obtain ⟨hr2, rfl⟩ := opt_address_eq_refines (o := .some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have h1 := eq_one_of_natV (optAddrEq_01 _ _) hr2.symm
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge, hde, h1]⟩
  · subst ex ey ez
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr_some_eq hy
    obtain ⟨f, rfl, hf⟩ := repOptAddr_some_eq hz
    obtain ⟨hr, rfl⟩ := address_eq_refines hd he eq1
    have hde : digestBytesEq d e ≠ 1 := fun h1 => hne (by rw [hr, h1]; rfl)
    obtain ⟨e1, tl, L, hcl, hL⟩ := load_canonical_tree_bounded hd t1 (by fab_sub hcs, hb)
    obtain ⟨e2, tm, M, hcm, hM⟩ := load_canonical_tree_bounded (he.mono e1) t2 (by fab_sub hcs, hb)
    obtain ⟨e3, to_, O, hco, hO⟩ :=
      load_canonical_tree_bounded (hf.mono (e1.trans e2)) t3 (by fab_sub hcs, hb)
    obtain ⟨hu, rfl⟩ := assert_union_refines' (repAL_mono (e2.trans e3) hL) (repAL_mono e3 hM) hO un
    refine ⟨e1.trans (e2.trans e3), tl, tm, to_, ?_⟩
    simp [aggrAssertAxiomsMerge, hde, hcl, hcm, hco, hu]

/-! ## Section 3: Structural Merkle-path discharge refinement -/

/-- **`Aggregation::aggr_fold_path(hash, remaining, stream)`** on a canonical step count `rem`,
a represented hash `d`, and a byte stream `l` is `aggrFoldPath d rem (ofBytes l)`, in an extension
of the heap. -/
theorem fold_path_refines : ∀ (rem : Nat) {d : DigestBytes} {l : List UInt8}
    {dv sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon rem → RepAddr h d dv → Stream h l sv →
    ObsFn W "Aggregation::aggr_fold_path" [dv, natV rem, sv] h r h' cs →
    Heap.Extends h h' ∧ ∃ (d' : DigestBytes) (l' : List UInt8) (rv sv' : SourceValue F),
      aggrFoldPath d rem (ofBytes l) = ⟨1, d', ofBytes l'⟩ ∧ r = .tuple [rv, sv'] ∧
      RepAddr h' d' rv ∧ Stream h' l' sv'
  | 0, d, l, dv, sv, r, h, h', cs, _, hd, hs, ob => by
    cases «Aggregation::aggr_fold_path».obs ob with
    | n0 _ hr hh _ =>
      subst hr hh
      exact ⟨Heap.Extends.refl _, d, l, dv, sv, rfl, rfl, hd, hs⟩
    | other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ =>
      exact absurd (by simp [natV]) hne
  | rem + 1, d, l, dv, sv, r, h, h', cs, hrem, hd, hs, ob => by
    cases «Aggregation::aggr_fold_path».obs ob with
    | n0 hz _ _ _ =>
      have h0 : rem + 1 = 0 :=
        natCast_inj hrem (show (0 : Nat) < p by decide) (by simpa [natV] using hz)
      cases h0
    | other m1 cs1 xside xs1 vlt m2 cs2 m3 cs3 xsib xs2 vpar m4 cs4 cs5 vrem
        _ rb hlt hvlt ra hseg hsub rec _ =>
      obtain ⟨rfl, -, side, l1, r1, rfl, hv1, hs1⟩ := read_byte_refines hs rb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
      obtain ⟨rfl, rfl⟩ := hv1
      subst hvlt
      obtain ⟨rfl, hsideLt⟩ := u8_lt_of_one (k := 2) (by decide) hlt
      obtain ⟨e3, -, aSib, l2, sib', s2', hrd, hv3, hSib, hs2, -⟩ := read_address_refines hs1 ra
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
      obtain ⟨rfl, rfl⟩ := hv3
      have hsub' := natV_sub_one_eq (n := rem + 1) (by omega)
      rw [hsub'] at hsub
      injection hsub with hvrem
      subst hvrem
      cases hseg with
      | n0 m4' cs4a cs4b tf nh _ =>
        obtain ⟨htf, rfl, -⟩ := to_field_refines tf
        have hs0 : side.toNat = 0 := byte_of_to_field (by decide) rfl htf.symm
        obtain ⟨e4, hPar⟩ := node_hash_refines hSib (hd.mono e3) nh
        obtain ⟨e5, d', l', rv, sv', hfp, hr, hd', hs'⟩ :=
          fold_path_refines rem (Nat.lt_of_succ_lt hrem) hPar (stream_mono e4 hs2)
            (by simpa using rec)
        refine ⟨e3.trans (e4.trans e5), d', l', rv, sv', ?_, hr, hd', hs'⟩
        simp [aggrFoldPath, readU8_ofBytes_cons, hs0, hrd, hfp]
      | other vtf m4' cs4a cs4b tf hne0 nh _ =>
        obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
        have hsne0 : side.toNat ≠ 0 := fun h0 => hne0 (by simp [byteV, h0])
        have hnotge : ¬ (2 ≤ side.toNat) := by omega
        obtain ⟨e4, hPar⟩ := node_hash_refines (hd.mono e3) hSib nh
        obtain ⟨e5, d', l', rv, sv', hfp, hr, hd', hs'⟩ :=
          fold_path_refines rem (Nat.lt_of_succ_lt hrem) hPar (stream_mono e4 hs2)
            (by simpa using rec)
        refine ⟨e3.trans (e4.trans e5), d', l', rv, sv', ?_, hr, hd', hs'⟩
        simp [aggrFoldPath, readU8_ofBytes_cons, hnotge, hsne0, hrd, hfp]

/-- **`Aggregation::aggr_discharge_choice(candidate, source, left_root, right_root)`** under
`FieldArgsBounded cs callBound`: reads choice bytes `cb` from channel 6 accepted by
`aggrVerifyDischargeChoice cand src leftRoot rightRoot (ofBytes cb)`, returning `0` (carry) or
`1` (discharge). -/
theorem discharge_choice_refines {cand leftRoot rightRoot : DigestBytes} {src : Nat}
    {cv lv rv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsrc : Canon src) (hc : RepAddr h cand cv)
    (hl : RepAddr h leftRoot lv) (hr : RepAddr h rightRoot rv)
    (ob : ObsFn W "Aggregation::aggr_discharge_choice" [cv, natV src, lv, rv] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cb : List UInt8) (v : Nat),
      (v = 0 ∨ v = 1) ∧ r = natV v ∧
      aggrVerifyDischargeChoice cand src leftRoot rightRoot (ofBytes cb) = ⟨1, v, .nil⟩ := by
  cases «Aggregation::aggr_discharge_choice».obs ob with
  | n0 k vatf m1 cs1 vcand xidx xlen vstr m2 cs2 m3 cs3 xch xrest vlt m4 cs4 m5 cs5
      _ atf _ _ rbs rb hlt hvlt tf lnil hret hh hcs =>
    have e1 := atf.heap_extends
    obtain ⟨e2, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded rbs (by fab_sub hcs, hb)
    obtain ⟨rfl, -, ch, l1, r1, rfl, hv1, hs1⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
    obtain ⟨rfl, rfl⟩ := hv1
    subst hvlt hret hh
    obtain ⟨rfl, hchLt⟩ := u8_lt_of_one (k := 2) (by decide) hlt
    obtain ⟨htf, rfl, -⟩ := to_field_refines tf
    have hch0 : ch.toNat = 0 := byte_of_to_field (by decide) rfl htf.symm
    obtain rfl := stream_nil_inv hs1 lnil
    refine ⟨e1.trans e2, [ch], 0, .inl rfl, rfl, ?_⟩
    have h0 : ofBytes ([] : List UInt8) = .nil := rfl
    unfold aggrVerifyDischargeChoice
    rw [readU8_ofBytes_cons]
    simp [hch0, h0]
  | other k vatf m1 cs1 vcand xidx xlen vstr m2 cs2 m3 cs3 xch xrest vlt m4 cs4 vtf m5 cs5
      m6 cs6 xcnt xpath vlt0 m7 cs7 vlt65 m8 cs8 m9 cs9 vlh vrem m10 cs10 xcntf m11 cs11
      xact xlast m12 cs12 xlside xs1 m13 cs13 xlsib xstop vlstf m14 cs14 veqr m15 cs15
      veql m16 cs16
      _ atf _ _ rbs rb hlt hvlt tf hne0 rb2 hlt0 hvlt0 hlt65 hvlt65 lh tfc hsub fp
      rb3 ra lstop hsrc2 tfls hvls eqr hveqr eql hveql hret hh hcs =>
    have e1 := atf.heap_extends
    obtain ⟨e2, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded rbs (by fab_sub hcs, hb)
    obtain ⟨rfl, -, ch, l1, r1, rfl, hv1, hs1⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
    obtain ⟨rfl, rfl⟩ := hv1
    subst hvlt
    obtain ⟨rfl, hchLt⟩ := u8_lt_of_one (k := 2) (by decide) hlt
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    have hchNe0 : ch.toNat ≠ 0 := fun h0 => hne0 (by simp [byteV, h0])
    have hch1 : ch.toNat = 1 := by omega
    obtain ⟨rfl, -, cnt, l2, r2, rfl, hv2, hs2⟩ := read_byte_refines hs1 rb2
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv2
    obtain ⟨rfl, rfl⟩ := hv2
    subst hvlt0 hvlt65
    obtain ⟨rfl, hcntPos⟩ := u8_zero_lt_of_one hlt0
    obtain ⟨rfl, hcntLt⟩ := u8_lt_of_one (k := 65) (by decide) hlt65
    have e12 := e1.trans e2
    obtain ⟨eLh, hLh⟩ := leaf_hash_refines (hc.mono e12) lh
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tfc
    have hcntSub : evalBinOp BinOp.sub (byteV cnt) (.field 1) = .ok (natV (cnt.toNat - 1)) := by
      simpa [byteV, natV] using natV_sub_one_eq hcntPos
    rw [hcntSub] at hsub
    injection hsub with hvrem
    subst hvrem
    have hremCanon : Canon (cnt.toNat - 1) := lt_of_lt_of_le (by omega) (by decide : 65 ≤ p)
    obtain ⟨eFp, dAct, l3, act', last', hfp, hvfp, hAct, hs3⟩ :=
      fold_path_refines (cnt.toNat - 1) hremCanon hLh (stream_mono eLh hs2) fp
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvfp
    obtain ⟨rfl, rfl⟩ := hvfp
    obtain ⟨rfl, -, lside, l4, r4, rfl, hv3, hs4⟩ := read_byte_refines hs3 rb3
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
    obtain ⟨rfl, rfl⟩ := hv3
    obtain ⟨eRa, -, aLsib, l5, lsib', stop', hrd, hv4, hLsib, hs5, -⟩ :=
      read_address_refines hs4 ra
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv4
    obtain ⟨rfl, rfl⟩ := hv4
    obtain rfl := stream_nil_inv hs5 lstop
    have hsrcEq : src = 2 :=
      natCast_inj hsrc (show (2 : Nat) < p by decide) (by simpa [natV] using hsrc2)
    subst hvls
    obtain ⟨htfls, rfl, -⟩ := to_field_refines tfls
    have hls1 : lside.toNat = 1 := byte_of_to_field (by decide) rfl htfls.symm
    have eAll := e12.trans (eLh.trans (eFp.trans eRa))
    obtain ⟨hrEq, rfl⟩ := address_eq_refines hLsib (hr.mono eAll) eqr
    have heqr1 : digestBytesEq (addrDB aLsib) rightRoot = 1 :=
      eq_one_of_natV (digestBytesEq_01 _ _) (hrEq.symm.trans hveqr)
    obtain ⟨hlEq, rfl⟩ := address_eq_refines (hAct.mono eRa) (hl.mono eAll) eql
    have heql1 : digestBytesEq dAct leftRoot = 1 :=
      eq_one_of_natV (digestBytesEq_01 _ _) (hlEq.symm.trans hveql)
    subst hret hh
    have hcntNe0 : cnt.toNat ≠ 0 := by omega
    have hcntNotGe : ¬ (65 ≤ cnt.toNat) := by omega
    refine ⟨eAll, ch :: cnt :: l2, 1, .inr rfl, rfl, ?_⟩
    have h0 : ofBytes ([] : List UInt8) = .nil := rfl
    unfold aggrVerifyDischargeChoice
    simp [readU8_ofBytes_cons, hch1, hcntNe0, hcntNotGe, hfp, hrd, h0, hsrcEq, hls1, heqr1, heql1]

/-- Semantic soundness of **`Aggregation::aggr_discharge_choice`**: it returns either `0` (carry)
or `1` (discharge), and a discharge guarantees `src = 2` (right-only; never left-only `0` or
shared `1`) together with a Merkle path from `aggrLeafHash cand` to `leftRoot` whose leaf and
internal-node preimages lie in `aggrDischargeChoicePreimages cand (ofBytes cb)`. -/
theorem discharge_choice_sound {cand leftRoot rightRoot : DigestBytes} {src : Nat}
    {cv lv rv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsrc : Canon src) (hc : RepAddr h cand cv)
    (hl : RepAddr h leftRoot lv) (hr : RepAddr h rightRoot rv)
    (ob : ObsFn W "Aggregation::aggr_discharge_choice" [cv, natV src, lv, rv] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧
      (r = .field 0 ∨
        (r = .field 1 ∧ src = 2 ∧ AggrMerklePathTo leftRoot (aggrLeafHash cand) ∧
          ∃ cb : List UInt8,
            aggrLeafPreimage cand ∈ aggrDischargeChoicePreimages cand (ofBytes cb) ∧
            AggrMerklePathToOn (aggrDischargeChoicePreimages cand (ofBytes cb))
              leftRoot (aggrLeafHash cand))) := by
  obtain ⟨ext, cb, v, hv, hrV, hdc⟩ := discharge_choice_refines hsrc hc hl hr ob hb
  refine ⟨ext, ?_⟩
  rcases hv with rfl | rfl
  · exact .inl (by simpa [natV] using hrV)
  · have hok : (aggrVerifyDischargeChoice cand src leftRoot rightRoot (ofBytes cb)).ok = 1 := by
      simp [hdc]
    have hs := aggrVerifyDischargeChoice_sound cand src leftRoot rightRoot (ofBytes cb) hok
    have hsOn := aggrVerifyDischargeChoice_soundOn cand src leftRoot rightRoot (ofBytes cb) hok
      (preimagesIn_refl _)
    simp only [hdc] at hs hsOn
    rcases hs with h0 | ⟨-, hsrc2, hp⟩
    · cases h0
    rcases hsOn with h0 | ⟨-, hleaf, -, hpOn⟩
    · cases h0
    exact .inr ⟨by simpa [natV] using hrV, hsrc2, hp, cb, hleaf, hpOn⟩

/-- **`Aggregation::aggr_assert_structural_difference`** on represented strictly sorted assumption
lists refines `aggrAssertStructuralDifferenceFuel` at every fuel above `L.length + M.length`, for
an explicit witness `paths : PathTable` built from the channel-6 choices read on the run. -/
theorem assert_structural_difference_refines : ∀ (n : Nat) (L M O : List DigestBytes)
    {leftRoot rightRoot : DigestBytes} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL h L x → RepAL h M y →
    RepAddr h leftRoot lr → RepAddr h rightRoot rr → RepAL h O o →
    StrictSorted (ofL L) → StrictSorted (ofL M) →
    ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ paths : PathTable,
      aggrAssertStructuralDifferenceFuel n (ofL L) (ofL M) leftRoot rightRoot (ofL O) paths = 1
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _, _ => by omega
  | n + 1, L, M, O, leftRoot, rightRoot, x, y, lr, rr, o, r, h, h', cs,
      hn, hx, hy, hl, hr, ho, hsL, hsR, ob, hb => by
    cases «Aggregation::aggr_assert_structural_difference».obs ob with
    | Done m cs1 nx ld _ hh _ =>
      subst hh
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      obtain rfl := repAL_nil ho ld
      refine ⟨Heap.Extends.refl _, .nil, ?_⟩
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [aggrAssertStructuralDifferenceFuel, hgN, ofL]
      | more c s lr' rr' =>
        obtain ⟨_, _, _, he, -⟩ := hN
        simp [nextEnum] at he
    | More_n1 m1 cs1 cand src lrV rrV m2 cs2 cs3 nx dc rec hcs =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [RepNext, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv', rv', he, hc, hlr, hrr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hsCanon : Canon s := lt_of_le_of_lt (next_src_le L M hgN) (by decide)
        obtain ⟨eDc, cb, v, hv01, hfv, hdc⟩ :=
          discharge_choice_refines hsCanon hc hl hr dc (by fab_sub hcs, hb)
        have hv1 : v = 1 := eq_one_of_natV hv01 hfv.symm
        subst hv1
        have hvL := repAL_valid hx
        have hvR := repAL_valid hy
        have hnext := aggrNextAssumption_spec hvL hvR hsL hsR
        rw [hgN] at hnext
        obtain ⟨-, -, -, hslr, hsrr, -, -, -⟩ := hnext
        have hlen := next_len L M hgN
        obtain ⟨eRec, paths, hrec⟩ := assert_structural_difference_refines n lr'.toL rr'.toL O
          (by omega) (repAL_mono eDc hlr) (repAL_mono eDc hrr)
          (hl.mono eDc) (hr.mono eDc) (repAL_mono eDc ho)
          (by simpa using hslr) (by simpa using hsrr) rec (by fab_sub hcs, hb)
        simp only [ofL_toL] at hrec
        obtain ⟨hltL, hltR⟩ := aggrNextAssumption_lt_rest hvL hvR hsL hsR hgN
        have hfresh := aggrAssertStructuralDifferenceFuel_cons_fresh n (k := c) (bs := ofBytes cb)
          (fun hm => Nat.lt_irrefl _ (hltL c hm)) (fun hm => Nat.lt_irrefl _ (hltR c hm)) hrec
        refine ⟨eDc.trans eRec, .cons ⟨c, ofBytes cb⟩ paths, ?_⟩
        unfold aggrAssertStructuralDifferenceFuel
        simp [hgN, pathTableLookup, digestBytesEq_eq, hdc, hfresh]
    | More_other m1 cs1 cand src lrV rrV vdc m2 cs2 act orest veq m3 cs3 cs4
        nx dc hne1 ld aeq hveq rec hcs =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [RepNext, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv', rv', he, hc, hlr, hrr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hsCanon : Canon s := lt_of_le_of_lt (next_src_le L M hgN) (by decide)
        obtain ⟨eDc, cb, v, hv01, rfl, hdc⟩ :=
          discharge_choice_refines hsCanon hc hl hr dc (by fab_sub hcs, hb)
        have hv0 : v = 0 := hv01.resolve_right fun h1 => hne1 (by simp [natV, h1])
        subst hv0
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons (repAL_mono eDc ho) ld
        obtain ⟨rfl, rfl⟩ := address_eq_refines (hc.mono eDc) hg aeq
        have heq1 := eq_one_of_natV (digestBytesEq_01 _ _) hveq
        have hvL := repAL_valid hx
        have hvR := repAL_valid hy
        have hnext := aggrNextAssumption_spec hvL hvR hsL hsR
        rw [hgN] at hnext
        obtain ⟨-, -, -, hslr, hsrr, -, -, -⟩ := hnext
        have hlen := next_len L M hgN
        obtain ⟨eRec, paths, hrec⟩ := assert_structural_difference_refines n lr'.toL rr'.toL G
          (by omega) (repAL_mono eDc hlr) (repAL_mono eDc hrr)
          (hl.mono eDc) (hr.mono eDc) hG
          (by simpa using hslr) (by simpa using hsrr) rec (by fab_sub hcs, hb)
        simp only [ofL_toL] at hrec
        obtain ⟨hltL, hltR⟩ := aggrNextAssumption_lt_rest hvL hvR hsL hsR hgN
        have hfresh := aggrAssertStructuralDifferenceFuel_cons_fresh n (k := c) (bs := ofBytes cb)
          (fun hm => Nat.lt_irrefl _ (hltL c hm)) (fun hm => Nat.lt_irrefl _ (hltR c hm)) hrec
        have hcg : c = g := eq_of_digestBytesEq_one heq1
        subst hcg
        refine ⟨eDc.trans eRec, .cons ⟨c, ofBytes cb⟩ paths, ?_⟩
        unfold aggrAssertStructuralDifferenceFuel
        simp [hgN, pathTableLookup, digestBytesEq_eq, hdc, ofL, hfresh]

/-- **`Aggregation::aggr_assert_structural_difference` refines
`aggrAssertStructuralDifference`.** -/
theorem assert_structural_difference_refines' {L M O : List DigestBytes}
    {leftRoot rightRoot : DigestBytes} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hx : RepAL h L x) (hy : RepAL h M y)
    (hl : RepAddr h leftRoot lr) (hr : RepAddr h rightRoot rr) (ho : RepAL h O o)
    (hsL : StrictSorted (ofL L)) (hsR : StrictSorted (ofL M))
    (ob : ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ paths : PathTable,
      aggrAssertStructuralDifference (ofL L) (ofL M) leftRoot rightRoot (ofL O) paths = 1 := by
  unfold aggrAssertStructuralDifference
  rw [listLen_ofL, listLen_ofL]
  exact assert_structural_difference_refines _ L M O (by omega) hx hy hl hr ho hsL hsR ob hb

/-- Direct list-level soundness of **`Aggregation::aggr_assert_structural_difference`**:
left assumptions are preserved (`L ⊆ O`), every dropped right assumption has a table-scoped
Merkle path from `aggrLeafHash a` to `leftRoot` (and an unscoped `AggrMerklePathTo`), every output
assumption comes from `L` or `M`, and `O` is strictly sorted. -/
theorem assert_structural_difference_sound {L M O : List DigestBytes}
    {leftRoot rightRoot : DigestBytes} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hx : RepAL h L x) (hy : RepAL h M y)
    (hl : RepAddr h leftRoot lr) (hr : RepAddr h rightRoot rr) (ho : RepAL h O o)
    (hsL : StrictSorted (ofL L)) (hsR : StrictSorted (ofL M))
    (ob : ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ paths : PathTable,
      aggrAssertStructuralDifference (ofL L) (ofL M) leftRoot rightRoot (ofL O) paths = 1 ∧
      StrictSorted (ofL O) ∧
      (∀ a ∈ L, a ∈ O) ∧
      (∀ a ∈ M, a ∉ O →
        AggrMerklePathTo leftRoot (aggrLeafHash a) ∧
        aggrLeafPreimage a ∈ aggrPathTablePreimages paths ∧
        AggrMerklePathToOn (aggrPathTablePreimages paths) leftRoot (aggrLeafHash a)) ∧
      (∀ a ∈ O, a ∈ L ∨ a ∈ M) := by
  obtain ⟨ext, paths, hok⟩ := assert_structural_difference_refines' hx hy hl hr ho hsL hsR ob hb
  have hvL := repAL_valid hx
  have hvR := repAL_valid hy
  have hsO := aggrAssertStructuralDifference_strictSorted hvL hvR hsL hsR hok
  obtain ⟨hLp, hDr, hSub⟩ := aggrAssertStructuralDifference_sound hvL hvR hsL hsR hok
  obtain ⟨-, hDrOn, -⟩ :=
    aggrAssertStructuralDifference_soundOn hvL hvR hsL hsR (preimagesIn_refl _) hok
  refine ⟨ext, paths, hok, hsO,
    fun a ha => (digestBytesListMem_ofL_iff a O).mp (hLp a ((digestBytesListMem_ofL_iff a L).mpr ha)),
    fun a ha hna => ?_,
    fun a ha => by
      rcases hSub a ((digestBytesListMem_ofL_iff a O).mpr ha) with h1 | h2
      · exact .inl ((digestBytesListMem_ofL_iff a L).mp h1)
      · exact .inr ((digestBytesListMem_ofL_iff a M).mp h2)⟩
  have ha' := (digestBytesListMem_ofL_iff a M).mpr ha
  have hna' : ¬ digestBytesListMem a (ofL O) := fun hm =>
    hna ((digestBytesListMem_ofL_iff a O).mp hm)
  obtain ⟨hleaf, hpOn⟩ := hDrOn a ha' hna'
  exact ⟨hDr a ha' hna', hleaf, hpOn⟩

/-! ### List-level corollaries for the flat set helpers (`ShapesSets`, `ShapesUnion`, `ShapesDiff`) -/

/-- `Aggregation::aggr_assert_same_list` forces `L = M` with no allocation. -/
theorem assert_same_list_eq {L M : List DigestBytes} {x y r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y)
    (ob : ObsFn W "Aggregation::aggr_assert_same_list" [x, y] h r h' cs) :
    L = M ∧ h' = h := by
  obtain ⟨hs, hh⟩ := assert_same_list_refines L hx hy ob
  have heq := (aggrAssertSameList_eq_one_iff (ofL L) (ofL M)).mp hs
  exact ⟨by simpa using congrArg DigestBytesList.toL heq, hh⟩

/-- `Aggregation::aggr_assert_union` ensures `O` contains exactly the elements of `L` and `M`. -/
theorem assert_union_sound {L M O : List DigestBytes} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y) (hz : RepAL h O z)
    (ob : ObsFn W "Aggregation::aggr_assert_union" [x, y, z] h r h' cs) :
    (∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M) ∧ h' = h := by
  obtain ⟨hu, hh⟩ := assert_union_refines' hx hy hz ob
  have h := aggrAssertUnion_sound (repAL_valid hx) (repAL_valid hy) hu
  exact ⟨fun a => by simpa [digestBytesListMem_ofL_iff] using h a, hh⟩

/-- `Aggregation::aggr_assert_disjoint` ensures strictly sorted `L` and `M` are disjoint. -/
theorem assert_disjoint_sound {L M : List DigestBytes} {x y r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y)
    (hsL : StrictSorted (ofL L)) (hsM : StrictSorted (ofL M))
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint" [x, y] h r h' cs) :
    (∀ a ∈ L, a ∉ M) ∧ h' = h := by
  obtain ⟨hd, hh⟩ := assert_disjoint_refines' hx hy ob
  have h := aggrAssertDisjoint_sound (repAL_valid hx) (repAL_valid hy) hsL hsM hd
  exact ⟨(fun a ha => by
    simpa [digestBytesListMem_ofL_iff] using h a ((digestBytesListMem_ofL_iff a L).mpr ha)), hh⟩

/-- `Aggregation::aggr_assert_disjoint_union` ensures strictly sorted `L` and `M` are disjoint and
`O` is their union. -/
theorem assert_disjoint_union_sound {L M O : List DigestBytes} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y) (hz : RepAL h O z)
    (hsL : StrictSorted (ofL L)) (hsM : StrictSorted (ofL M))
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint_union" [x, y, z] h r h' cs) :
    (∀ a ∈ L, a ∉ M) ∧ (∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M) ∧ h' = h := by
  obtain ⟨hdu, hh⟩ := assert_disjoint_union_refines' hx hy hz ob
  obtain ⟨hd, hu⟩ := aggrAssertDisjointUnion_sound (repAL_valid hx) (repAL_valid hy) hsL hsM hdu
  exact ⟨(fun a ha => by
      simpa [digestBytesListMem_ofL_iff] using hd a ((digestBytesListMem_ofL_iff a L).mpr ha)),
    (fun a => by simpa [digestBytesListMem_ofL_iff] using hu a), hh⟩

/-- `Aggregation::aggr_assert_difference` ensures unidirectional discharge: `L ⊆ O`,
`M \ O ⊆ S`, and `O ⊆ L ∪ M`, with no allocation. -/
theorem assert_difference_sound {L M S O : List DigestBytes} {x y z o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y)
    (hz : RepAL h S z) (ho : RepAL h O o)
    (hsL : StrictSorted (ofL L)) (hsM : StrictSorted (ofL M)) (hsS : StrictSorted (ofL S))
    (ob : ObsFn W "Aggregation::aggr_assert_difference" [x, y, z, o] h r h' cs) :
    (∀ a ∈ L, a ∈ O) ∧ (∀ a ∈ M, a ∉ O → a ∈ S) ∧ (∀ a ∈ O, a ∈ L ∨ a ∈ M) ∧ h' = h := by
  obtain ⟨hd, hh⟩ := assert_difference_refines' hx hy hz ho ob
  obtain ⟨hLp, hRd, hSub⟩ := aggrAssertDifferenceFuel_sound _ (ofL L) (ofL M) (ofL S) (ofL O)
    (repAL_valid hx) (repAL_valid hy) (repAL_valid hz) hsL hsM hsS hd
  exact ⟨fun a ha => by simpa using hLp a (by simpa using ha),
    fun a ha hna => by simpa using hRd a (by simpa using ha) (by simpa using hna),
    fun a ha => by simpa using hSub a (by simpa using ha), hh⟩

/-! ## Section 4: Pair witnesses, tail refinements, and full pair refinements -/

/-- Tree-byte and leaf-list witness recovered from an execution of `Aggregation::aggr_pair`. -/
structure FlatPairWitness where
  leftAxBytes : List UInt8
  rightAxBytes : List UInt8
  outAxBytes : List UInt8
  leftSubjBytes : List UInt8
  rightSubjBytes : List UInt8
  leftAsmBytes : List UInt8
  rightAsmBytes : List UInt8
  outSubjBytes : List UInt8
  outAsmBytes : List UInt8
  leftSubjects : List DigestBytes
  rightSubjects : List DigestBytes
  leftAssumptions : List DigestBytes
  rightAssumptions : List DigestBytes
  outSubjects : List DigestBytes
  outAssumptions : List DigestBytes
  deriving BEq, DecidableEq, Repr

/-- Tree-byte, leaf-list, and discharge-path witness recovered from an execution of
`Aggregation::aggr_pair_structural`. -/
structure StructuralPairWitness where
  leftAxBytes : List UInt8
  rightAxBytes : List UInt8
  outAxBytes : List UInt8
  leftAsmBytes : List UInt8
  rightAsmBytes : List UInt8
  outAsmBytes : List UInt8
  leftAssumptions : List DigestBytes
  rightAssumptions : List DigestBytes
  outAssumptions : List DigestBytes
  paths : PathTable
  deriving BEq, DecidableEq, Repr

/-- All pure mirror checks verified by `Aggregation::aggr_pair` on parsed claims `pL`, `pR`, `pO`. -/
structure FlatPairWitness.Valid (pL pR pO : ParseCheckEnvOut) (w : FlatPairWitness) : Prop where
  sameBaseLR : aggrAssertSameContextBase pL.ctx pR.ctx = 1
  sameBaseLO : aggrAssertSameContextBase pL.ctx pO.ctx = 1
  axiomsMerge : aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
    (ofBytes w.leftAxBytes) (ofBytes w.rightAxBytes) (ofBytes w.outAxBytes) = 1
  leftSubj : aggrCheckCanonicalTree pL.root (ofBytes w.leftSubjBytes) =
    ⟨1, ofL w.leftSubjects, .nil⟩
  rightSubj : aggrCheckCanonicalTree pR.root (ofBytes w.rightSubjBytes) =
    ⟨1, ofL w.rightSubjects, .nil⟩
  leftAsm : aggrCheckOptionalTree pL.assumptions (ofBytes w.leftAsmBytes) =
    ⟨1, ofL w.leftAssumptions, .nil⟩
  rightAsm : aggrCheckOptionalTree pR.assumptions (ofBytes w.rightAsmBytes) =
    ⟨1, ofL w.rightAssumptions, .nil⟩
  outSubj : aggrCheckCanonicalTree pO.root (ofBytes w.outSubjBytes) =
    ⟨1, ofL w.outSubjects, .nil⟩
  outAsm : aggrCheckOptionalTree pO.assumptions (ofBytes w.outAsmBytes) =
    ⟨1, ofL w.outAssumptions, .nil⟩
  disjointL : aggrAssertDisjoint (ofL w.leftSubjects) (ofL w.leftAssumptions) = 1
  disjointR : aggrAssertDisjoint (ofL w.rightSubjects) (ofL w.rightAssumptions) = 1
  disjointUnion : aggrAssertDisjointUnion (ofL w.leftSubjects) (ofL w.rightSubjects)
    (ofL w.outSubjects) = 1
  diff : aggrAssertDifference (ofL w.leftAssumptions) (ofL w.rightAssumptions)
    (ofL w.leftSubjects) (ofL w.outAssumptions) = 1

/-- All pure mirror checks verified by `Aggregation::aggr_pair_structural` on parsed claims
`pL`, `pR`, `pO`. -/
structure StructuralPairWitness.Valid (pL pR pO : ParseCheckEnvOut)
    (w : StructuralPairWitness) : Prop where
  sameBaseLR : aggrAssertSameContextBase pL.ctx pR.ctx = 1
  sameBaseLO : aggrAssertSameContextBase pL.ctx pO.ctx = 1
  axiomsMerge : aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
    (ofBytes w.leftAxBytes) (ofBytes w.rightAxBytes) (ofBytes w.outAxBytes) = 1
  rootsNe : pL.root ≠ pR.root
  outRootEq : pO.root = aggrNodeHash pL.root pR.root
  leftAsm : aggrCheckOptionalTree pL.assumptions (ofBytes w.leftAsmBytes) =
    ⟨1, ofL w.leftAssumptions, .nil⟩
  rightAsm : aggrCheckOptionalTree pR.assumptions (ofBytes w.rightAsmBytes) =
    ⟨1, ofL w.rightAssumptions, .nil⟩
  outAsm : aggrCheckOptionalTree pO.assumptions (ofBytes w.outAsmBytes) =
    ⟨1, ofL w.outAssumptions, .nil⟩
  diff : aggrAssertStructuralDifference (ofL w.leftAssumptions) (ofL w.rightAssumptions)
    pL.root pR.root (ofL w.outAssumptions) w.paths = 1

/-- Finite list of 33- and 65-byte Merkle preimages hashed while checking a `FlatPairWitness`. -/
def FlatPairWitness.preimages (w : FlatPairWitness) : List ByteArray :=
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAxBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAxBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAxBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftSubjBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightSubjBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAsmBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAsmBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outSubjBytes)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAsmBytes))

/-- Finite list of 33- and 65-byte Merkle preimages hashed while checking a
`StructuralPairWitness` for child subject roots `pL.root` and `pR.root`. -/
def StructuralPairWitness.preimages (pL pR : ParseCheckEnvOut) (w : StructuralPairWitness) :
    List ByteArray :=
  aggrNodePreimage pL.root pR.root ::
  (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAxBytes)) ++
   aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAxBytes)) ++
   aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAxBytes)) ++
   aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAsmBytes)) ++
   aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAsmBytes)) ++
   aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAsmBytes)) ++
   aggrPathTablePreimages w.paths)

/-- **Post-prefix tail of `Aggregation::aggr_pair`**: given represented axioms, roots, and
assumptions for `pL`, `pR`, `pO` and the 11 `ObsFn W` calls from `aggr_assert_axioms_merge`
through `aggr_assert_difference`, produces a valid `FlatPairWitness`. Reusable from prepared
fixed-key worlds once the calls are moved to `W` via `obs_of_sharedCalls`. -/
theorem flat_pair_tail_refines {pL pR pO : ParseCheckEnvOut}
    {axL axR axO rL rR rO asmL asmR asmO : SourceValue F}
    {h m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 h' : Heap F}
    {v1 vLS vRS vLA vRA vOS vOA v8 v9 v10 v11 : SourceValue F}
    {cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 : List (Call F)}
    (hsLR : aggrAssertSameContextBase pL.ctx pR.ctx = 1)
    (hsLO : aggrAssertSameContextBase pL.ctx pO.ctx = 1)
    (haxL : RepOptAddr h pL.ctx.axioms axL) (haxR : RepOptAddr h pR.ctx.axioms axR)
    (haxO : RepOptAddr h pO.ctx.axioms axO)
    (hrL : RepAddr h pL.root rL) (hrR : RepAddr h pR.root rR) (hrO : RepAddr h pO.root rO)
    (hasmL : RepOptAddr h pL.assumptions asmL) (hasmR : RepOptAddr h pR.assumptions asmR)
    (hasmO : RepOptAddr h pO.assumptions asmO)
    (oAx : ObsFn W "Aggregation::aggr_assert_axioms_merge" [axL, axR, axO] h v1 m1 cs1)
    (bAx : FieldArgsBounded cs1 callBound)
    (oLS : ObsFn W "Aggregation::aggr_load_canonical_tree" [rL] m1 vLS m2 cs2)
    (bLS : FieldArgsBounded cs2 callBound)
    (oRS : ObsFn W "Aggregation::aggr_load_canonical_tree" [rR] m2 vRS m3 cs3)
    (bRS : FieldArgsBounded cs3 callBound)
    (oLA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmL] m3 vLA m4 cs4)
    (bLA : FieldArgsBounded cs4 callBound)
    (oRA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmR] m4 vRA m5 cs5)
    (bRA : FieldArgsBounded cs5 callBound)
    (oOS : ObsFn W "Aggregation::aggr_load_canonical_tree" [rO] m5 vOS m6 cs6)
    (bOS : FieldArgsBounded cs6 callBound)
    (oOA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmO] m6 vOA m7 cs7)
    (bOA : FieldArgsBounded cs7 callBound)
    (oDL : ObsFn W "Aggregation::aggr_assert_disjoint" [vLS, vLA] m7 v8 m8 cs8)
    (oDR : ObsFn W "Aggregation::aggr_assert_disjoint" [vRS, vRA] m8 v9 m9 cs9)
    (oDU : ObsFn W "Aggregation::aggr_assert_disjoint_union" [vLS, vRS, vOS] m9 v10 m10 cs10)
    (oDf : ObsFn W "Aggregation::aggr_assert_difference" [vLA, vRA, vLS, vOA] m10 v11 h' cs11) :
    Heap.Extends h h' ∧ ∃ w : FlatPairWitness, w.Valid pL pR pO := by
  obtain ⟨e1, tLAx, tRAx, tOAx, hAx⟩ := assert_axioms_merge_bounded haxL haxR haxO oAx bAx
  obtain ⟨e2, tLS, SL, hLS, rLS'⟩ := load_canonical_tree_bounded (hrL.mono e1) oLS bLS
  have e12 := e1.trans e2
  obtain ⟨e3, tRS, SR, hRS, rRS'⟩ := load_canonical_tree_bounded (hrR.mono e12) oRS bRS
  have e13 := e12.trans e3
  obtain ⟨e4, tLA, AL, hLA, rLA'⟩ := load_optional_tree_bounded (hasmL.mono e13) oLA bLA
  have e14 := e13.trans e4
  obtain ⟨e5, tRA, AR, hRA, rRA'⟩ := load_optional_tree_bounded (hasmR.mono e14) oRA bRA
  have e15 := e14.trans e5
  obtain ⟨e6, tOS, SO, hOS, rOS'⟩ := load_canonical_tree_bounded (hrO.mono e15) oOS bOS
  have e16 := e15.trans e6
  obtain ⟨e7, tOA, AO, hOA, rOA'⟩ := load_optional_tree_bounded (hasmO.mono e16) oOA bOA
  have rLS7 := repAL_mono (e3.trans (e4.trans (e5.trans (e6.trans e7)))) rLS'
  have rRS7 := repAL_mono (e4.trans (e5.trans (e6.trans e7))) rRS'
  have rLA7 := repAL_mono (e5.trans (e6.trans e7)) rLA'
  have rRA7 := repAL_mono (e6.trans e7) rRA'
  have rOS7 := repAL_mono e7 rOS'
  obtain ⟨hDL, rfl⟩ := assert_disjoint_refines' rLS7 rLA7 oDL
  obtain ⟨hDR, rfl⟩ := assert_disjoint_refines' rRS7 rRA7 oDR
  obtain ⟨hDU, rfl⟩ := assert_disjoint_union_refines' rLS7 rRS7 rOS7 oDU
  obtain ⟨hDf, rfl⟩ := assert_difference_refines' rLA7 rRA7 rLS7 rOA' oDf
  exact ⟨e16.trans e7,
    ⟨tLAx, tRAx, tOAx, tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO⟩,
    ⟨hsLR, hsLO, hAx, hLS, hRS, hLA, hRA, hOS, hOA, hDL, hDR, hDU, hDf⟩⟩

/-- **Post-prefix tail of `Aggregation::aggr_pair_structural`**: given represented axioms, roots,
and assumptions for `pL`, `pR`, `pO` and the 8 `ObsFn W` calls from `aggr_assert_axioms_merge`
through `aggr_assert_structural_difference`, produces a valid `StructuralPairWitness`. Reusable
from prepared fixed-key worlds once the calls are moved to `W` via `obs_of_sharedCalls`. -/
theorem structural_pair_tail_refines {pL pR pO : ParseCheckEnvOut}
    {axL axR axO rL rR rO asmL asmR asmO : SourceValue F}
    {h m1 m2 m3 m4 m5 m6 m7 h' : Heap F}
    {v1 veqLR vNode veqO vLA vRA vOA v8 : SourceValue F}
    {cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 : List (Call F)}
    (hsLR : aggrAssertSameContextBase pL.ctx pR.ctx = 1)
    (hsLO : aggrAssertSameContextBase pL.ctx pO.ctx = 1)
    (haxL : RepOptAddr h pL.ctx.axioms axL) (haxR : RepOptAddr h pR.ctx.axioms axR)
    (haxO : RepOptAddr h pO.ctx.axioms axO)
    (hrL : RepAddr h pL.root rL) (hrR : RepAddr h pR.root rR) (hrO : RepAddr h pO.root rO)
    (hasmL : RepOptAddr h pL.assumptions asmL) (hasmR : RepOptAddr h pR.assumptions asmR)
    (hasmO : RepOptAddr h pO.assumptions asmO)
    (oAx : ObsFn W "Aggregation::aggr_assert_axioms_merge" [axL, axR, axO] h v1 m1 cs1)
    (bAx : FieldArgsBounded cs1 callBound)
    (oEqLR : ObsFn W "Bytes::address_eq" [rL, rR] m1 veqLR m2 cs2) (hEqLR : veqLR = .field 0)
    (oNode : ObsFn W "Aggregation::aggr_node_hash" [rL, rR] m2 vNode m3 cs3)
    (oEqO : ObsFn W "Bytes::address_eq" [rO, vNode] m3 veqO m4 cs4) (hEqO : veqO = .field 1)
    (oLA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmL] m4 vLA m5 cs5)
    (bLA : FieldArgsBounded cs5 callBound)
    (oRA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmR] m5 vRA m6 cs6)
    (bRA : FieldArgsBounded cs6 callBound)
    (oOA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmO] m6 vOA m7 cs7)
    (bOA : FieldArgsBounded cs7 callBound)
    (oSD : ObsFn W "Aggregation::aggr_assert_structural_difference"
      [vLA, vRA, rL, rR, vOA] m7 v8 h' cs8)
    (bSD : FieldArgsBounded cs8 callBound) :
    Heap.Extends h h' ∧ ∃ w : StructuralPairWitness, w.Valid pL pR pO := by
  obtain ⟨e1, tLAx, tRAx, tOAx, hAx⟩ := assert_axioms_merge_bounded haxL haxR haxO oAx bAx
  obtain ⟨hrEqLR, rfl⟩ := address_eq_refines (hrL.mono e1) (hrR.mono e1) oEqLR
  have hNe : pL.root ≠ pR.root :=
    ne_of_digestBytesEq_zero (eq_zero_of_natV (digestBytesEq_01 _ _) (hrEqLR.symm.trans hEqLR))
  obtain ⟨e3, hNode⟩ := node_hash_refines (hrL.mono e1) (hrR.mono e1) oNode
  have e13 := e1.trans e3
  obtain ⟨hrEqO, rfl⟩ := address_eq_refines (hrO.mono e13) hNode oEqO
  have hOutEq : pO.root = aggrNodeHash pL.root pR.root :=
    eq_of_digestBytesEq_one (eq_one_of_natV (digestBytesEq_01 _ _) (hrEqO.symm.trans hEqO))
  obtain ⟨e5, tLA, AL, hLA, rLA'⟩ := load_optional_tree_bounded (hasmL.mono e13) oLA bLA
  have e15 := e13.trans e5
  obtain ⟨e6, tRA, AR, hRA, rRA'⟩ := load_optional_tree_bounded (hasmR.mono e15) oRA bRA
  have e16 := e15.trans e6
  obtain ⟨e7, tOA, AO, hOA, rOA'⟩ := load_optional_tree_bounded (hasmO.mono e16) oOA bOA
  have e17 := e16.trans e7
  have hLAok : (aggrCheckOptionalTree pL.assumptions (ofBytes tLA)).ok = 1 := by simp [hLA]
  have hRAok : (aggrCheckOptionalTree pR.assumptions (ofBytes tRA)).ok = 1 := by simp [hRA]
  have hsAL : StrictSorted (ofL AL) := by
    simpa [hLA] using (aggrCheckOptionalTree_sound pL.assumptions (ofBytes tLA) hLAok).2.1
  have hsAR : StrictSorted (ofL AR) := by
    simpa [hRA] using (aggrCheckOptionalTree_sound pR.assumptions (ofBytes tRA) hRAok).2.1
  obtain ⟨e8, paths, hSD⟩ := assert_structural_difference_refines'
    (repAL_mono (e6.trans e7) rLA') (repAL_mono e7 rRA')
    (hrL.mono e17) (hrR.mono e17) rOA' hsAL hsAR oSD bSD
  exact ⟨e17.trans e8,
    ⟨tLAx, tRAx, tOAx, tLA, tRA, tOA, AL, AR, AO, paths⟩,
    ⟨hsLR, hsLO, hAx, hNe, hOutEq, hLA, hRA, hOA, hSD⟩⟩

private theorem tuple3_eq {a1 a2 a3 b1 b2 b3 : SourceValue F}
    (h : Value.tuple [a1, a2, a3] = Value.tuple [b1, b2, b3]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  simpa using h

/-- **Shapes 2–5 (`Aggregation::aggr_pair`)**: extracts the two child-check observations, the three
claim preimages `l`, `r`, `o` (each bound to its packed BLAKE3 digest and accepted by
`aggrParseCheckEnv`), and a valid `FlatPairWitness`. -/
theorem aggr_pair_refines {lk rk dv da vi ai ad od r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (lB rB oB : List UInt8) (mL mR : Heap F) (csL csR : List (Call F)),
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [lk, .field 0, dv, da, vi, ai, ad] h
        (digestWV (packDigest (blake3HashBytes (ofBytes lB)))) mL csL ∧
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [rk, .field 1, dv, da, vi, ai, ad] mL
        (digestWV (packDigest (blake3HashBytes (ofBytes rB)))) mR csR ∧
      csL ⊆ cs ∧ csR ⊆ cs ∧
      lB.length ≤ 8 * callBound + 7 ∧ rB.length ≤ 8 * callBound + 7 ∧
      oB.length ≤ 8 * callBound + 7 ∧
      od = digestWV (packDigest (blake3HashBytes (ofBytes oB))) ∧
      (aggrParseCheckEnv (ofBytes lB)).ok = 1 ∧
      (aggrParseCheckEnv (ofBytes rB)).ok = 1 ∧
      (aggrParseCheckEnv (ofBytes oB)).ok = 1 ∧
      ∃ w : FlatPairWitness, w.Valid
        (aggrParseCheckEnv (ofBytes lB))
        (aggrParseCheckEnv (ofBytes rB))
        (aggrParseCheckEnv (ofBytes oB)) := by
  have eAll := ob.heap_extends
  cases «Aggregation::aggr_pair».obs ob with
  | run vL mL csL vR mR csR mPL csPL sL mLL csLL rL asmL mPR csPR sR mLR csLR rR asmR
      _ oidx olen sO mRO csRO dO mH csH pvO mP csP mPO csPO rO asmO _ mCR csCR _ mCO csCO
      _ _ axL _ _ _ axR _ _ _ axO _ _ mAx csAx vLS mLS csLS vRS mRS csRS vLA mLA csLA
      vRA mRA csRA vOS mOS csOS vOA mOA csOA _ mDL csDL _ mDR csDR _ mDU csDU _ mDf csDf
      dispL dispR loadL parseL loadR parseR _ _ readO hashO packO outEq parseO cmpR cmpO
      oAx oLS oRS oLA oRA oOS oOA oDL oDR oDU oDf _ hh hcs =>
    obtain ⟨-, lB, lenL, stL, hdL⟩ := load_preimage_bounded loadL (by fab_sub hcs, hb)
    obtain ⟨ePL, okL, _, _, _, eqL, ctxL, hrL, hasmL⟩ := parse_check_env_refines stL parseL
    obtain ⟨ecL, erL, eaL⟩ := tuple3_eq eqL.symm
    rw [ecL] at ctxL; rw [erL] at hrL; rw [eaL] at hasmL
    obtain ⟨eLR, rB, lenR, stR, hdR⟩ := load_preimage_bounded loadR (by fab_sub hcs, hb)
    obtain ⟨ePR, okR, _, _, _, eqR, ctxR, hrR, hasmR⟩ := parse_check_env_refines stR parseR
    obtain ⟨ecR, erR, eaR⟩ := tuple3_eq eqR.symm
    rw [ecR] at ctxR; rw [erR] at hrR; rw [eaR] at hasmR
    obtain ⟨eRO, oB, lenO, stO⟩ := Refine.Outer.read_byte_stream_bounded readO (by fab_sub hcs, hb)
    obtain ⟨eHP, hdO⟩ := pack_hash_spec stO (lt_of_le_of_lt lenO (by decide)) hashO.erase packO.erase
    obtain ⟨ePO, okO, _, _, _, eqO, ctxO, hrO, hasmO⟩ :=
      parse_check_env_refines (stream_mono eHP stO) parseO
    obtain ⟨ecO, erO, eaO⟩ := tuple3_eq eqO.symm
    rw [ecO] at ctxO; rw [erO] at hrO; rw [eaO] at hasmO
    have eLtoO := (eLR.trans ePR).trans (eRO.trans (eHP.trans ePO))
    have eRtoO := eRO.trans (eHP.trans ePO)
    obtain ⟨hsLR, rfl⟩ :=
      assert_same_context_base_refines (ctxL.mono eLtoO) (ctxR.mono eRtoO) cmpR
    obtain ⟨hsLO, rfl⟩ := assert_same_context_base_refines (ctxL.mono eLtoO) ctxO cmpO
    obtain ⟨-, w, hw⟩ := flat_pair_tail_refines hsLR hsLO
      (repCtx_axioms (ctxL.mono eLtoO)) (repCtx_axioms (ctxR.mono eRtoO)) (repCtx_axioms ctxO)
      (hrL.mono eLtoO) (hrR.mono eRtoO) hrO (hasmL.mono eLtoO) (hasmR.mono eRtoO) hasmO
      oAx (by fab_sub hcs, hb) oLS (by fab_sub hcs, hb) oRS (by fab_sub hcs, hb)
      oLA (by fab_sub hcs, hb) oRA (by fab_sub hcs, hb) oOS (by fab_sub hcs, hb)
      oOA (by fab_sub hcs, hb) oDL oDR oDU oDf
    rw [hdL] at dispL
    rw [hdR] at dispR
    refine ⟨eAll, lB, rB, oB, mL, mR, csL, csR, dispL, dispR, ?_, ?_, lenL, lenR, lenO,
      outEq.symm.trans hdO, okL, okR, okO, w, hw⟩
    · intro x hx; rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · intro x hx; rw [hcs]
      exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))

/-- **Shapes 6–9 (`Aggregation::aggr_pair_structural`)**: extracts the two child-check
observations, the three claim preimages `l`, `r`, `o`, and a valid `StructuralPairWitness`. -/
theorem aggr_pair_structural_refines {lk rk dv da vi ai ad od r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (lB rB oB : List UInt8) (mL mR : Heap F) (csL csR : List (Call F)),
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [lk, .field 0, dv, da, vi, ai, ad] h
        (digestWV (packDigest (blake3HashBytes (ofBytes lB)))) mL csL ∧
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [rk, .field 1, dv, da, vi, ai, ad] mL
        (digestWV (packDigest (blake3HashBytes (ofBytes rB)))) mR csR ∧
      csL ⊆ cs ∧ csR ⊆ cs ∧
      lB.length ≤ 8 * callBound + 7 ∧ rB.length ≤ 8 * callBound + 7 ∧
      oB.length ≤ 8 * callBound + 7 ∧
      od = digestWV (packDigest (blake3HashBytes (ofBytes oB))) ∧
      (aggrParseCheckEnv (ofBytes lB)).ok = 1 ∧
      (aggrParseCheckEnv (ofBytes rB)).ok = 1 ∧
      (aggrParseCheckEnv (ofBytes oB)).ok = 1 ∧
      ∃ w : StructuralPairWitness, w.Valid
        (aggrParseCheckEnv (ofBytes lB))
        (aggrParseCheckEnv (ofBytes rB))
        (aggrParseCheckEnv (ofBytes oB)) := by
  have eAll := ob.heap_extends
  cases «Aggregation::aggr_pair_structural».obs ob with
  | run vL mL csL vR mR csR mPL csPL sL mLL csLL rL asmL mPR csPR sR mLR csLR rR asmR
      _ oidx olen sO mRO csRO dO mH csH pvO mP csP mPO csPO rO asmO _ mCR csCR _ mCO csCO
      _ _ axL _ _ _ axR _ _ _ axO _ _ mAx csAx veqLR mEqLR csEqLR vNode mNode csNode
      veqO mEqO csEqO vLA mLA csLA vRA mRA csRA vOA mOA csOA _ mSD csSD
      dispL dispR loadL parseL loadR parseR _ _ readO hashO packO outEq parseO cmpR cmpO
      oAx oEqLR hEqLR oNode oEqO hEqO oLA oRA oOA oSD _ hh hcs =>
    obtain ⟨-, lB, lenL, stL, hdL⟩ := load_preimage_bounded loadL (by fab_sub hcs, hb)
    obtain ⟨ePL, okL, _, _, _, eqL, ctxL, hrL, hasmL⟩ := parse_check_env_refines stL parseL
    obtain ⟨ecL, erL, eaL⟩ := tuple3_eq eqL.symm
    rw [ecL] at ctxL; rw [erL] at hrL; rw [eaL] at hasmL
    obtain ⟨eLR, rB, lenR, stR, hdR⟩ := load_preimage_bounded loadR (by fab_sub hcs, hb)
    obtain ⟨ePR, okR, _, _, _, eqR, ctxR, hrR, hasmR⟩ := parse_check_env_refines stR parseR
    obtain ⟨ecR, erR, eaR⟩ := tuple3_eq eqR.symm
    rw [ecR] at ctxR; rw [erR] at hrR; rw [eaR] at hasmR
    obtain ⟨eRO, oB, lenO, stO⟩ := Refine.Outer.read_byte_stream_bounded readO (by fab_sub hcs, hb)
    obtain ⟨eHP, hdO⟩ := pack_hash_spec stO (lt_of_le_of_lt lenO (by decide)) hashO.erase packO.erase
    obtain ⟨ePO, okO, _, _, _, eqO, ctxO, hrO, hasmO⟩ :=
      parse_check_env_refines (stream_mono eHP stO) parseO
    obtain ⟨ecO, erO, eaO⟩ := tuple3_eq eqO.symm
    rw [ecO] at ctxO; rw [erO] at hrO; rw [eaO] at hasmO
    have eLtoO := (eLR.trans ePR).trans (eRO.trans (eHP.trans ePO))
    have eRtoO := eRO.trans (eHP.trans ePO)
    obtain ⟨hsLR, rfl⟩ :=
      assert_same_context_base_refines (ctxL.mono eLtoO) (ctxR.mono eRtoO) cmpR
    obtain ⟨hsLO, rfl⟩ := assert_same_context_base_refines (ctxL.mono eLtoO) ctxO cmpO
    obtain ⟨-, w, hw⟩ := structural_pair_tail_refines hsLR hsLO
      (repCtx_axioms (ctxL.mono eLtoO)) (repCtx_axioms (ctxR.mono eRtoO)) (repCtx_axioms ctxO)
      (hrL.mono eLtoO) (hrR.mono eRtoO) hrO (hasmL.mono eLtoO) (hasmR.mono eRtoO) hasmO
      oAx (by fab_sub hcs, hb) oEqLR hEqLR oNode oEqO hEqO
      oLA (by fab_sub hcs, hb) oRA (by fab_sub hcs, hb) oOA (by fab_sub hcs, hb)
      oSD (by fab_sub hcs, hb)
    rw [hdL] at dispL
    rw [hdR] at dispR
    refine ⟨eAll, lB, rB, oB, mL, mR, csL, csR, dispL, dispR, ?_, ?_, lenL, lenR, lenO,
      outEq.symm.trans hdO, okL, okR, okO, w, hw⟩
    · intro x hx; rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · intro x hx; rw [hcs]
      exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))

/-- **Shapes 2–5 against `verifyShapePairFlat`**: matches `aggr_wrap_refines`, constructing an
`AggrStepWitness` reusing `w0` and `w1` from the child-check leaves. -/
theorem aggr_pair_refines_verify {lk rk : Nat} {ap : AllowedParams} {allowed out : Digest32Words}
    {w0 w1 : ChildProofWitness} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hout : DigestCanon out)
    (leafL : ChildDigestLeaf lk 0 ap allowed w0 h)
    (leafR : ∀ m, Heap.Extends h m → ChildDigestLeaf rk 1 ap allowed w1 m)
    (ob : ObsFn W "Aggregation::aggr_pair"
      [natV lk, natV rk, digestWV ap.ixvmVkDigest, digestWV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, digestWV allowed, digestWV out] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ step : AggrStepWitness, step.child0 = w0 ∧ step.child1 = w1 ∧
      verifyShapePairFlat 1 lk rk ap allowed out step = 1 := by
  obtain ⟨-, lB, rB, oB, mL, _, _, _, dispL, dispR, -, -, -, -, -, hdO, okL, okR, okO, w, hw⟩ :=
    aggr_pair_refines ob hb
  obtain ⟨hokL, heL, hcanL⟩ := leafL (by simpa [childArgs, natV] using dispL)
  obtain ⟨hokR, heR, hcanR⟩ := leafR mL dispL.heap_extends (by simpa [childArgs, natV] using dispR)
  have hdgL := digestWV_inj (digestCanon_packDigest _) hcanL heL
  have hdgR := digestWV_inj (digestCanon_packDigest _) hcanR heR
  have hdgO := digestWV_inj hout (digestCanon_packDigest _) hdO
  refine ⟨{ emptyStepWitness with
      child0 := w0, child1 := w1,
      child0Preimage := ofBytes lB, child1Preimage := ofBytes rB, outputBytes := ofBytes oB,
      leftAxTreeBytes := ofBytes w.leftAxBytes, rightAxTreeBytes := ofBytes w.rightAxBytes,
      outAxTreeBytes := ofBytes w.outAxBytes,
      leftSubjTreeBytes := ofBytes w.leftSubjBytes,
      rightSubjTreeBytes := ofBytes w.rightSubjBytes,
      leftAsmTreeBytes := ofBytes w.leftAsmBytes,
      rightAsmTreeBytes := ofBytes w.rightAsmBytes,
      outSubjTreeBytes := ofBytes w.outSubjBytes,
      outAsmTreeBytes := ofBytes w.outAsmBytes }, rfl, rfl, ?_⟩
  unfold verifyShapePairFlat
  dsimp only
  simp only [hokL, hokR, checkPreimageDigest, hdgL, hdgR, hdgO, digest32WordsEq_self,
    okL, okR, okO, hw.sameBaseLR, hw.sameBaseLO, hw.axiomsMerge,
    hw.leftSubj, hw.rightSubj, hw.leftAsm, hw.rightAsm, hw.outSubj, hw.outAsm,
    hw.disjointL, hw.disjointR, hw.disjointUnion, hw.diff]
  rfl

/-- **Shapes 6–9 against `verifyShapePairStructural`**: matches `aggr_wrap_refines`, constructing
an `AggrStepWitness` reusing `w0` and `w1` from the child-check leaves. -/
theorem aggr_pair_structural_refines_verify {lk rk : Nat} {ap : AllowedParams}
    {allowed out : Digest32Words} {w0 w1 : ChildProofWitness} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hout : DigestCanon out)
    (leafL : ChildDigestLeaf lk 0 ap allowed w0 h)
    (leafR : ∀ m, Heap.Extends h m → ChildDigestLeaf rk 1 ap allowed w1 m)
    (ob : ObsFn W "Aggregation::aggr_pair_structural"
      [natV lk, natV rk, digestWV ap.ixvmVkDigest, digestWV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, digestWV allowed, digestWV out] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ step : AggrStepWitness, step.child0 = w0 ∧ step.child1 = w1 ∧
      verifyShapePairStructural 1 lk rk ap allowed out step = 1 := by
  obtain ⟨-, lB, rB, oB, mL, _, _, _, dispL, dispR, -, -, -, -, -, hdO, okL, okR, okO, w, hw⟩ :=
    aggr_pair_structural_refines ob hb
  obtain ⟨hokL, heL, hcanL⟩ := leafL (by simpa [childArgs, natV] using dispL)
  obtain ⟨hokR, heR, hcanR⟩ := leafR mL dispL.heap_extends (by simpa [childArgs, natV] using dispR)
  have hdgL := digestWV_inj (digestCanon_packDigest _) hcanL heL
  have hdgR := digestWV_inj (digestCanon_packDigest _) hcanR heR
  have hdgO := digestWV_inj hout (digestCanon_packDigest _) hdO
  have hNe0 : digestBytesEq (aggrParseCheckEnv (ofBytes lB)).root
      (aggrParseCheckEnv (ofBytes rB)).root = 0 := by
    simp [digestBytesEq_eq, hw.rootsNe]
  have hEq1 : digestBytesEq (aggrParseCheckEnv (ofBytes oB)).root
      (aggrNodeHash (aggrParseCheckEnv (ofBytes lB)).root
        (aggrParseCheckEnv (ofBytes rB)).root) = 1 := by
    simp [digestBytesEq_eq, hw.outRootEq]
  refine ⟨{ emptyStepWitness with
      child0 := w0, child1 := w1,
      child0Preimage := ofBytes lB, child1Preimage := ofBytes rB, outputBytes := ofBytes oB,
      leftAxTreeBytes := ofBytes w.leftAxBytes, rightAxTreeBytes := ofBytes w.rightAxBytes,
      outAxTreeBytes := ofBytes w.outAxBytes,
      leftAsmTreeBytes := ofBytes w.leftAsmBytes,
      rightAsmTreeBytes := ofBytes w.rightAsmBytes,
      outAsmTreeBytes := ofBytes w.outAsmBytes,
      structuralPaths := w.paths }, rfl, rfl, ?_⟩
  unfold verifyShapePairStructural
  dsimp only
  simp only [hokL, hokR, checkPreimageDigest, hdgL, hdgR, hdgO, digest32WordsEq_self,
    okL, okR, okO, hw.sameBaseLR, hw.sameBaseLO, hw.axiomsMerge, hNe0, hEq1,
    hw.leftAsm, hw.rightAsm, hw.outAsm, hw.diff]
  rfl

/-! ## Section 5: Semantic join relations and collision-free Merkle digest equality -/

/-- Soundness of `aggrAssertAxiomsMerge` against any root-to-address-set map `S` satisfying
canonical-tree faithfulness on `tbl`. -/
theorem axiomsMerge_sound {tbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧
        digestBytesToAddress d = x)
    {l r o : OptAddr} {lt rt ot : ByteList}
    (hLt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves lt)) tbl)
    (hRt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves rt)) tbl)
    (hOt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves ot)) tbl)
    (hok : aggrAssertAxiomsMerge l r o lt rt ot = 1) :
    _root_.Aggr.AxiomMergeRel (optAddrSet S l) (optAddrSet S r) (optAddrSet S o) := by
  unfold aggrAssertAxiomsMerge at hok
  cases l with
  | none =>
    have heq := (optAddrEq_eq_one_iff r o).mp hok
    subst heq
    intro x; simp [optAddrSet]
  | some la =>
    cases r with
    | none =>
      have heq := (optAddrEq_eq_one_iff (.some la) o).mp hok
      subst heq
      intro x; simp [optAddrSet]
    | some ra =>
      dsimp only at hok
      by_cases hlr : digestBytesEq la ra = 1
      · simp only [hlr, beq_self_eq_true, ↓reduceIte] at hok
        have hra : la = ra := eq_of_digestBytesEq_one hlr
        subst hra
        have ho := (optAddrEq_eq_one_iff (.some la) o).mp hok; subst ho
        intro x; simp [optAddrSet]
      · have hlrf : (digestBytesEq la ra == 1) = false := beq_false_of_ne hlr
        simp only [hlrf, Bool.false_eq_true, ↓reduceIte] at hok
        cases o with
        | none => cases hok
        | some oa =>
          dsimp only at hok
          by_cases htrees : ((aggrCheckCanonicalTree la lt).ok == 1 &&
              (aggrCheckCanonicalTree ra rt).ok == 1 &&
              (aggrCheckCanonicalTree oa ot).ok == 1) = true
          · simp only [htrees, ↓reduceIte] at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at htrees
            obtain ⟨⟨hlt, hrt⟩, hot⟩ := htrees
            have hvl := (aggrCheckCanonicalTree_sound la lt hlt).2.1
            have hvr := (aggrCheckCanonicalTree_sound ra rt hrt).2.1
            have hun := aggrAssertUnion_sound hvl hvr hok
            have hcL := hCan hlt (by rw [aggrCheckCanonicalTree_val_eq_leaves hlt]; exact hLt)
            have hcR := hCan hrt (by rw [aggrCheckCanonicalTree_val_eq_leaves hrt]; exact hRt)
            have hcO := hCan hot (by rw [aggrCheckCanonicalTree_val_eq_leaves hot]; exact hOt)
            intro x
            simp only [optAddrSet, hcL, hcR, hcO]
            constructor
            · rintro ⟨d, hd, rfl⟩
              exact (hun d).mp hd |>.elim (fun h => .inl ⟨d, h, rfl⟩) (fun h => .inr ⟨d, h, rfl⟩)
            · rintro (⟨d, h, rfl⟩ | ⟨d, h, rfl⟩)
              · exact ⟨d, (hun d).mpr (.inl h), rfl⟩
              · exact ⟨d, (hun d).mpr (.inr h), rfl⟩
          · simp [htrees] at hok

/-- Optional-tree root-to-leaf-list binding predicate. -/
def OptTreeBound (o : OptAddr) (L : List DigestBytes) : Prop :=
  ValidDigestList (ofL L) ∧ StrictSorted (ofL L) ∧
  (o = .none → L = []) ∧
  (∀ r, o = .some r → L ≠ [] ∧ aggrCanonicalRoot (ofL L) = r)

/-- A valid optional tree check yields `OptTreeBound`. -/
theorem optTreeBound_of_check {o : OptAddr} {bs : ByteList} {L : List DigestBytes}
    (hok : aggrCheckOptionalTree o bs = ⟨1, ofL L, .nil⟩) : OptTreeBound o L := by
  have h1 : (aggrCheckOptionalTree o bs).ok = 1 := by simp [hok]
  obtain ⟨hv, hs, hn, hsm⟩ := aggrCheckOptionalTree_sound o bs h1
  rw [hok] at hv hs hn hsm
  refine ⟨hv, hs, fun h0 => ?_, fun r hr => ?_⟩
  · have := hn h0; cases L <;> simp [ofL] at this ⊢
  · obtain ⟨hne, hrt⟩ := hsm r hr
    exact ⟨fun h0 => hne (by simp [h0, ofL]), hrt⟩

/-- Canonical-tree root-to-leaf-list binding predicate. -/
def CanTreeBound (r : DigestBytes) (L : List DigestBytes) : Prop :=
  L ≠ [] ∧ ValidDigestList (ofL L) ∧ StrictSorted (ofL L) ∧ aggrCanonicalRoot (ofL L) = r

/-- A valid canonical tree check yields `CanTreeBound`. -/
theorem canTreeBound_of_check {r : DigestBytes} {bs : ByteList} {L : List DigestBytes}
    (hok : aggrCheckCanonicalTree r bs = ⟨1, ofL L, .nil⟩) : CanTreeBound r L := by
  have h1 : (aggrCheckCanonicalTree r bs).ok = 1 := by simp [hok]
  obtain ⟨hne, hv, hs, hrt⟩ := aggrCheckCanonicalTree_sound r bs h1
  rw [hok] at hne hv hs hrt
  exact ⟨fun h0 => hne (by simp [h0, ofL]), hv, hs, hrt⟩

/-- Pure `DigestBytes`-list `Aggr.JoinRel`, sortedness, root binding, and disjointness from a
valid `FlatPairWitness` (zero collision assumptions). -/
theorem FlatPairWitness.Valid.digestJoinRel {pL pR pO : ParseCheckEnvOut} {w : FlatPairWitness}
    (hv : w.Valid pL pR pO) :
    CanTreeBound pL.root w.leftSubjects ∧
    CanTreeBound pR.root w.rightSubjects ∧
    CanTreeBound pO.root w.outSubjects ∧
    OptTreeBound pL.assumptions w.leftAssumptions ∧
    OptTreeBound pR.assumptions w.rightAssumptions ∧
    OptTreeBound pO.assumptions w.outAssumptions ∧
    (∀ x ∈ w.leftSubjects, x ∉ w.leftAssumptions) ∧
    (∀ x ∈ w.rightSubjects, x ∉ w.rightAssumptions) ∧
    (∀ x ∈ w.leftSubjects, x ∉ w.rightSubjects) ∧
    _root_.Aggr.JoinRel (· ∈ w.leftSubjects) (· ∈ w.leftAssumptions)
      (· ∈ w.rightSubjects) (· ∈ w.rightAssumptions)
      (· ∈ w.outSubjects) (· ∈ w.outAssumptions) := by
  have bLS := canTreeBound_of_check hv.leftSubj
  have bRS := canTreeBound_of_check hv.rightSubj
  have bOS := canTreeBound_of_check hv.outSubj
  have bLA := optTreeBound_of_check hv.leftAsm
  have bRA := optTreeBound_of_check hv.rightAsm
  have bOA := optTreeBound_of_check hv.outAsm
  have hJ := joinRel_of_aggrPair_checks bLS.2.1 bLA.1 bRS.2.1 bRA.1 bLS.2.2.1 bLA.2.1
    bRS.2.2.1 bRA.2.1 hv.disjointL hv.disjointR hv.disjointUnion hv.diff
  have hdL := aggrAssertDisjoint_sound bLS.2.1 bLA.1 bLS.2.2.1 bLA.2.1 hv.disjointL
  have hdR := aggrAssertDisjoint_sound bRS.2.1 bRA.1 bRS.2.2.1 bRA.2.1 hv.disjointR
  have hdS := (aggrAssertDisjointUnion_sound bLS.2.1 bRS.2.1 bLS.2.2.1 bRS.2.2.1
    hv.disjointUnion).1
  refine ⟨bLS, bRS, bOS, bLA, bRA, bOA,
    fun x hx => by simpa using hdL x (by simpa using hx),
    fun x hx => by simpa using hdR x (by simpa using hx),
    fun x hx => by simpa using hdS x (by simpa using hx), ?_⟩
  exact
    { subjects_iff := fun x => by simpa using hJ.subjects_iff x
      left_preserved := fun x hx => by simpa using hJ.left_preserved x (by simpa using hx)
      discharge_right := fun x hx hna => by
        simpa using hJ.discharge_right x (by simpa using hx) (by simpa using hna)
      assumptions_sub := fun x hx => by simpa using hJ.assumptions_sub x (by simpa using hx) }

/-- Address-level `_root_.Aggr.JoinRel` and `_root_.Aggr.AxiomMergeRel` from a valid
`FlatPairWitness` whose preimages lie in `tbl`. -/
theorem FlatPairWitness.Valid.addrJoinRel {tbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧
        digestBytesToAddress d = x)
    {pL pR pO : ParseCheckEnvOut} {w : FlatPairWitness}
    (hv : w.Valid pL pR pO) (hsub : PreimagesIn w.preimages tbl) :
    _root_.Aggr.JoinRel (S pL.root) (optAddrSet S pL.assumptions)
      (S pR.root) (optAddrSet S pR.assumptions)
      (S pO.root) (optAddrSet S pO.assumptions) ∧
    _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
      (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  have pLAx : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAxBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pRAx : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAxBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pOAx : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAxBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pLS : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftSubjBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pRS : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightSubjBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pLA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pRA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pOS : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outSubjBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pOA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have hOpt : ∀ {o : OptAddr} {bs : ByteList} {L : List DigestBytes},
      aggrCheckOptionalTree o bs = ⟨1, ofL L, .nil⟩ →
      PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bs)) tbl →
      ∀ x, optAddrSet S o x ↔ ∃ d ∈ L, digestBytesToAddress d = x := by
    intro o bs L hok hc x
    cases o with
    | none =>
      simp only [aggrCheckOptionalTree, ParseDigestList.mk.injEq] at hok
      have hL : L = [] := by
        have := congrArg DigestBytesList.toL hok.2.1.symm
        simpa using this
      simp [optAddrSet, hL]
    | some r =>
      dsimp only [aggrCheckOptionalTree] at hok
      have h1 : (aggrCheckCanonicalTree r bs).ok = 1 := by simp [hok]
      have hci := hCan h1 (by rw [aggrCheckCanonicalTree_val_eq_leaves h1]; exact hc) x
      simpa [optAddrSet, hok] using hci
  have hCanL : ∀ {r bs L}, aggrCheckCanonicalTree r bs = ⟨1, ofL L, .nil⟩ →
      PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bs)) tbl →
      ∀ x, S r x ↔ ∃ d ∈ L, digestBytesToAddress d = x := by
    intro r bs L hok hc x
    have h1 : (aggrCheckCanonicalTree r bs).ok = 1 := by simp [hok]
    simpa [hok] using hCan h1 (by rw [aggrCheckCanonicalTree_val_eq_leaves h1]; exact hc) x
  have hLSi := hCanL hv.leftSubj pLS
  have hRSi := hCanL hv.rightSubj pRS
  have hOSi := hCanL hv.outSubj pOS
  have hLAi := hOpt hv.leftAsm pLA
  have hRAi := hOpt hv.rightAsm pRA
  have hOAi := hOpt hv.outAsm pOA
  have hJ := hv.digestJoinRel.2.2.2.2.2.2.2.2.2
  refine ⟨?_, axiomsMerge_sound hCan pLAx pRAx pOAx hv.axiomsMerge⟩
  exact
    { subjects_iff := fun x => by
        rw [hOSi, hLSi, hRSi]
        constructor
        · rintro ⟨d, hd, rfl⟩
          exact (hJ.subjects_iff d).mp hd |>.elim (fun h => .inl ⟨d, h, rfl⟩)
            (fun h => .inr ⟨d, h, rfl⟩)
        · rintro (⟨d, h, rfl⟩ | ⟨d, h, rfl⟩)
          · exact ⟨d, (hJ.subjects_iff d).mpr (.inl h), rfl⟩
          · exact ⟨d, (hJ.subjects_iff d).mpr (.inr h), rfl⟩
      left_preserved := fun x hx => by
        rcases (hLAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hOAi _).mpr ⟨d, hJ.left_preserved d hd, rfl⟩
      discharge_right := fun x hx hna => by
        rcases (hRAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hLSi _).mpr ⟨d, hJ.discharge_right d hd fun hm => hna ((hOAi _).mpr ⟨d, hm, rfl⟩), rfl⟩
      assumptions_sub := fun x hx => by
        rcases (hOAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hJ.assumptions_sub d hd).elim (fun h => .inl ((hLAi _).mpr ⟨d, h, rfl⟩))
          (fun h => .inr ((hRAi _).mpr ⟨d, h, rfl⟩)) }

/-- Pure `DigestBytes`-list discharge, sortedness, and optional-root binding from a valid
`StructuralPairWitness` (zero collision assumptions). -/
theorem StructuralPairWitness.Valid.digestDischarge {pL pR pO : ParseCheckEnvOut}
    {w : StructuralPairWitness} (hv : w.Valid pL pR pO) :
    OptTreeBound pL.assumptions w.leftAssumptions ∧
    OptTreeBound pR.assumptions w.rightAssumptions ∧
    OptTreeBound pO.assumptions w.outAssumptions ∧
    pL.root ≠ pR.root ∧
    pO.root = aggrNodeHash pL.root pR.root ∧
    (∀ x ∈ w.leftAssumptions, x ∈ w.outAssumptions) ∧
    (∀ x ∈ w.rightAssumptions, x ∉ w.outAssumptions →
      AggrMerklePathTo pL.root (aggrLeafHash x) ∧
      aggrLeafPreimage x ∈ aggrPathTablePreimages w.paths ∧
      AggrMerklePathToOn (aggrPathTablePreimages w.paths) pL.root (aggrLeafHash x)) ∧
    (∀ x ∈ w.outAssumptions, x ∈ w.leftAssumptions ∨ x ∈ w.rightAssumptions) := by
  have bLA := optTreeBound_of_check hv.leftAsm
  have bRA := optTreeBound_of_check hv.rightAsm
  have bOA := optTreeBound_of_check hv.outAsm
  obtain ⟨hLp, hDr, hSub⟩ := aggrAssertStructuralDifference_sound bLA.1 bRA.1 bLA.2.1 bRA.2.1 hv.diff
  obtain ⟨-, hDrOn, -⟩ :=
    aggrAssertStructuralDifference_soundOn bLA.1 bRA.1 bLA.2.1 bRA.2.1 (preimagesIn_refl _) hv.diff
  refine ⟨bLA, bRA, bOA, hv.rootsNe, hv.outRootEq,
    fun x hx => by simpa using hLp x (by simpa using hx),
    fun x hx hna => ?_,
    fun x hx => by simpa using hSub x (by simpa using hx)⟩
  obtain ⟨hleaf, hpOn⟩ := hDrOn x (by simpa using hx) (by simpa using hna)
  exact ⟨hDr x (by simpa using hx) (by simpa using hna), hleaf, hpOn⟩

/-- Address-level `_root_.Aggr.StructuralJoinRel` (hence `_root_.Aggr.JoinRel`) and
`_root_.Aggr.AxiomMergeRel` from a valid `StructuralPairWitness` whose preimages lie in `tbl`. -/
theorem StructuralPairWitness.Valid.addrStructuralJoinRel {tbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧
        digestBytesToAddress d = x)
    (hNode : ∀ {l r x}, aggrNodePreimage l r ∈ tbl → (S (aggrNodeHash l r) x ↔ S l x ∨ S r x))
    (hPath : ∀ {r d}, aggrLeafPreimage d ∈ tbl → AggrMerklePathToOn tbl r (aggrLeafHash d) →
      S r (digestBytesToAddress d))
    {pL pR pO : ParseCheckEnvOut} {w : StructuralPairWitness}
    (hv : w.Valid pL pR pO) (hsub : PreimagesIn (w.preimages pL pR) tbl) :
    _root_.Aggr.StructuralJoinRel (S pL.root) (optAddrSet S pL.assumptions)
      (S pR.root) (optAddrSet S pR.assumptions)
      (S pO.root) (optAddrSet S pO.assumptions) ∧
    _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
      (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  have pNode : aggrNodePreimage pL.root pR.root ∈ tbl :=
    hsub _ (by simp [StructuralPairWitness.preimages])
  have pLAx : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAxBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pRAx : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAxBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pOAx : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAxBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pLA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.leftAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pRA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.rightAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pOA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes w.outAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pPaths : PreimagesIn (aggrPathTablePreimages w.paths) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have hOpt : ∀ {o : OptAddr} {bs : ByteList} {L : List DigestBytes},
      aggrCheckOptionalTree o bs = ⟨1, ofL L, .nil⟩ →
      PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bs)) tbl →
      ∀ x, optAddrSet S o x ↔ ∃ d ∈ L, digestBytesToAddress d = x := by
    intro o bs L hok hc x
    cases o with
    | none =>
      simp only [aggrCheckOptionalTree, ParseDigestList.mk.injEq] at hok
      have hL : L = [] := by
        have := congrArg DigestBytesList.toL hok.2.1.symm
        simpa using this
      simp [optAddrSet, hL]
    | some r =>
      dsimp only [aggrCheckOptionalTree] at hok
      have h1 : (aggrCheckCanonicalTree r bs).ok = 1 := by simp [hok]
      simpa [optAddrSet, hok] using
        hCan h1 (by rw [aggrCheckCanonicalTree_val_eq_leaves h1]; exact hc) x
  have hLAi := hOpt hv.leftAsm pLA
  have hRAi := hOpt hv.rightAsm pRA
  have hOAi := hOpt hv.outAsm pOA
  have bLA := optTreeBound_of_check hv.leftAsm
  have bRA := optTreeBound_of_check hv.rightAsm
  obtain ⟨hLp, hDr, hSub⟩ :=
    aggrAssertStructuralDifference_soundOn bLA.1 bRA.1 bLA.2.1 bRA.2.1 pPaths hv.diff
  refine ⟨?_, axiomsMerge_sound hCan pLAx pRAx pOAx hv.axiomsMerge⟩
  exact
    { subjects_iff := fun x => by rw [hv.outRootEq]; exact hNode pNode
      left_preserved := fun x hx => by
        rcases (hLAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hOAi _).mpr ⟨d, by simpa using hLp d (by simpa using hd), rfl⟩
      discharge_right := fun x hx hna => by
        rcases (hRAi x).mp hx with ⟨d, hd, rfl⟩
        have hna' : ¬ digestBytesListMem d (ofL w.outAssumptions) := fun hm =>
          hna ((hOAi _).mpr ⟨d, by simpa using hm, rfl⟩)
        obtain ⟨hleaf, hp⟩ := hDr d (by simpa using hd) hna'
        exact hPath hleaf hp
      assumptions_sub := fun x hx => by
        rcases (hOAi x).mp hx with ⟨d, hd, rfl⟩
        rcases hSub d (by simpa using hd) with hL | hR
        · exact .inl ((hLAi _).mpr ⟨d, by simpa using hL, rfl⟩)
        · exact .inr ((hRAi _).mpr ⟨d, by simpa using hR, rfl⟩) }

/-! ### `ByteList` Merkle preimages and collision-free digest equality -/

/-- 33-byte `ByteList` preimage `0x00 ‖ d` hashed by `aggrLeafHash d`. -/
def aggrLeafPreimageBL (d : DigestBytes) : ByteList :=
  .cons 0 (digestBytesOnto d .nil)

/-- 65-byte `ByteList` preimage `0x01 ‖ l ‖ r` hashed by `aggrNodeHash l r`. -/
def aggrNodePreimageBL (l r : DigestBytes) : ByteList :=
  .cons 1 (digestBytesOnto l (digestBytesOnto r .nil))

/-- `digestBytesOnto` is injective in both its digest and its suffix. -/
private theorem digestBytesOnto_inj {a b : DigestBytes} {s t : ByteList}
    (h : digestBytesOnto a s = digestBytesOnto b t) : a = b ∧ s = t := by
  rcases a with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩
  rcases b with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩
  simp only [digestBytesOnto, u64BytesOnto, ByteList.cons.injEq] at h
  simp only [DigestBytes.mk.injEq, U64Bytes.mk.injEq]
  tauto

/-- Equality of `bytesToAddr` implies equality of underlying `blake3HashBytes`. -/
private theorem bytesToAddr_eq_imp_blake3 {a b : ByteList}
    (h : bytesToAddr a = bytesToAddr b) : blake3HashBytes a = blake3HashBytes b := by
  unfold bytesToAddr at h
  generalize ha : blake3HashBytes a = da at h
  generalize hb : blake3HashBytes b = db at h
  rcases da with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases db with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [digest32ToDigestBytes, u64OfTwoU32, DigestBytes.mk.injEq, U64Bytes.mk.injEq] at h
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩,
    ⟨h16, h17, h18, h19, h20, h21, h22, h23⟩, ⟨h24, h25, h26, h27, h28, h29, h30, h31⟩⟩ := h
  have mkU : ∀ x y : UInt32,
      x.toNat % 256 = y.toNat % 256 → x.toNat / 256 % 256 = y.toNat / 256 % 256 →
      x.toNat / 256 / 256 % 256 = y.toNat / 256 / 256 % 256 →
      x.toNat / 256 / 256 / 256 = y.toNat / 256 / 256 / 256 → x = y :=
    fun x y e0 e1 e2 e3 => by
      have hx := x.toNat_lt; have hy := y.toNat_lt
      exact UInt32.toNat_inj.mp (by omega)
  simp only [Digest32.mk.injEq]
  exact ⟨mkU _ _ h0 h1 h2 h3, mkU _ _ h4 h5 h6 h7, mkU _ _ h8 h9 h10 h11, mkU _ _ h12 h13 h14 h15,
    mkU _ _ h16 h17 h18 h19, mkU _ _ h20 h21 h22 h23, mkU _ _ h24 h25 h26 h27,
    mkU _ _ h28 h29 h30 h31⟩

/-- Without a `blake3HashBytes` collision in `xs`, `aggrLeafHash` is injective on digests whose
leaf preimages lie in `xs`. -/
theorem aggrLeafHash_inj_of_noCollision {xs : List ByteList}
    (nc : ∀ a ∈ xs, ∀ b ∈ xs, blake3HashBytes a = blake3HashBytes b → a = b)
    {d₁ d₂ : DigestBytes} (h₁ : aggrLeafPreimageBL d₁ ∈ xs) (h₂ : aggrLeafPreimageBL d₂ ∈ xs)
    (heq : aggrLeafHash d₁ = aggrLeafHash d₂) : d₁ = d₂ := by
  have hbl := nc _ h₁ _ h₂ (bytesToAddr_eq_imp_blake3 heq)
  simp only [aggrLeafPreimageBL, ByteList.cons.injEq, true_and] at hbl
  exact (digestBytesOnto_inj hbl).1

/-- Without a `blake3HashBytes` collision in `xs`, `aggrNodeHash` is injective on pairs whose node
preimages lie in `xs`. -/
theorem aggrNodeHash_inj_of_noCollision {xs : List ByteList}
    (nc : ∀ a ∈ xs, ∀ b ∈ xs, blake3HashBytes a = blake3HashBytes b → a = b)
    {l₁ r₁ l₂ r₂ : DigestBytes}
    (h₁ : aggrNodePreimageBL l₁ r₁ ∈ xs) (h₂ : aggrNodePreimageBL l₂ r₂ ∈ xs)
    (heq : aggrNodeHash l₁ r₁ = aggrNodeHash l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hbl := nc _ h₁ _ h₂ (bytesToAddr_eq_imp_blake3 heq)
  simp only [aggrNodePreimageBL, ByteList.cons.injEq, true_and] at hbl
  obtain ⟨hl, hr⟩ := digestBytesOnto_inj hbl
  exact ⟨hl, (digestBytesOnto_inj hr).1⟩

/-- Without a `blake3HashBytes` collision in `xs`, domain separation (`0x00` vs `0x01`) ensures
no leaf hash equals a node hash. -/
theorem aggrLeafHash_ne_nodeHash_of_noCollision {xs : List ByteList}
    (nc : ∀ a ∈ xs, ∀ b ∈ xs, blake3HashBytes a = blake3HashBytes b → a = b)
    {d l r : DigestBytes} (h₁ : aggrLeafPreimageBL d ∈ xs) (h₂ : aggrNodePreimageBL l r ∈ xs) :
    aggrLeafHash d ≠ aggrNodeHash l r := by
  intro heq
  have hbl := nc _ h₁ _ h₂ (bytesToAddr_eq_imp_blake3 heq)
  simp [aggrLeafPreimageBL, aggrNodePreimageBL] at hbl

private theorem ofBytes_byteListToByteArray : ∀ {bs : ByteList},
    CompressWrapSpec.ValidBytes bs →
    ofBytes (CompressWrapSpec.byteListToByteArray bs).data.toList = bs
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hr⟩ => by
    have ih := ofBytes_byteListToByteArray hr
    simp only [CompressWrapSpec.byteListToByteArray, CompressWrapSpec.byteListToUInt8List,
      WireBridge.ofBytes, ByteList.cons.injEq] at ih ⊢
    exact ⟨UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt hb), ih⟩

/-- `aggrLeafPreimage d` round-trips back to `aggrLeafPreimageBL d` via `ofBytes`. -/
theorem aggrLeafPreimage_ofBytes {d : DigestBytes}
    (hd : CompressWrapSpec.ValidDigestBytes d) :
    ofBytes (aggrLeafPreimage d).data.toList = aggrLeafPreimageBL d := by
  have hv : CompressWrapSpec.ValidBytes (aggrLeafPreimageBL d) := by
    unfold aggrLeafPreimageBL digestBytesOnto
    rw [CompressWrapSpec.ValidBytes, CompressWrapSpec.validBytes_u64BytesOnto,
      CompressWrapSpec.validBytes_u64BytesOnto, CompressWrapSpec.validBytes_u64BytesOnto,
      CompressWrapSpec.validBytes_u64BytesOnto]
    exact ⟨by decide, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, trivial⟩
  exact ofBytes_byteListToByteArray hv

/-- `aggrNodePreimage l r` round-trips back to `aggrNodePreimageBL l r` via `ofBytes`. -/
theorem aggrNodePreimage_ofBytes {l r : DigestBytes}
    (hl : CompressWrapSpec.ValidDigestBytes l) (hr : CompressWrapSpec.ValidDigestBytes r) :
    ofBytes (aggrNodePreimage l r).data.toList = aggrNodePreimageBL l r := by
  have hv : CompressWrapSpec.ValidBytes (aggrNodePreimageBL l r) := by
    unfold aggrNodePreimageBL digestBytesOnto
    rw [CompressWrapSpec.ValidBytes, CompressWrapSpec.validBytes_u64BytesOnto,
      CompressWrapSpec.validBytes_u64BytesOnto, CompressWrapSpec.validBytes_u64BytesOnto,
      CompressWrapSpec.validBytes_u64BytesOnto, CompressWrapSpec.validBytes_u64BytesOnto,
      CompressWrapSpec.validBytes_u64BytesOnto, CompressWrapSpec.validBytes_u64BytesOnto,
      CompressWrapSpec.validBytes_u64BytesOnto]
    exact ⟨by decide, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, trivial⟩
  exact ofBytes_byteListToByteArray hv

/-- `aggrLeafPreimage d` has exact size `33`. -/
theorem aggrLeafPreimage_size (d : DigestBytes) : (aggrLeafPreimage d).size = 33 := rfl

/-- `aggrNodePreimage l r` has exact size `65`. -/
theorem aggrNodePreimage_size (l r : DigestBytes) : (aggrNodePreimage l r).size = 65 := rfl

private theorem pairHashesPreimages_size : ∀ xs : DigestBytesList, ∀ ba ∈ aggrPairHashesPreimages xs,
    ba.size = 33 ∨ ba.size = 65
  | .nil, _, h => by cases h
  | .cons l .nil, ba, h => by
    simp only [aggrPairHashesPreimages, List.mem_singleton] at h
    exact .inr (h ▸ aggrNodePreimage_size l dummyDigestBytes)
  | .cons l (.cons r tail), ba, h => by
    simp only [aggrPairHashesPreimages, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inr (aggrNodePreimage_size l r)
    · exact pairHashesPreimages_size tail ba htl

private theorem reduceHashesPreimages_size : ∀ (n : Nat) (xs : DigestBytesList)
    (ba : ByteArray), ba ∈ aggrReduceHashesPreimages n xs → ba.size = 33 ∨ ba.size = 65
  | 0, _, _, h => by cases h
  | _ + 1, .nil, _, h => by cases h
  | _ + 1, .cons _ .nil, _, h => by cases h
  | n + 1, .cons a (.cons b tail), ba, h => by
    simp only [aggrReduceHashesPreimages, List.mem_append] at h
    rcases h with h1 | h2
    · exact pairHashesPreimages_size _ ba h1
    · exact reduceHashesPreimages_size n _ ba h2

private theorem leafHashesPreimages_size : ∀ xs : DigestBytesList, ∀ ba ∈ aggrLeafHashesPreimages xs,
    ba.size = 33 ∨ ba.size = 65
  | .nil, _, h => by cases h
  | .cons d rest, ba, h => by
    simp only [aggrLeafHashesPreimages, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inl (aggrLeafPreimage_size d)
    · exact leafHashesPreimages_size rest ba htl

private theorem canonicalTreePreimages_size (xs : DigestBytesList) {ba : ByteArray}
    (h : ba ∈ aggrCanonicalTreePreimages xs) : ba.size = 33 ∨ ba.size = 65 := by
  simp only [aggrCanonicalTreePreimages, List.mem_append] at h
  exact h.elim (leafHashesPreimages_size xs ba) (reduceHashesPreimages_size _ _ ba)

private theorem foldPathPreimages_size : ∀ (rem : Nat) (h : DigestBytes) (s : ByteList)
    (ba : ByteArray), ba ∈ aggrFoldPathPreimages h rem s → ba.size = 33 ∨ ba.size = 65
  | 0, _, _, _, hm => by cases hm
  | rem + 1, h, s, ba, hm => by
    unfold aggrFoldPathPreimages at hm
    dsimp only at hm
    split_ifs at hm
    · cases hm
    · cases hm
    · rcases List.mem_cons.mp hm with rfl | htl
      · exact .inr (aggrNodePreimage_size _ _)
      · exact foldPathPreimages_size rem _ _ ba htl
    · rcases List.mem_cons.mp hm with rfl | htl
      · exact .inr (aggrNodePreimage_size _ _)
      · exact foldPathPreimages_size rem _ _ ba htl

private theorem pathTablePreimages_size : ∀ (paths : PathTable) (ba : ByteArray),
    ba ∈ aggrPathTablePreimages paths → ba.size = 33 ∨ ba.size = 65
  | .nil, _, h => by cases h
  | .cons entry rest, ba, h => by
    simp only [aggrPathTablePreimages, List.mem_append] at h
    rcases h with h1 | h2
    · unfold aggrDischargeChoicePreimages at h1
      dsimp only at h1
      split_ifs at h1
      · cases h1
      · cases h1
      · cases h1
      · rcases List.mem_cons.mp h1 with rfl | htl
        · exact .inl (aggrLeafPreimage_size _)
        · exact foldPathPreimages_size _ _ _ ba htl
    · exact pathTablePreimages_size rest ba h2

/-- Every entry of `FlatPairWitness.preimages` is a 33-byte leaf or 65-byte node preimage. -/
theorem FlatPairWitness.preimages_size (w : FlatPairWitness) {ba : ByteArray}
    (h : ba ∈ w.preimages) : ba.size = 33 ∨ ba.size = 65 := by
  simp only [FlatPairWitness.preimages, List.mem_append] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact canonicalTreePreimages_size _ h

/-- Every entry of `StructuralPairWitness.preimages` is a 33-byte leaf or 65-byte node preimage. -/
theorem StructuralPairWitness.preimages_size (pL pR : ParseCheckEnvOut) (w : StructuralPairWitness)
    {ba : ByteArray} (h : ba ∈ w.preimages pL pR) : ba.size = 33 ∨ ba.size = 65 := by
  simp only [StructuralPairWitness.preimages, List.mem_cons, List.mem_append] at h
  rcases h with rfl | ((((((h | h) | h) | h) | h) | h) | h)
  · exact .inr (aggrNodePreimage_size _ _)
  · exact canonicalTreePreimages_size _ h
  · exact canonicalTreePreimages_size _ h
  · exact canonicalTreePreimages_size _ h
  · exact canonicalTreePreimages_size _ h
  · exact canonicalTreePreimages_size _ h
  · exact canonicalTreePreimages_size _ h
  · exact pathTablePreimages_size _ ba h

/-- Absence of a `blake3HashBytes` collision on `tbl.map (fun ba => ofBytes ba.data.toList)`
implies absence of an `Address.blake3Pure` collision on `tbl` for entries of size `≤ 1024 * 2^64`.
Connects `Refine.Range.Collision`-style `ByteList` tracking directly to `AggregateSpec`'s
`ByteArray` preimage tables. -/
theorem no_address_collision_of_byteList {tbl : List ByteArray}
    (nc : ∀ a ∈ tbl.map (fun ba => ofBytes ba.data.toList),
      ∀ b ∈ tbl.map (fun ba => ofBytes ba.data.toList),
      blake3HashBytes a = blake3HashBytes b → a = b)
    {a b : ByteArray} (ha : a ∈ tbl) (hb : b ∈ tbl)
    (hsa : a.size ≤ 1024 * 2 ^ 64) (hsb : b.size ≤ 1024 * 2 ^ 64)
    (heq : _root_.Address.blake3Pure a = _root_.Address.blake3Pure b) : a = b := by
  have hba : ∀ x : ByteArray, x.size ≤ 1024 * 2 ^ 64 →
      CompressWrapSpec.digest32ToBytes (blake3HashBytes (ofBytes x.data.toList)) =
        _root_.Blake3.Pure.digest x.data.toList := by
    intro x hsx
    have hlen : byteListLen (ofBytes x.data.toList) = x.size := by
      rw [byteListLen_ofBytes]; rfl
    have e := CompressWrapSpec.blake3HashBytes_eq_pure (validBytes_ofBytes x.data.toList) (by omega)
    rwa [toUInt8List_ofBytes] at e
  have hdig : _root_.Blake3.Pure.digest a.data.toList = _root_.Blake3.Pure.digest b.data.toList := by
    apply Vector.ext
    intro i hi
    have h1 := congrArg (fun z : _root_.Address => z.hash.data.toList[i]?) heq
    simpa [_root_.Address.blake3Pure, _root_.Blake3.Pure.hash, hi] using h1
  have hcv' : CompressWrapSpec.digest32ToCV (blake3HashBytes (ofBytes a.data.toList)) =
      CompressWrapSpec.digest32ToCV (blake3HashBytes (ofBytes b.data.toList)) := by
    apply cv_eq_of_cvBytes
    change CompressWrapSpec.digest32ToBytes (blake3HashBytes (ofBytes a.data.toList)) =
      CompressWrapSpec.digest32ToBytes (blake3HashBytes (ofBytes b.data.toList))
    rw [hba a hsa, hba b hsb, hdig]
  have hd : blake3HashBytes (ofBytes a.data.toList) = blake3HashBytes (ofBytes b.data.toList) := by
    generalize blake3HashBytes (ofBytes a.data.toList) = da at hcv'
    generalize blake3HashBytes (ofBytes b.data.toList) = db at hcv'
    rcases da with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases db with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    simp only [CompressWrapSpec.digest32ToCV] at hcv'
    have hget : ∀ k (hk : k < 8),
        (#[a0, a1, a2, a3, a4, a5, a6, a7] : Array UInt32)[k] =
          (#[b0, b1, b2, b3, b4, b5, b6, b7] : Array UInt32)[k] := fun k hk => by
      simpa using congrArg (fun v : _root_.Blake3.Pure.CV => v[k]) hcv'
    simp only [Digest32.mk.injEq]
    exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)⟩
  have hof := nc _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) hd
  have hlist : a.data.toList = b.data.toList := by
    have := congrArg CompressWrapSpec.byteListToUInt8List hof
    rwa [toUInt8List_ofBytes, toUInt8List_ofBytes] at this
  cases a with | mk ad =>
  cases b with | mk bd =>
  cases ad; cases bd
  subst hlist; rfl

end Refine.Aggregation
