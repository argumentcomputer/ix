import IxCCAiurZkml.Common

/-! # Track D Deliverable 4: Sparse MoE Top-`k` Active-Expert Routing (`IxCCAiurZkml.Quant.MoeRouter`)

Formal Aiur circuits and Mathlib-free machine-checked Lean 4 soundness proofs for
verifiable Sparse Mixture-of-Experts (MoE) top-`k` gating and active-expert commitment-slot
routing over Goldilocks `F = ZMod (2^64 - 2^32 + 1)`:

- **Supports both `2/8` (`Mixtral`-class) and `8/128` (`Qwen3-30B-A3B` / `DeepSeek`-class) MoE routing**
  with a single ultra-compact `256`-row `u8` static range table (`512` total table rows, zero `UInt8` dep!).
- **Cryptographic Routing Invariants (`IsValidMoeTopK`, `moe_router_topk_sound`, `moe_router_top2_of_8_air_sound`):**
  1. **Valid in-bounds active expert IDs:** `i_r < E` for every active rank `r ∈ {0, ..., k - 1}`.
  2. **Strict pairwise distinctness (`activeIds.Nodup`):** no duplicate expert smuggling (`i_a ≠ i_b`).
  3. **Exact score & commitment-slot binding:** `activeScores[r] = scores[i_r]` AND
     `activeSlots[r] = slots[i_r]`, cryptographically binding each active expert ID to its
     offline `CertiWHIR` / `B2M16` expert weight commitment slot!
  4. **Exact top-`k` gating order & dominance:**
     `s_{i_0} ≥ s_{i_1} ≥ ... ≥ s_{i_{k-1}} ≥ s_j` for EVERY non-selected expert `j ∉ {i_0, ..., i_{k-1}}`.
  5. **Normalized monotonic active-only routing weights:**
     `w_0 ≥ w_1 ≥ ... ≥ w_{k-1} ≥ 0` and `∑_{r=0}^{k-1} w_r = 16384` (`Q2.14` fixed-point `1.0`).
- **Adversarial Negative-Control Theorems:**
  - `moe_router_rejects_duplicate_expert`
  - `moe_router_rejects_non_topk`
  - `moe_router_rejects_unnormalized_weights`

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; Mathlib-free; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Quant.MoeRouter

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml

/-! ## Section 1: Pure Mathlib-Free Sparse MoE Top-`k` Specification -/

/-- Fixed-point normalization sum `W_SCALE = 2^14 = 16384` (`Q2.14` representation of `1.0`). -/
abbrev weightScaleNat : Nat := 16384

/-- Exact `u16` score/weight range `[0, 65535]`. -/
def isU16 (n : Nat) : Prop := n < 65536

/-- Sum of a list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

/-- Complete cryptographic validity specification for Sparse MoE Top-`k` active-expert routing:
- All `E` router scores lie in `[0, 65535]`.
- `activeIds` has `k` pairwise-distinct expert indices strictly `< E`.
- Every active rank `r` binds to `scores[i_r]` AND its commitment slot `slots[i_r]`.
- Active scores are sorted descending (`s_{i_0} ≥ ... ≥ s_{i_{k-1}}`) and dominate every
  non-selected expert `j ∉ activeIds` (`s_{i_r} ≥ s_j`).
- Active routing weights are non-negative, descending, and sum to `W_SCALE = 16384`. -/
structure IsValidMoeTopK (E k : Nat) (scores : List Nat) (slots : List F)
    (activeIds activeScores : List Nat) (activeSlots : List F) (activeWeights : List Nat) : Prop where
  scoresLen : scores.length = E
  slotsLen : slots.length = E
  idsLen : activeIds.length = k
  actScoresLen : activeScores.length = k
  actSlotsLen : activeSlots.length = k
  weightsLen : activeWeights.length = k
  allScoresU16 : ∀ s ∈ scores, isU16 s
  idsInBounds : ∀ r (hr : r < k), activeIds[r]'(idsLen ▸ hr) < E
  idsDistinct : activeIds.Nodup
  scoresBound : ∀ r (hr : r < k),
    activeScores[r]'(actScoresLen ▸ hr) = scores[activeIds[r]'(idsLen ▸ hr)]'(scoresLen ▸ idsInBounds r hr)
  slotsBound : ∀ r (hr : r < k),
    activeSlots[r]'(actSlotsLen ▸ hr) = slots[activeIds[r]'(idsLen ▸ hr)]'(slotsLen ▸ idsInBounds r hr)
  activeSorted : ∀ r1 r2 (h12 : r1 ≤ r2) (hr2 : r2 < k),
    activeScores[r2]'(actScoresLen ▸ hr2) ≤ activeScores[r1]'(actScoresLen ▸ Nat.lt_of_le_of_lt h12 hr2)
  dominatesUnselected : ∀ j (hj : j < E), j ∉ activeIds → ∀ r (hr : r < k),
    scores[j]'(scoresLen ▸ hj) ≤ activeScores[r]'(actScoresLen ▸ hr)
  weightsU16 : ∀ w ∈ activeWeights, isU16 w
  weightsSorted : ∀ r1 r2 (h12 : r1 ≤ r2) (hr2 : r2 < k),
    activeWeights[r2]'(weightsLen ▸ hr2) ≤ activeWeights[r1]'(weightsLen ▸ Nat.lt_of_le_of_lt h12 hr2)
  weightsNormalized : natSum activeWeights = weightScaleNat

/-- Key Goldilocks no-wraparound lemma for `u16` inequality:
If `a < 65536`, `b < 65536`, and `(a : F) - (b : F) = (d : F)` with `d < 65536`,
then `b ≤ a` and `d = a - b` over `ℕ`! -/
theorem u16_ge_of_sub_eq {a b d : Nat} (ha : a < 65536) (hb : b < 65536) (hd : d < 65536)
    (hEq : (a : F) - (b : F) = (d : F)) : b ≤ a ∧ d = a - b := by
  have hAdd : (a : F) = ((d + b : Nat) : F) := by
    rw [Nat.cast_add, ← hEq]; abel
  have hm : modulus = 18446744069414584321 := rfl
  have hNat := IxCCAiurZkml.natCast_inj (a := a) (b := d + b) (by omega) (by omega) hAdd
  exact ⟨by omega, by omega⟩

/-- Helper: bit value in `{0, 1}` cast to `Nat`. -/
theorem bit_nat_of_field {m : F} (h : m = 0 ∨ m = 1) :
    ∃ b : Nat, (b = 0 ∨ b = 1) ∧ m = (b : F) := by
  rcases h with rfl | rfl
  · exact ⟨0, Or.inl rfl, by simp⟩
  · exact ⟨1, Or.inr rfl, by simp⟩

/-! ## Section 2: Formal Aiur `MoeRouter` Circuit (`2/8` & Streaming `8/128`) -/

def declarations : Modules.Program Nat := aiur_library% ⟦
module MoeRouter {
  table u8_inputs: (Field,) {}
  table u8_id_out: Field {}
  map check_u8(x: Field) -> Field = u8_inputs => u8_id_out;

  -- Exact `u16` range check (`x ∈ [0, 65535]`) using `2` lookups into the `256`-row byte table.
  fn check_u16(x: Field) -> Field {
    let parts = hint::<[Field; 2]>("moe.u16", x);
    let lo = check_u8(parts[0]);
    let hi = check_u8(parts[1]);
    constrain_eq!(x, lo + 256 * hi, "moe u16 range check");
    x
  }

  -- Exact `u16` order check (`a ≥ b` given `a, b ∈ [0, 65535]`).
  fn check_ge_u16(a: Field, b: Field) -> Field {
    let _d = check_u16(a - b);
    1
  }

  -- Single-expert streaming step for Top-2 MoE routing (e.g. `2/8` Mixtral-class).
  -- Enforces: `m[0], m[1] ∈ {0, 1}`, `sel = m[0] + m[1] ∈ {0, 1}` (at most one rank matches expert `j`),
  -- exact binding of `(expert_id, score_j, slot_j)` whenever `m[r] = 1`, `score_j ∈ u16`,
  -- and `act_scores[1] ≥ score_j` whenever `sel = 0`.
  fn scan_step_top2(
    expert_id: Field, score_j: Field, slot_j: Field,
    ids: [Field; 2], act_scores: [Field; 2], act_slots: [Field; 2],
    counts: [Field; 2]
  ) -> [Field; 2] {
    let m = hint::<[Field; 2]>("moe.match2", (expert_id, ids[0], ids[1]));
    let m0 = m[0];
    let m1 = m[1];
    constrain_eq!(m0 * (m0 - 1), 0, "moe top2 m0 bool");
    constrain_eq!(m1 * (m1 - 1), 0, "moe top2 m1 bool");
    let sel = m0 + m1;
    constrain_eq!(sel * (sel - 1), 0, "moe top2 distinct expert");
    constrain_eq!(m0 * (expert_id - ids[0]), 0, "moe top2 bind id0");
    constrain_eq!(m0 * (score_j - act_scores[0]), 0, "moe top2 bind score0");
    constrain_eq!(m0 * (slot_j - act_slots[0]), 0, "moe top2 bind slot0");
    constrain_eq!(m1 * (expert_id - ids[1]), 0, "moe top2 bind id1");
    constrain_eq!(m1 * (score_j - act_scores[1]), 0, "moe top2 bind score1");
    constrain_eq!(m1 * (slot_j - act_slots[1]), 0, "moe top2 bind slot1");
    let _s = check_u16(score_j);
    let _dom = check_u16((1 - sel) * (act_scores[1] - score_j));
    [counts[0] + m0, counts[1] + m1]
  }

  -- Complete single-shot `2/8` Sparse MoE Top-2 Active-Expert Router Verification.
  fn verify_moe_top2_of_8(
    scores: [Field; 8], slots: [Field; 8],
    ids: [Field; 2], act_scores: [Field; 2], act_slots: [Field; 2],
    weights: [Field; 2]
  ) -> Field {
    let _as0 = check_u16(act_scores[0]);
    let _as1 = check_u16(act_scores[1]);
    let _ordS = check_ge_u16(act_scores[0], act_scores[1]);
    let _w0 = check_u16(weights[0]);
    let _w1 = check_u16(weights[1]);
    let _ordW = check_ge_u16(weights[0], weights[1]);
    constrain_eq!(weights[0] + weights[1], 16384, "moe top2 weight sum != 16384");
    let c0 = [0, 0];
    let c1 = scan_step_top2(0, scores[0], slots[0], ids, act_scores, act_slots, c0);
    let c2 = scan_step_top2(1, scores[1], slots[1], ids, act_scores, act_slots, c1);
    let c3 = scan_step_top2(2, scores[2], slots[2], ids, act_scores, act_slots, c2);
    let c4 = scan_step_top2(3, scores[3], slots[3], ids, act_scores, act_slots, c3);
    let c5 = scan_step_top2(4, scores[4], slots[4], ids, act_scores, act_slots, c4);
    let c6 = scan_step_top2(5, scores[5], slots[5], ids, act_scores, act_slots, c5);
    let c7 = scan_step_top2(6, scores[6], slots[6], ids, act_scores, act_slots, c6);
    let c8 = scan_step_top2(7, scores[7], slots[7], ids, act_scores, act_slots, c7);
    constrain_eq!(c8[0], 1, "moe top2 rank0 match count != 1");
    constrain_eq!(c8[1], 1, "moe top2 rank1 match count != 1");
    1
  }

  -- Single-expert streaming step for Top-8 MoE routing (scales cleanly to `8/128` Qwen3-30B-A3B / DeepSeek!).
  fn scan_step_top8(
    expert_id: Field, score_j: Field, slot_j: Field,
    ids: [Field; 8], act_scores: [Field; 8], act_slots: [Field; 8],
    counts: [Field; 8]
  ) -> [Field; 8] {
    let m = hint::<[Field; 8]>("moe.match8", (expert_id, ids));
    let m0 = m[0]; let m1 = m[1]; let m2 = m[2]; let m3 = m[3];
    let m4 = m[4]; let m5 = m[5]; let m6 = m[6]; let m7 = m[7];
    constrain_eq!(m0 * (m0 - 1), 0, "moe top8 m0 bool");
    constrain_eq!(m1 * (m1 - 1), 0, "moe top8 m1 bool");
    constrain_eq!(m2 * (m2 - 1), 0, "moe top8 m2 bool");
    constrain_eq!(m3 * (m3 - 1), 0, "moe top8 m3 bool");
    constrain_eq!(m4 * (m4 - 1), 0, "moe top8 m4 bool");
    constrain_eq!(m5 * (m5 - 1), 0, "moe top8 m5 bool");
    constrain_eq!(m6 * (m6 - 1), 0, "moe top8 m6 bool");
    constrain_eq!(m7 * (m7 - 1), 0, "moe top8 m7 bool");
    let sel = m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7;
    constrain_eq!(sel * (sel - 1), 0, "moe top8 distinct expert");
    constrain_eq!(m0 * (expert_id - ids[0]), 0, "moe top8 id0");
    constrain_eq!(m0 * (score_j - act_scores[0]), 0, "moe top8 sc0");
    constrain_eq!(m0 * (slot_j - act_slots[0]), 0, "moe top8 sl0");
    constrain_eq!(m1 * (expert_id - ids[1]), 0, "moe top8 id1");
    constrain_eq!(m1 * (score_j - act_scores[1]), 0, "moe top8 sc1");
    constrain_eq!(m1 * (slot_j - act_slots[1]), 0, "moe top8 sl1");
    constrain_eq!(m2 * (expert_id - ids[2]), 0, "moe top8 id2");
    constrain_eq!(m2 * (score_j - act_scores[2]), 0, "moe top8 sc2");
    constrain_eq!(m2 * (slot_j - act_slots[2]), 0, "moe top8 sl2");
    constrain_eq!(m3 * (expert_id - ids[3]), 0, "moe top8 id3");
    constrain_eq!(m3 * (score_j - act_scores[3]), 0, "moe top8 sc3");
    constrain_eq!(m3 * (slot_j - act_slots[3]), 0, "moe top8 sl3");
    constrain_eq!(m4 * (expert_id - ids[4]), 0, "moe top8 id4");
    constrain_eq!(m4 * (score_j - act_scores[4]), 0, "moe top8 sc4");
    constrain_eq!(m4 * (slot_j - act_slots[4]), 0, "moe top8 sl4");
    constrain_eq!(m5 * (expert_id - ids[5]), 0, "moe top8 id5");
    constrain_eq!(m5 * (score_j - act_scores[5]), 0, "moe top8 sc5");
    constrain_eq!(m5 * (slot_j - act_slots[5]), 0, "moe top8 sl5");
    constrain_eq!(m6 * (expert_id - ids[6]), 0, "moe top8 id6");
    constrain_eq!(m6 * (score_j - act_scores[6]), 0, "moe top8 sc6");
    constrain_eq!(m6 * (slot_j - act_slots[6]), 0, "moe top8 sl6");
    constrain_eq!(m7 * (expert_id - ids[7]), 0, "moe top8 id7");
    constrain_eq!(m7 * (score_j - act_scores[7]), 0, "moe top8 sc7");
    constrain_eq!(m7 * (slot_j - act_slots[7]), 0, "moe top8 sl7");
    let _s = check_u16(score_j);
    let _dom = check_u16((1 - sel) * (act_scores[7] - score_j));
    [
      counts[0] + m0, counts[1] + m1, counts[2] + m2, counts[3] + m3,
      counts[4] + m4, counts[5] + m5, counts[6] + m6, counts[7] + m7
    ]
  }

  -- 8-expert streaming chunk for `8/128` MoE routing (`16` chunks = `128` experts!).
  fn scan_chunk8_top8(
    base_id: Field, scores: [Field; 8], slots: [Field; 8],
    ids: [Field; 8], act_scores: [Field; 8], act_slots: [Field; 8],
    counts: [Field; 8]
  ) -> [Field; 8] {
    let c1 = scan_step_top8(base_id,     scores[0], slots[0], ids, act_scores, act_slots, counts);
    let c2 = scan_step_top8(base_id + 1, scores[1], slots[1], ids, act_scores, act_slots, c1);
    let c3 = scan_step_top8(base_id + 2, scores[2], slots[2], ids, act_scores, act_slots, c2);
    let c4 = scan_step_top8(base_id + 3, scores[3], slots[3], ids, act_scores, act_slots, c3);
    let c5 = scan_step_top8(base_id + 4, scores[4], slots[4], ids, act_scores, act_slots, c4);
    let c6 = scan_step_top8(base_id + 5, scores[5], slots[5], ids, act_scores, act_slots, c5);
    let c7 = scan_step_top8(base_id + 6, scores[6], slots[6], ids, act_scores, act_slots, c6);
    scan_step_top8(base_id + 7, scores[7], slots[7], ids, act_scores, act_slots, c7)
  }

  -- Header & finalizer check for Top-8 MoE routing (sorted scores, normalized monotonic weights, `counts == 1`).
  fn verify_moe_top8_header(
    act_scores: [Field; 8], weights: [Field; 8], final_counts: [Field; 8]
  ) -> Field {
    let _s0 = check_u16(act_scores[0]); let _s1 = check_u16(act_scores[1]);
    let _s2 = check_u16(act_scores[2]); let _s3 = check_u16(act_scores[3]);
    let _s4 = check_u16(act_scores[4]); let _s5 = check_u16(act_scores[5]);
    let _s6 = check_u16(act_scores[6]); let _s7 = check_u16(act_scores[7]);
    let _os0 = check_ge_u16(act_scores[0], act_scores[1]);
    let _os1 = check_ge_u16(act_scores[1], act_scores[2]);
    let _os2 = check_ge_u16(act_scores[2], act_scores[3]);
    let _os3 = check_ge_u16(act_scores[3], act_scores[4]);
    let _os4 = check_ge_u16(act_scores[4], act_scores[5]);
    let _os5 = check_ge_u16(act_scores[5], act_scores[6]);
    let _os6 = check_ge_u16(act_scores[6], act_scores[7]);
    let _w0 = check_u16(weights[0]); let _w1 = check_u16(weights[1]);
    let _w2 = check_u16(weights[2]); let _w3 = check_u16(weights[3]);
    let _w4 = check_u16(weights[4]); let _w5 = check_u16(weights[5]);
    let _w6 = check_u16(weights[6]); let _w7 = check_u16(weights[7]);
    let _ow0 = check_ge_u16(weights[0], weights[1]);
    let _ow1 = check_ge_u16(weights[1], weights[2]);
    let _ow2 = check_ge_u16(weights[2], weights[3]);
    let _ow3 = check_ge_u16(weights[3], weights[4]);
    let _ow4 = check_ge_u16(weights[4], weights[5]);
    let _ow5 = check_ge_u16(weights[5], weights[6]);
    let _ow6 = check_ge_u16(weights[6], weights[7]);
    constrain_eq!(
      weights[0] + weights[1] + weights[2] + weights[3]
      + weights[4] + weights[5] + weights[6] + weights[7],
      16384,
      "moe top8 weight sum != 16384"
    );
    constrain_eq!(final_counts[0], 1, "moe top8 count0");
    constrain_eq!(final_counts[1], 1, "moe top8 count1");
    constrain_eq!(final_counts[2], 1, "moe top8 count2");
    constrain_eq!(final_counts[3], 1, "moe top8 count3");
    constrain_eq!(final_counts[4], 1, "moe top8 count4");
    constrain_eq!(final_counts[5], 1, "moe top8 count5");
    constrain_eq!(final_counts[6], 1, "moe top8 count6");
    constrain_eq!(final_counts[7], 1, "moe top8 count7");
    1
  }
}
⟧

def lutTables : List (Generic.Table Nat) := [
  ⟨"u8_inputs", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"u8_id_out", .field, (List.range 256).map fun b => .literal b⟩
]

def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := lutTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "MoeRouter::check_u16",
  "MoeRouter::check_ge_u16",
  "MoeRouter::scan_step_top2",
  "MoeRouter::verify_moe_top2_of_8",
  "MoeRouter::scan_step_top8",
  "MoeRouter::scan_chunk8_top8",
  "MoeRouter::verify_moe_top8_header"
]

/-- Honest host hint provider for `"moe.u16"`, `"moe.match2"`, and `"moe.match8"`. -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "moe.u16", .field x =>
      let n := x.val
      if n < 65536 then
        .ok (.tuple [.field ((n % 256 : Nat) : F), .field ((n / 256 : Nat) : F)])
      else
        .error (.message s!"moe.u16: value {n} >= 65536")
    | "moe.match2", .tuple [.field eid, .field id0, .field id1] =>
      let b0 : F := if eid == id0 then 1 else 0
      let b1 : F := if eid == id1 then 1 else 0
      .ok (.tuple [.field b0, .field b1])
    | "moe.match8", .tuple [.field eid, .tuple ids] =>
      if ids.length == 8 then
        .ok (.tuple (ids.map fun idV =>
          match idV with
          | .field idF => .field (if eid == idF then 1 else 0)
          | _ => .field 0))
      else
        .error (.message "moe.match8: expected 8 ids")
    | _, _ => fallback channel key

/-! ## Section 3: Emitted Prepared Source & Kernel-Checked Static Table -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Quant.MoeRouter.Emitted program publicEntries false
end Emit

private def u8InputsTable : Aiur.Table F :=
  { name := "MoeRouter::u8_inputs", rowType := .tuple [.field],
    rows := (List.range 256).map fun (b : Nat) => .tuple [.field (b : F)] }

private def u8IdOutTable : Aiur.Table F :=
  { name := "MoeRouter::u8_id_out", rowType := .field,
    rows := (List.range 256).map fun (b : Nat) => .field (b : F) }

private def checkU8Map : Aiur.MapDecl :=
  { name := "MoeRouter::check_u8", params := [("x", .field)],
    result := .field, input := "MoeRouter::u8_inputs", output := "MoeRouter::u8_id_out" }

def coreTables : Aiur.Program F := {
  functions := [],
  enums := [],
  tables := [u8InputsTable, u8IdOutTable],
  maps := [checkU8Map]
}

private theorem u8Inputs_nodup : u8InputsTable.rows.Nodup := by
  unfold u8InputsTable
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy h
  rw [List.mem_range] at hx hy
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  have hm : modulus = 18446744069414584321 := rfl
  exact IxCCAiurZkml.natCast_inj (by omega) (by omega) h

private theorem find_u8Inputs : coreTables.findTable? "MoeRouter::u8_inputs" = some u8InputsTable := rfl
private theorem find_u8IdOut : coreTables.findTable? "MoeRouter::u8_id_out" = some u8IdOutTable := rfl

private theorem tables_ok : ∀ t ∈ coreTables.tables, Aiur.checkTable coreTables t = .ok () := by
  intro t ht
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  all_goals
    apply Aiur.checkTable_ok_of (checkNames_fieldsOnly _ _ (by simp [FieldsOnly, u8InputsTable, u8IdOutTable]))
      (by decide +kernel)
    intro row hrow
    simp only [u8InputsTable, u8IdOutTable, List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    simp [Aiur.Value.type, Aiur.Value.wellFormed, u8InputsTable, u8IdOutTable]

private theorem maps_ok : ∀ m ∈ coreTables.maps, Aiur.checkMap coreTables m = .ok () := by
  intro m hm
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) find_u8Inputs find_u8IdOut
    (by decide +kernel) (by decide +kernel)
    (by simp [u8InputsTable, u8IdOutTable]) u8Inputs_nodup

theorem coreTables_checked : Aiur.typecheck coreTables = .ok () :=
  Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tables_ok maps_ok

def source : Generic.Source F := ⟨Emitted.program, coreTables, coreTables_checked⟩
abbrev W : SourceSemantics.World F := source.world

def Matches (prepared : Modules.Prepared program) : Prop :=
  prepared.environment.source.program = Emitted.program ∧
    prepared.environment.source.tables = coreTables

theorem Matches.source_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c => rw [hs] at hp ht; simp only at hp ht; subst hp ht; rfl

theorem Matches.world_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source.world = W := by
  rw [m.source_eq]

/-! ## Section 4: Direct `EvalFn` Soundness Proofs (`check_u16`, `check_ge_u16`, `scan_step_top2`, `verify_moe_top2_of_8`, `scan_step_top8`, `verify_moe_top8_header`) -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem checkU8_not_fn : Emitted.program.sourceFunction? "MoeRouter::check_u8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_check_u16 :
    Emitted.program.sourceFunction? "MoeRouter::check_u16" =
      some { types := [],
             params := Emitted.MoeRouter.check_u16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MoeRouter.check_u16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MoeRouter.check_u16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_ge_u16 :
    Emitted.program.sourceFunction? "MoeRouter::check_ge_u16" =
      some { types := [],
             params := Emitted.MoeRouter.check_ge_u16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MoeRouter.check_ge_u16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MoeRouter.check_ge_u16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_scan_step_top2 :
    Emitted.program.sourceFunction? "MoeRouter::scan_step_top2" =
      some { types := [],
             params := Emitted.MoeRouter.scan_step_top2.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MoeRouter.scan_step_top2.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MoeRouter.scan_step_top2) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_moe_top2_of_8 :
    Emitted.program.sourceFunction? "MoeRouter::verify_moe_top2_of_8" =
      some { types := [],
             params := Emitted.MoeRouter.verify_moe_top2_of_8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MoeRouter.verify_moe_top2_of_8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MoeRouter.verify_moe_top2_of_8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_scan_step_top8 :
    Emitted.program.sourceFunction? "MoeRouter::scan_step_top8" =
      some { types := [],
             params := Emitted.MoeRouter.scan_step_top8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MoeRouter.scan_step_top8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MoeRouter.scan_step_top8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_moe_top8_header :
    Emitted.program.sourceFunction? "MoeRouter::verify_moe_top8_header" =
      some { types := [],
             params := Emitted.MoeRouter.verify_moe_top8_header.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.MoeRouter.verify_moe_top8_header.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.MoeRouter.verify_moe_top8_header) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

theorem lookup_checkU8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "MoeRouter::check_u8" [v] = .ok row) :
    ∃ n : Nat, n < 256 ∧ v = .field (n : F) ∧ (row.toValue : SourceValue F) = .field (n : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "MoeRouter::check_u8" = some checkU8Map := by decide +kernel
  change coreTables.findMap? "MoeRouter::check_u8" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows checkU8Map = u8InputsTable.rows.zip u8IdOutTable.rows := by
    simp [Aiur.Program.mapRows, show checkU8Map.input = "MoeRouter::u8_inputs" from rfl,
      show checkU8Map.output = "MoeRouter::u8_id_out" from rfl, find_u8Inputs, find_u8IdOut]
  change (key, row) ∈ coreTables.mapRows checkU8Map at mem
  rw [hrows] at mem
  simp only [u8InputsTable, u8IdOutTable] at mem
  obtain ⟨n, hn, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hn
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨n, hn, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

private theorem apply_computes {locs : Environment F Nat} {e : Generic.Expr F} {u : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr W [] locs e h r h') (hc : ComputesAt W h locs e u) :
    r = .field u ∧ h' = h := hc r h' ev

/-- Exact `EvalFn` soundness of `MoeRouter::check_u16`: accepted iff `∃ n < 65536, x = (n : F)`. -/
theorem check_u16_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MoeRouter::check_u16" [.field x] h r h') :
    ∃ n : Nat, isU16 n ∧ x = (n : F) ∧ r = .field x ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u16 (by decide +kernel) ev
  dsimp only [Emitted.MoeRouter.check_u16] at body
  obtain ⟨partsV, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  rw [Generic.SourceSemantics.evalExpr_hint_iff] at hHint
  obtain ⟨_, cParts, hKey, hTyped, rfl⟩ := hHint
  obtain ⟨_, hm0⟩ := hKey.var_inv; subst m0
  simp only [source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst,
    Generic.Ty.toCore, List.replicate] at hTyped
  obtain ⟨xs, hlen2, hcParts⟩ := constant_typed_field_tuple (n := 2) hTyped
  rcases xs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
  all_goals simp at hlen2
  rw [hcParts, matchPattern_bind] at hM0; cases hM0
  simp only [List.cons_append, List.nil_append] at body
  set pL : List F := [p0, p1]
  -- lo = check_u8(parts[0])
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hI1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_idx_field (world := W) (h := h) (xs := pL) (i := 0) rfl rfl v1 m1'' hI1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hL1, rfl, hm1⟩ := evalFn_map_lookup_inv checkU8_not_fn hF1; subst m1
  obtain ⟨lo, hlo, _, hR1⟩ := lookup_checkU8_inv hL1
  rw [hR1, matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  -- hi = check_u8(parts[1])
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hI2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_idx_field (world := W) (h := h) (xs := pL) (i := 1) rfl rfl v2 m2'' hI2; subst m2''
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hL2, rfl, hm2⟩ := evalFn_map_lookup_inv checkU8_not_fn hF2; subst m2
  obtain ⟨hi, hhi, _, hR2⟩ := lookup_checkU8_inv hL2
  rw [hR2, matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  -- constrain_eq!(x, lo + 256 * hi)
  obtain ⟨_, m3, _, hEq, hM3, body⟩ := body.letValue_inv
  obtain ⟨lx, mL, ry, hLx, hRy, hxy, _⟩ := evalExpr_assertEq_inv hEq
  obtain ⟨rfl, hmL⟩ := apply_computes hLx (computes_var (n := "x") rfl); subst mL
  obtain ⟨rfl, hm3⟩ := apply_computes hRy
    (computes_add (computes_var (n := "lo") rfl)
      (computes_mul (computes_lit 256) (computes_var (n := "hi") rfl))); subst m3
  have hxEq : x = (lo : F) + 256 * (hi : F) := Value.field.inj hxy
  rw [matchPattern_wildcard] at hM3; cases hM3
  simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := apply_computes body (computes_var (n := "x") rfl)
  refine ⟨lo + 256 * hi, by unfold isU16; omega, ?_, rfl, rfl⟩
  rw [hxEq]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Exact `EvalFn` soundness of `MoeRouter::check_ge_u16`: given `a, b < 65536`, enforces `b ≤ a`! -/
theorem check_ge_u16_eval_sound {a b : Nat} (ha : isU16 a) (hb : isU16 b)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MoeRouter::check_ge_u16" [.field (a : F), .field (b : F)] h r h') :
    b ≤ a ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_check_ge_u16 (by decide +kernel) ev
  dsimp only [Emitted.MoeRouter.check_ge_u16] at body
  obtain ⟨_, m1, _, hC, hM, body⟩ := body.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, _, m0', rfl, hSub, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := apply_computes hSub
    (computes_sub (computes_var (n := "a") rfl) (computes_var (n := "b") rfl)); subst m0'
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨d, hd, hEq, rfl, hm1⟩ := check_u16_eval_sound hFn; subst m1
  rw [matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  exact ⟨(u16_ge_of_sub_eq ha hb hd hEq).1, rfl, rfl⟩

/-! ### Helper Tactics/Lemmas for `scan_step_top2` & `scan_step_top8` -/

private theorem step_let_idx_var {locs : Environment F Nat} {arrNm nm : String}
    {xs : List F} {i : Nat} {v : F} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (harr : locs.find? (·.1 == arrNm) = some (arrNm, .tuple (xs.map Value.field)))
    (hi : xs[i]? = some v)
    (ev : EvalExpr W [] locs (.letValue (.bind nm) (.index (.var arrNm) i) rest) h r h') :
    EvalExpr W [] ((nm, .field v) :: locs) rest h r h' := by
  obtain ⟨inp, m, _, hIdx, hM, body⟩ := ev.letValue_inv
  obtain ⟨rfl, hm⟩ := computes_idx_field (world := W) (h := h) harr hi inp m hIdx; subst m
  rw [matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact body

private theorem step_let_bool_chk {locs : Environment F Nat} {nm : String} {b : F}
    {msg : Assertion} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hb : locs.find? (·.1 == nm) = some (nm, .field b))
    (ev : EvalExpr W [] locs
      (.letValue .wildcard (.builtin (.assertEq msg)
        [.binary .mul (.var nm) (.binary .sub (.var nm) (.literal 1)), .literal 0]) rest) h r h') :
    (b = 0 ∨ b = 1) ∧ EvalExpr W [] locs rest h r h' := by
  obtain ⟨_, m, _, hChk, hM, body⟩ := ev.letValue_inv
  obtain ⟨lx, m1, ry, hL, hR, hxy, _⟩ := evalExpr_assertEq_inv hChk
  have hC := computes_mul (world := W) (h := h) (computes_var hb) (computes_sub (computes_var hb) (computes_lit 1))
  obtain ⟨rfl, hm1⟩ := hC lx m1 hL; subst m1
  obtain ⟨rfl, hm⟩ := hR.literal_inv; subst m
  rw [matchPattern_wildcard] at hM; cases hM
  simp only [List.nil_append] at body
  exact ⟨bool_of_mul_sub_one (Value.field.inj hxy), body⟩

private theorem step_let_bind_chk {locs : Environment F Nat} {mNm vNm arrNm : String}
    {mVal vVal aVal : F} {xs : List F} {idx : Nat} {msg : Assertion}
    {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hm : locs.find? (·.1 == mNm) = some (mNm, .field mVal))
    (hv : locs.find? (·.1 == vNm) = some (vNm, .field vVal))
    (ha : locs.find? (·.1 == arrNm) = some (arrNm, .tuple (xs.map Value.field)))
    (hi : xs[idx]? = some aVal)
    (ev : EvalExpr W [] locs
      (.letValue .wildcard (.builtin (.assertEq msg)
        [.binary .mul (.var mNm) (.binary .sub (.var vNm) (.index (.var arrNm) idx)), .literal 0])
        rest) h r h') :
    (mVal = 1 → vVal = aVal) ∧ EvalExpr W [] locs rest h r h' := by
  obtain ⟨_, m, _, hChk, hM, body⟩ := ev.letValue_inv
  obtain ⟨lx, m1, ry, hL, hR, hxy, _⟩ := evalExpr_assertEq_inv hChk
  have hC := computes_mul (world := W) (h := h) (computes_var hm)
    (computes_sub (computes_var hv) (computes_idx_field ha hi))
  obtain ⟨rfl, hm1⟩ := hC lx m1 hL; subst m1
  obtain ⟨rfl, hm⟩ := hR.literal_inv; subst m
  rw [matchPattern_wildcard] at hM; cases hM
  simp only [List.nil_append] at body
  refine ⟨fun h1 => ?_, body⟩
  have hz := Value.field.inj hxy
  rw [h1, one_mul] at hz
  exact sub_eq_zero.mp hz

private theorem step_let_check_u16_idx {locs : Environment F Nat} {bindNm arrNm : String}
    {xs : List F} {i : Nat} {xi : F} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (harr : locs.find? (·.1 == arrNm) = some (arrNm, .tuple (xs.map Value.field)))
    (hi : xs[i]? = some xi)
    (ev : EvalExpr W [] locs
      (.letValue (.bind bindNm)
        (.call "MoeRouter::check_u16" (some []) [.index (.var arrNm) i]) rest) h r h') :
    ∃ n : Nat, isU16 n ∧ xi = (n : F) ∧
      EvalExpr W [] ((bindNm, .field (n : F)) :: locs) rest h r h' := by
  obtain ⟨_, m1, _, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, _, m0', rfl, hIdx, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) harr hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨n, hn, hxi, rfl, hm1⟩ := check_u16_eval_sound hFn; subst m1
  rw [matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  rw [hxi] at body
  exact ⟨n, hn, hxi, body⟩

private theorem step_let_check_ge_u16_idx {locs : Environment F Nat} {bindNm arrNm : String}
    {xs : List F} {i j : Nat} {ai aj : Nat} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (harr : locs.find? (·.1 == arrNm) = some (arrNm, .tuple (xs.map Value.field)))
    (hi : xs[i]? = some (ai : F)) (hj : xs[j]? = some (aj : F))
    (hai : isU16 ai) (haj : isU16 aj)
    (ev : EvalExpr W [] locs
      (.letValue (.bind bindNm)
        (.call "MoeRouter::check_ge_u16" (some []) [.index (.var arrNm) i, .index (.var arrNm) j])
        rest) h r h') :
    aj ≤ ai ∧ EvalExpr W [] ((bindNm, .field 1) :: locs) rest h r h' := by
  obtain ⟨_, m1, _, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, _, m0', rfl, hI0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) harr hi v0 m0' hI0; subst m0'
  obtain ⟨v1, _, m1'', rfl, hI1, hNil⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_idx_field (world := W) (h := h) harr hj v1 m1'' hI1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨hle, rfl, hm1⟩ := check_ge_u16_eval_sound hai haj hFn; subst m1
  rw [matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨hle, body⟩

/-- Exact `EvalFn` soundness of `MoeRouter::scan_step_top2`. -/
theorem scan_step_top2_eval_sound {eid scoreF slotF id0 id1 as0F sl0 sl1 c0 c1 : F}
    {tauN : Nat} (htau : isU16 tauN)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MoeRouter::scan_step_top2"
      [.field eid, .field scoreF, .field slotF,
       .tuple [.field id0, .field id1],
       .tuple [.field as0F, .field (tauN : F)],
       .tuple [.field sl0, .field sl1],
       .tuple [.field c0, .field c1]] h r h') :
    ∃ (scoreN : Nat) (b0 b1 : Nat),
      isU16 scoreN ∧ scoreF = (scoreN : F) ∧
      (b0 = 0 ∨ b0 = 1) ∧ (b1 = 0 ∨ b1 = 1) ∧ b0 + b1 ≤ 1 ∧
      (b0 = 1 → eid = id0 ∧ (scoreN : F) = as0F ∧ slotF = sl0) ∧
      (b1 = 1 → eid = id1 ∧ scoreN = tauN ∧ slotF = sl1) ∧
      (b0 = 0 → b1 = 0 → scoreN ≤ tauN) ∧
      r = .tuple [.field (c0 + (b0 : F)), .field (c1 + (b1 : F))] ∧ h' = h := by
  have body := EvalFn.function_inv find_scan_step_top2 (by decide +kernel) ev
  dsimp only [Emitted.MoeRouter.scan_step_top2] at body
  -- hint m : [Field; 2]
  obtain ⟨mV, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  rw [Generic.SourceSemantics.evalExpr_hint_iff] at hHint
  obtain ⟨_, cM, hKey, hTyped, rfl⟩ := hHint
  -- Key is `(expert_id, ids[0], ids[1])` — evaluate tuple key to prove heap unchanged (`m0 = h`)
  obtain ⟨kvals, hKA, _⟩ := hKey.tuple_inv
  obtain ⟨kv0, _, km0, rfl, hKV0, hKA1⟩ := hKA.cons_inv
  obtain ⟨_, hkm0⟩ := hKV0.var_inv; subst km0
  obtain ⟨kv1, _, km1, rfl, hKV1, hKA2⟩ := hKA1.cons_inv
  obtain ⟨_, hkm1⟩ := computes_idx_field (world := W) (h := h) (n := "ids") (xs := [id0, id1]) (i := 0) rfl rfl kv1 km1 hKV1; subst km1
  obtain ⟨kv2, _, km2, rfl, hKV2, hKNil⟩ := hKA2.cons_inv
  obtain ⟨_, hkm2⟩ := computes_idx_field (world := W) (h := h) (n := "ids") (xs := [id0, id1]) (i := 1) rfl rfl kv2 km2 hKV2; subst km2
  obtain ⟨rfl, hm0⟩ := hKNil.nil_inv; subst m0
  simp only [source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst,
    Generic.Ty.toCore, List.replicate] at hTyped
  obtain ⟨mxs, hlen2, hcM⟩ := constant_typed_field_tuple (n := 2) hTyped
  rcases mxs with _ | ⟨mf0, _ | ⟨mf1, _ | _⟩⟩
  all_goals simp at hlen2
  rw [hcM, matchPattern_bind] at hM0; cases hM0
  simp only [List.cons_append, List.nil_append] at body
  set mL : List F := [mf0, mf1]
  have body := step_let_idx_var (arrNm := "m") (nm := "m0") (xs := mL) (i := 0) rfl rfl body
  have body := step_let_idx_var (arrNm := "m") (nm := "m1") (xs := mL) (i := 1) rfl rfl body
  obtain ⟨hm0b, body⟩ := step_let_bool_chk (nm := "m0") rfl body
  obtain ⟨hm1b, body⟩ := step_let_bool_chk (nm := "m1") rfl body
  -- sel = m0 + m1
  obtain ⟨selV, mSel, _, hSel, hMSel, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmSel⟩ := apply_computes hSel
    (computes_add (computes_var (n := "m0") rfl) (computes_var (n := "m1") rfl))
  subst mSel
  rw [matchPattern_bind] at hMSel; cases hMSel
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨hselb, body⟩ := step_let_bool_chk (nm := "sel") rfl body
  -- bind id0, score0, slot0, id1, score1, slot1
  obtain ⟨hId0, body⟩ := step_let_bind_chk (mNm := "m0") (vNm := "expert_id") (arrNm := "ids") (xs := [id0, id1]) (idx := 0) rfl rfl rfl rfl body
  obtain ⟨hSc0, body⟩ := step_let_bind_chk (mNm := "m0") (vNm := "score_j") (arrNm := "act_scores") (xs := [as0F, (tauN : F)]) (idx := 0) rfl rfl rfl rfl body
  obtain ⟨hSl0, body⟩ := step_let_bind_chk (mNm := "m0") (vNm := "slot_j") (arrNm := "act_slots") (xs := [sl0, sl1]) (idx := 0) rfl rfl rfl rfl body
  obtain ⟨hId1, body⟩ := step_let_bind_chk (mNm := "m1") (vNm := "expert_id") (arrNm := "ids") (xs := [id0, id1]) (idx := 1) rfl rfl rfl rfl body
  obtain ⟨hSc1, body⟩ := step_let_bind_chk (mNm := "m1") (vNm := "score_j") (arrNm := "act_scores") (xs := [as0F, (tauN : F)]) (idx := 1) rfl rfl rfl rfl body
  obtain ⟨hSl1, body⟩ := step_let_bind_chk (mNm := "m1") (vNm := "slot_j") (arrNm := "act_slots") (xs := [sl0, sl1]) (idx := 1) rfl rfl rfl rfl body
  -- _s = check_u16(score_j)
  obtain ⟨_, mS, _, hCS, hMS, body⟩ := body.letValue_inv
  obtain ⟨vsS, mS', hAS, hFS⟩ := hCS.call_inv
  obtain ⟨vS, _, mS'', rfl, hVS, hNS⟩ := hAS.cons_inv
  obtain ⟨rfl, hmS''⟩ := computes_var (world := W) (h := h) (n := "score_j") rfl vS mS'' hVS; subst mS''
  obtain ⟨rfl, hmS'⟩ := hNS.nil_inv; subst mS'
  simp only [instanceName_plain_some] at hFS
  obtain ⟨scoreN, hscU16, hscEq, rfl, hmS⟩ := check_u16_eval_sound hFS; subst mS
  rw [matchPattern_bind] at hMS; cases hMS
  simp only [List.cons_append, List.nil_append] at body
  -- _dom = check_u16((1 - sel) * (act_scores[1] - score_j))
  obtain ⟨_, mD, _, hCD, hMD, body⟩ := body.letValue_inv
  obtain ⟨vsD, mD', hAD, hFD⟩ := hCD.call_inv
  obtain ⟨vD, _, mD'', rfl, hVD, hND⟩ := hAD.cons_inv
  obtain ⟨rfl, hmD''⟩ := apply_computes hVD
    (computes_mul
      (computes_sub (computes_lit 1) (computes_var (n := "sel") rfl))
      (computes_sub (computes_idx_field (n := "act_scores") (xs := [as0F, (tauN : F)]) (i := 1) rfl rfl) (computes_var (n := "score_j") rfl)))
  subst mD''
  obtain ⟨rfl, hmD'⟩ := hND.nil_inv; subst mD'
  simp only [instanceName_plain_some] at hFD
  obtain ⟨domN, hdomU16, hdomEq, rfl, hmD⟩ := check_u16_eval_sound hFD; subst mD
  rw [matchPattern_bind] at hMD; cases hMD
  simp only [List.cons_append, List.nil_append] at body
  -- return [counts[0] + m0, counts[1] + m1]
  obtain ⟨outVs, hOutA, rfl⟩ := body.array_inv
  obtain ⟨o0, _, mo0, rfl, ho0, hOutA1⟩ := hOutA.cons_inv
  obtain ⟨rfl, hmo0⟩ := apply_computes ho0
    (computes_add (computes_idx_field (n := "counts") (xs := [c0, c1]) (i := 0) rfl rfl) (computes_var (n := "m0") rfl)); subst mo0
  obtain ⟨o1, _, mo1, rfl, ho1, hOutNil⟩ := hOutA1.cons_inv
  obtain ⟨rfl, hmo1⟩ := apply_computes ho1
    (computes_add (computes_idx_field (n := "counts") (xs := [c0, c1]) (i := 1) rfl rfl) (computes_var (n := "m1") rfl)); subst mo1
  obtain ⟨rfl, rfl⟩ := hOutNil.nil_inv
  obtain ⟨b0, hb0, rfl⟩ := bit_nat_of_field hm0b
  obtain ⟨b1, hb1, rfl⟩ := bit_nat_of_field hm1b
  have hsumLe : b0 + b1 ≤ 1 := by
    have hNatCast : ((b0 : F) + (b1 : F)) = ((b0 + b1 : Nat) : F) := by rw [Nat.cast_add]
    rw [hNatCast] at hselb
    have hm : modulus = 18446744069414584321 := rfl
    rcases hselb with h0 | h1
    · have := IxCCAiurZkml.natCast_inj (a := b0 + b1) (b := 0) (by omega) (by omega) (by simpa using h0)
      omega
    · have := IxCCAiurZkml.natCast_inj (a := b0 + b1) (b := 1) (by omega) (by omega) (by simpa using h1)
      omega
  refine ⟨scoreN, b0, b1, hscU16, hscEq, hb0, hb1, hsumLe, ?_, ?_, ?_, rfl, rfl⟩
  · intro hb01
    have hf1 : (b0 : F) = 1 := by rw [hb01]; simp
    exact ⟨hId0 hf1, hscEq ▸ hSc0 hf1, hSl0 hf1⟩
  · intro hb11
    have hf1 : (b1 : F) = 1 := by rw [hb11]; simp
    have hEqSc : (scoreN : F) = (tauN : F) := hscEq ▸ hSc1 hf1
    have hm : modulus = 18446744069414584321 := rfl
    have hscNat := IxCCAiurZkml.natCast_inj (by unfold isU16 at hscU16; omega)
      (by unfold isU16 at htau; omega) hEqSc
    exact ⟨hId1 hf1, hscNat, hSl1 hf1⟩
  · intro hb00 hb10
    rw [hb00, hb10, hscEq] at hdomEq
    simp only [Nat.cast_zero, add_zero, sub_zero, one_mul] at hdomEq
    exact (u16_ge_of_sub_eq htau hscU16 hdomU16 hdomEq).1

/-- Helper: step through one `let cNext = scan_step_top2(j, scores[j], slots[j], ids, act_scores, act_slots, cPrev)` call. -/
private theorem step_let_scan_top2 {locs : Environment F Nat} {j : Nat}
    {prevNm nextNm : String} {c0 c1 id0 id1 as0F sl0 sl1 scF slF : F} {tauN : Nat}
    {scoresF slotsF : List F} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (htau : isU16 tauN)
    (hSc : locs.find? (·.1 == "scores") = some ("scores", .tuple (scoresF.map Value.field)))
    (hSl : locs.find? (·.1 == "slots") = some ("slots", .tuple (slotsF.map Value.field)))
    (hIds : locs.find? (·.1 == "ids") = some ("ids", .tuple [.field id0, .field id1]))
    (hAs : locs.find? (·.1 == "act_scores") = some ("act_scores", .tuple [.field as0F, .field (tauN : F)]))
    (hAsl : locs.find? (·.1 == "act_slots") = some ("act_slots", .tuple [.field sl0, .field sl1]))
    (hC : locs.find? (·.1 == prevNm) = some (prevNm, .tuple [.field c0, .field c1]))
    (hScJ : scoresF[j]? = some scF) (hSlJ : slotsF[j]? = some slF)
    (ev : EvalExpr W [] locs
      (.letValue (.bind nextNm)
        (.call "MoeRouter::scan_step_top2" (some [])
          [.literal (j : F), .index (.var "scores") j, .index (.var "slots") j,
           .var "ids", .var "act_scores", .var "act_slots", .var prevNm]) rest) h r h') :
    ∃ (scN b0 b1 : Nat),
      isU16 scN ∧ scF = (scN : F) ∧
      (b0 = 0 ∨ b0 = 1) ∧ (b1 = 0 ∨ b1 = 1) ∧ b0 + b1 ≤ 1 ∧
      (b0 = 1 → (j : F) = id0 ∧ (scN : F) = as0F ∧ slF = sl0) ∧
      (b1 = 1 → (j : F) = id1 ∧ scN = tauN ∧ slF = sl1) ∧
      (b0 = 0 → b1 = 0 → scN ≤ tauN) ∧
      EvalExpr W [] ((nextNm, .tuple [.field (c0 + (b0 : F)), .field (c1 + (b1 : F))]) :: locs) rest h r h' := by
  obtain ⟨_, m1, _, hCall, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hA0, hFn⟩ := hCall.call_inv
  obtain ⟨v0, _, m0', rfl, hE0, hA1⟩ := hA0.cons_inv
  obtain ⟨rfl, hm0'⟩ := hE0.literal_inv; subst m0'
  obtain ⟨v1, _, m1'', rfl, hE1, hA2⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_idx_field (world := W) (h := h) hSc hScJ v1 m1'' hE1; subst m1''
  obtain ⟨v2, _, m2'', rfl, hE2, hA3⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_idx_field (world := W) (h := h) hSl hSlJ v2 m2'' hE2; subst m2''
  obtain ⟨v3, _, m3'', rfl, hE3, hA4⟩ := hA3.cons_inv
  obtain ⟨hl3, hm3''⟩ := hE3.var_inv; subst m3''; rw [hIds] at hl3; cases hl3
  obtain ⟨v4, _, m4'', rfl, hE4, hA5⟩ := hA4.cons_inv
  obtain ⟨hl4, hm4''⟩ := hE4.var_inv; subst m4''; rw [hAs] at hl4; cases hl4
  obtain ⟨v5, _, m5'', rfl, hE5, hA6⟩ := hA5.cons_inv
  obtain ⟨hl5, hm5''⟩ := hE5.var_inv; subst m5''; rw [hAsl] at hl5; cases hl5
  obtain ⟨v6, _, m6'', rfl, hE6, hNil⟩ := hA6.cons_inv
  obtain ⟨hl6, hm6''⟩ := hE6.var_inv; subst m6''; rw [hC] at hl6; cases hl6
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨scN, b0, b1, hscU16, hscEq, hb0, hb1, hsum, hB0, hB1, hDom, rfl, hm1⟩ :=
    scan_step_top2_eval_sound htau hFn
  subst m1
  rw [matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨scN, b0, b1, hscU16, hscEq, hb0, hb1, hsum, hB0, hB1, hDom, body⟩

/-- **Exact `EvalFn` Soundness of `MoeRouter::verify_moe_top2_of_8`**:
Proves ALL 6 cryptographic MoE top-2/8 invariants (`IsValidMoeTopK 8 2`) directly from
any accepting evaluation — zero external range/distinctness/ordering hypotheses! -/
theorem verify_moe_top2_of_8_eval_sound
    {scoresF slotsF : List F} {id0 id1 as0F as1F sl0 sl1 w0F w1F : F}
    (hScLen : scoresF.length = 8) (hSlLen : slotsF.length = 8)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "MoeRouter::verify_moe_top2_of_8"
      [.tuple (scoresF.map Value.field), .tuple (slotsF.map Value.field),
       .tuple [.field id0, .field id1], .tuple [.field as0F, .field as1F],
       .tuple [.field sl0, .field sl1], .tuple [.field w0F, .field w1F]] h r h') :
    ∃ (scoresN : List Nat) (i0 i1 as0N as1N w0N w1N : Nat),
      scoresF = scoresN.map (fun (n : Nat) => (n : F)) ∧
      id0 = (i0 : F) ∧ id1 = (i1 : F) ∧
      as0F = (as0N : F) ∧ as1F = (as1N : F) ∧
      w0F = (w0N : F) ∧ w1F = (w1N : F) ∧
      IsValidMoeTopK 8 2 scoresN slotsF [i0, i1] [as0N, as1N] [sl0, sl1] [w0N, w1N] ∧
      r = .field 1 ∧ h' = h := by
  rcases scoresF with _ | ⟨sf0, _ | ⟨sf1, _ | ⟨sf2, _ | ⟨sf3, _ | ⟨sf4, _ | ⟨sf5, _ | ⟨sf6, _ | ⟨sf7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hScLen
  rcases slotsF with _ | ⟨lf0, _ | ⟨lf1, _ | ⟨lf2, _ | ⟨lf3, _ | ⟨lf4, _ | ⟨lf5, _ | ⟨lf6, _ | ⟨lf7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hSlLen
  have body := EvalFn.function_inv find_verify_moe_top2_of_8 (by decide +kernel) ev
  dsimp only [Emitted.MoeRouter.verify_moe_top2_of_8] at body
  set scL : List F := [sf0, sf1, sf2, sf3, sf4, sf5, sf6, sf7]
  set slL : List F := [lf0, lf1, lf2, lf3, lf4, lf5, lf6, lf7]
  -- Check act_scores[0], act_scores[1], act_scores[0] >= act_scores[1]
  obtain ⟨as0N, has0U16, rfl, body⟩ := step_let_check_u16_idx (arrNm := "act_scores") (i := 0) (xs := [as0F, as1F]) rfl rfl body
  obtain ⟨as1N, has1U16, rfl, body⟩ := step_let_check_u16_idx (arrNm := "act_scores") (i := 1) (xs := [(as0N : F), as1F]) rfl rfl body
  obtain ⟨hOrdS, body⟩ := step_let_check_ge_u16_idx (arrNm := "act_scores") (i := 0) (j := 1) (xs := [(as0N : F), (as1N : F)]) rfl rfl rfl has0U16 has1U16 body
  -- Check weights[0], weights[1], weights[0] >= weights[1], weights[0] + weights[1] == 16384
  obtain ⟨w0N, hw0U16, rfl, body⟩ := step_let_check_u16_idx (arrNm := "weights") (i := 0) (xs := [w0F, w1F]) rfl rfl body
  obtain ⟨w1N, hw1U16, rfl, body⟩ := step_let_check_u16_idx (arrNm := "weights") (i := 1) (xs := [(w0N : F), w1F]) rfl rfl body
  obtain ⟨hOrdW, body⟩ := step_let_check_ge_u16_idx (arrNm := "weights") (i := 0) (j := 1) (xs := [(w0N : F), (w1N : F)]) rfl rfl rfl hw0U16 hw1U16 body
  obtain ⟨_, mWsum, _, hWSum, hMWSum, body⟩ := body.letValue_inv
  obtain ⟨lxW, mLW, ryW, hLxW, hRyW, hxyW, _⟩ := evalExpr_assertEq_inv hWSum
  obtain ⟨rfl, hmLW⟩ := apply_computes hLxW
    (computes_add
      (computes_idx_field (n := "weights") (xs := [(w0N : F), (w1N : F)]) (i := 0) rfl rfl)
      (computes_idx_field (n := "weights") (xs := [(w0N : F), (w1N : F)]) (i := 1) rfl rfl))
  subst mLW
  obtain ⟨rfl, hmWsum⟩ := hRyW.literal_inv; subst mWsum
  have hWSumF : (w0N : F) + (w1N : F) = (16384 : F) := Value.field.inj hxyW
  have hm : modulus = 18446744069414584321 := rfl
  have hWSumN : w0N + w1N = 16384 := by
    rw [← Nat.cast_add] at hWSumF
    exact IxCCAiurZkml.natCast_inj (by unfold isU16 at hw0U16 hw1U16; omega) (by omega) hWSumF
  rw [matchPattern_wildcard] at hMWSum; cases hMWSum
  simp only [List.nil_append] at body
  -- let c0 = [0, 0]
  obtain ⟨c0V, mC0, _, hC0Arr, hMC0, body⟩ := body.letValue_inv
  obtain ⟨c0Vs, hC0As, rfl⟩ := hC0Arr.array_inv
  obtain ⟨z0, _, mz0, rfl, hz0, hC0As1⟩ := hC0As.cons_inv
  obtain ⟨rfl, hmz0⟩ := hz0.literal_inv; subst mz0
  obtain ⟨z1, _, mz1, rfl, hz1, hC0Nil⟩ := hC0As1.cons_inv
  obtain ⟨rfl, hmz1⟩ := hz1.literal_inv; subst mz1
  obtain ⟨rfl, hmC0⟩ := hC0Nil.nil_inv; subst mC0
  rw [matchPattern_bind] at hMC0; cases hMC0
  simp only [List.cons_append, List.nil_append] at body
  -- 8 scan steps j = 0..7
  obtain ⟨s0, b00, b01, hs0, rfl, hb00, hb01, hsm0, hA00, hA01, hD0, body⟩ := step_let_scan_top2 (j := 0) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s1, b10, b11, hs1, rfl, hb10, hb11, hsm1, hA10, hA11, hD1, body⟩ := step_let_scan_top2 (j := 1) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s2, b20, b21, hs2, rfl, hb20, hb21, hsm2, hA20, hA21, hD2, body⟩ := step_let_scan_top2 (j := 2) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s3, b30, b31, hs3, rfl, hb30, hb31, hsm3, hA30, hA31, hD3, body⟩ := step_let_scan_top2 (j := 3) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s4, b40, b41, hs4, rfl, hb40, hb41, hsm4, hA40, hA41, hD4, body⟩ := step_let_scan_top2 (j := 4) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s5, b50, b51, hs5, rfl, hb50, hb51, hsm5, hA50, hA51, hD5, body⟩ := step_let_scan_top2 (j := 5) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s6, b60, b61, hs6, rfl, hb60, hb61, hsm6, hA60, hA61, hD6, body⟩ := step_let_scan_top2 (j := 6) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨s7, b70, b71, hs7, rfl, hb70, hb71, hsm7, hA70, hA71, hD7, body⟩ := step_let_scan_top2 (j := 7) has1U16 rfl rfl rfl rfl rfl rfl rfl rfl body
  -- constrain_eq!(c8[0], 1); constrain_eq!(c8[1], 1); 1
  set c8List : List F :=
    [0 + (b00 : F) + (b10 : F) + (b20 : F) + (b30 : F) + (b40 : F) + (b50 : F) + (b60 : F) + (b70 : F),
     0 + (b01 : F) + (b11 : F) + (b21 : F) + (b31 : F) + (b41 : F) + (b51 : F) + (b61 : F) + (b71 : F)]
  obtain ⟨_, mF0, _, hEqF0, hMF0, body⟩ := body.letValue_inv
  obtain ⟨lxF0, mLF0, ryF0, hLxF0, hRyF0, hxyF0, _⟩ := evalExpr_assertEq_inv hEqF0
  obtain ⟨rfl, hmLF0⟩ := computes_idx_field (world := W) (h := h) (n := "c8") (xs := c8List) (i := 0) rfl rfl lxF0 mLF0 hLxF0; subst mLF0
  obtain ⟨rfl, hmF0⟩ := hRyF0.literal_inv; subst mF0
  have hCnt0F := Value.field.inj hxyF0
  rw [matchPattern_wildcard] at hMF0; cases hMF0
  simp only [List.nil_append] at body
  obtain ⟨_, mF1, _, hEqF1, hMF1, body⟩ := body.letValue_inv
  obtain ⟨lxF1, mLF1, ryF1, hLxF1, hRyF1, hxyF1, _⟩ := evalExpr_assertEq_inv hEqF1
  obtain ⟨rfl, hmLF1⟩ := computes_idx_field (world := W) (h := h) (n := "c8") (xs := c8List) (i := 1) rfl rfl lxF1 mLF1 hLxF1; subst mLF1
  obtain ⟨rfl, hmF1⟩ := hRyF1.literal_inv; subst mF1
  have hCnt1F := Value.field.inj hxyF1
  rw [matchPattern_wildcard] at hMF1; cases hMF1
  simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  -- Convert field count sums `0 + b0r + ... + b7r = 1` to exact `Nat` equations!
  have hCnt0N : b00 + b10 + b20 + b30 + b40 + b50 + b60 + b70 = 1 := by
    have hc : ((b00 + b10 + b20 + b30 + b40 + b50 + b60 + b70 : Nat) : F) = (1 : F) := by
      simpa only [Nat.cast_add, zero_add] using hCnt0F
    exact IxCCAiurZkml.natCast_inj (by omega) (by omega) hc
  have hCnt1N : b01 + b11 + b21 + b31 + b41 + b51 + b61 + b71 = 1 := by
    have hc : ((b01 + b11 + b21 + b31 + b41 + b51 + b61 + b71 : Nat) : F) = (1 : F) := by
      simpa only [Nat.cast_add, zero_add] using hCnt1F
    exact IxCCAiurZkml.natCast_inj (by omega) (by omega) hc
  -- Extract exact unique expert indices `i0, i1 ∈ {0..7}` from `b_j0`, `b_j1`!
  set scoresN : List Nat := [s0, s1, s2, s3, s4, s5, s6, s7]
  set b0s : List Nat := [b00, b10, b20, b30, b40, b50, b60, b70]
  set b1s : List Nat := [b01, b11, b21, b31, b41, b51, b61, b71]
  have exIdx : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : Nat),
      (x0 = 0 ∨ x0 = 1) → (x1 = 0 ∨ x1 = 1) → (x2 = 0 ∨ x2 = 1) → (x3 = 0 ∨ x3 = 1) →
      (x4 = 0 ∨ x4 = 1) → (x5 = 0 ∨ x5 = 1) → (x6 = 0 ∨ x6 = 1) → (x7 = 0 ∨ x7 = 1) →
      x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = 1 →
      ∃ idx : Nat, idx < 8 ∧ [x0, x1, x2, x3, x4, x5, x6, x7][idx]? = some 1 ∧
        ∀ j < 8, j ≠ idx → [x0, x1, x2, x3, x4, x5, x6, x7][j]? = some 0 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 h0 h1 h2 h3 h4 h5 h6 h7 hsum
    rcases h0 with rfl | rfl
    · rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · rcases h3 with rfl | rfl
          · rcases h4 with rfl | rfl
            · rcases h5 with rfl | rfl
              · rcases h6 with rfl | rfl
                · have : x7 = 1 := by omega
                  subst this; refine ⟨7, by omega, rfl, ?_⟩
                  intro j hj hne; match j, hj, hne with
                  | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ => rfl
                  | 7, _, hne => exact absurd rfl hne
                  | _ + 8, hj, _ => omega
                · have : x7 = 0 := by omega
                  subst this; refine ⟨6, by omega, rfl, ?_⟩
                  intro j hj hne; match j, hj, hne with
                  | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 7, _, _ => rfl
                  | 6, _, hne => exact absurd rfl hne
                  | _ + 8, hj, _ => omega
              · have : x6 = 0 ∧ x7 = 0 := by omega
                rcases this with ⟨rfl, rfl⟩; refine ⟨5, by omega, rfl, ?_⟩
                intro j hj hne; match j, hj, hne with
                | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 6, _, _ | 7, _, _ => rfl
                | 5, _, hne => exact absurd rfl hne
                | _ + 8, hj, _ => omega
            · have : x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by omega
              rcases this with ⟨rfl, rfl, rfl⟩; refine ⟨4, by omega, rfl, ?_⟩
              intro j hj hne; match j, hj, hne with
              | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
              | 4, _, hne => exact absurd rfl hne
              | _ + 8, hj, _ => omega
          · have : x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by omega
            rcases this with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨3, by omega, rfl, ?_⟩
            intro j hj hne; match j, hj, hne with
            | 0, _, _ | 1, _, _ | 2, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
            | 3, _, hne => exact absurd rfl hne
            | _ + 8, hj, _ => omega
        · have : x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by omega
          rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩; refine ⟨2, by omega, rfl, ?_⟩
          intro j hj hne; match j, hj, hne with
          | 0, _, _ | 1, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
          | 2, _, hne => exact absurd rfl hne
          | _ + 8, hj, _ => omega
      · have : x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; refine ⟨1, by omega, rfl, ?_⟩
        intro j hj hne; match j, hj, hne with
        | 0, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
        | 1, _, hne => exact absurd rfl hne
        | _ + 8, hj, _ => omega
    · have : x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; refine ⟨0, by omega, rfl, ?_⟩
      intro j hj hne; match j, hj, hne with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
      | 0, _, hne => exact absurd rfl hne
      | _ + 8, hj, _ => omega
  obtain ⟨i0, hi0, hi0One, hi0Zero⟩ := exIdx b00 b10 b20 b30 b40 b50 b60 b70 hb00 hb10 hb20 hb30 hb40 hb50 hb60 hb70 hCnt0N
  obtain ⟨i1, hi1, hi1One, hi1Zero⟩ := exIdx b01 b11 b21 b31 b41 b51 b61 b71 hb01 hb11 hb21 hb31 hb41 hb51 hb61 hb71 hCnt1N
  have hNe : i0 ≠ i1 := by
    intro hEq; subst hEq
    match i0, hi0, hi0One, hi1One with
    | 0, _, h0, h1 => cases h0; cases h1; omega
    | 1, _, h0, h1 => cases h0; cases h1; omega
    | 2, _, h0, h1 => cases h0; cases h1; omega
    | 3, _, h0, h1 => cases h0; cases h1; omega
    | 4, _, h0, h1 => cases h0; cases h1; omega
    | 5, _, h0, h1 => cases h0; cases h1; omega
    | 6, _, h0, h1 => cases h0; cases h1; omega
    | 7, _, h0, h1 => cases h0; cases h1; omega
  have hBind0 : (i0 : F) = id0 ∧ as0N = scoresN[i0]'hi0 ∧ sl0 = slL[i0]'hi0 := by
    have hEqNat : ∀ sN, isU16 sN → (sN : F) = (as0N : F) → as0N = sN := fun sN hsN hEq =>
      (IxCCAiurZkml.natCast_inj (by unfold isU16 at hsN; omega) (by unfold isU16 at has0U16; omega) hEq).symm
    match i0, hi0, hi0One with
    | 0, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA00 rfl; exact ⟨a, hEqNat s0 hs0 b, c.symm⟩
    | 1, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA10 rfl; exact ⟨a, hEqNat s1 hs1 b, c.symm⟩
    | 2, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA20 rfl; exact ⟨a, hEqNat s2 hs2 b, c.symm⟩
    | 3, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA30 rfl; exact ⟨a, hEqNat s3 hs3 b, c.symm⟩
    | 4, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA40 rfl; exact ⟨a, hEqNat s4 hs4 b, c.symm⟩
    | 5, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA50 rfl; exact ⟨a, hEqNat s5 hs5 b, c.symm⟩
    | 6, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA60 rfl; exact ⟨a, hEqNat s6 hs6 b, c.symm⟩
    | 7, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA70 rfl; exact ⟨a, hEqNat s7 hs7 b, c.symm⟩
  have hBind1 : (i1 : F) = id1 ∧ as1N = scoresN[i1]'hi1 ∧ sl1 = slL[i1]'hi1 := by
    match i1, hi1, hi1One with
    | 0, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA01 rfl; exact ⟨a, b.symm, c.symm⟩
    | 1, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA11 rfl; exact ⟨a, b.symm, c.symm⟩
    | 2, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA21 rfl; exact ⟨a, b.symm, c.symm⟩
    | 3, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA31 rfl; exact ⟨a, b.symm, c.symm⟩
    | 4, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA41 rfl; exact ⟨a, b.symm, c.symm⟩
    | 5, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA51 rfl; exact ⟨a, b.symm, c.symm⟩
    | 6, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA61 rfl; exact ⟨a, b.symm, c.symm⟩
    | 7, _, h1 => cases h1; obtain ⟨a, b, c⟩ := hA71 rfl; exact ⟨a, b.symm, c.symm⟩
  refine ⟨scoresN, i0, i1, as0N, as1N, w0N, w1N, rfl, hBind0.1.symm, hBind1.1.symm,
    rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  refine {
    scoresLen := rfl, slotsLen := rfl, idsLen := rfl, actScoresLen := rfl,
    actSlotsLen := rfl, weightsLen := rfl,
    allScoresU16 := fun x hx => by
      simp only [scoresN, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,
    idsInBounds := fun r hr => by match r, hr with | 0, _ => exact hi0 | 1, _ => exact hi1,
    idsDistinct := by simp [hNe],
    scoresBound := fun r hr => by
      match r, hr with | 0, _ => exact hBind0.2.1 | 1, _ => exact hBind1.2.1,
    slotsBound := fun r hr => by
      match r, hr with | 0, _ => exact hBind0.2.2 | 1, _ => exact hBind1.2.2,
    activeSorted := fun r1 r2 h12 hr2 => by
      match r1, r2, h12, hr2 with
      | 0, 0, _, _ => exact Nat.le_refl _
      | 0, 1, _, _ => exact hOrdS
      | 1, 1, _, _ => exact Nat.le_refl _
      | 1, 0, h12, _ => omega
      | _, _ + 2, _, hr2 => omega
      | _ + 2, _, h12, hr2 => omega,
    dominatesUnselected := fun j hj hnot r hr => by
      have hne0 : j ≠ i0 := fun heq => hnot (by simp [heq])
      have hne1 : j ≠ i1 := fun heq => hnot (by simp [heq])
      have hz0 := hi0Zero j hj hne0
      have hz1 := hi1Zero j hj hne1
      have hleTau : scoresN[j]'hj ≤ as1N := by
        match j, hj, hz0, hz1 with
        | 0, _, h0, h1 => cases h0; cases h1; exact hD0 rfl rfl
        | 1, _, h0, h1 => cases h0; cases h1; exact hD1 rfl rfl
        | 2, _, h0, h1 => cases h0; cases h1; exact hD2 rfl rfl
        | 3, _, h0, h1 => cases h0; cases h1; exact hD3 rfl rfl
        | 4, _, h0, h1 => cases h0; cases h1; exact hD4 rfl rfl
        | 5, _, h0, h1 => cases h0; cases h1; exact hD5 rfl rfl
        | 6, _, h0, h1 => cases h0; cases h1; exact hD6 rfl rfl
        | 7, _, h0, h1 => cases h0; cases h1; exact hD7 rfl rfl
      match r, hr with
      | 0, _ => exact Nat.le_trans hleTau hOrdS
      | 1, _ => exact hleTau,
    weightsU16 := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption,
    weightsSorted := fun r1 r2 h12 hr2 => by
      match r1, r2, h12, hr2 with
      | 0, 0, _, _ => exact Nat.le_refl _
      | 0, 1, _, _ => exact hOrdW
      | 1, 1, _, _ => exact Nat.le_refl _
      | 1, 0, h12, _ => omega
      | _, _ + 2, _, hr2 => omega
      | _ + 2, _, h12, hr2 => omega,
    weightsNormalized := by simp [natSum, weightScaleNat, hWSumN]
  }

/-! ## Section 5: General Top-`k` (`8/128` Streaming) Soundness Theorem (`moe_router_topk_sound`) -/

/-- Exact single-step predicate extracted from one verified `scan_step` for general `(E, k)`. -/
structure ScanStepCert (k : Nat) (j : Nat) (scoreN : Nat) (slotJ : F)
    (ids : List F) (actScoresN : List Nat) (actSlots : List F)
    (bits : List Nat) : Prop where
  scoreU16 : isU16 scoreN
  bitsLen : bits.length = k
  allBits : ∀ b ∈ bits, b = 0 ∨ b = 1
  atMostOne : natSum bits ≤ 1
  bindAt : ∀ r (hr : r < k), bits[r]'(bitsLen ▸ hr) = 1 →
    (j : F) = ids[r]?.getD 0 ∧
    scoreN = actScoresN[r]?.getD 0 ∧
    slotJ = actSlots[r]?.getD 0
  domUnselected : natSum bits = 0 → 0 < k →
    scoreN ≤ actScoresN[k - 1]?.getD 0

/-- **Headline General Sparse MoE Top-`k` Soundness Theorem (`moe_router_topk_sound`)**:
For ANY number of experts `E < modulus` and active count `0 < k ≤ E` (instantiated directly for
`2/8` Mixtral AND `8/128` Qwen3-30B-A3B / DeepSeek!), given:
- Per-expert streaming scan certificates `ScanStepCert` across `j = 0, ..., E - 1`,
- Exact final match count `∑_{j=0}^{E-1} bits_j[r] = 1` for every active rank `r ∈ {0, ..., k - 1}`,
- Verified descending active scores `actScores[0] ≥ ... ≥ actScores[k - 1]`,
- Verified descending `u16` active weights summing to `W_SCALE = 16384`,
proves full cryptographic `IsValidMoeTopK E k` (valid in-bounds IDs, strict pairwise distinctness
`Nodup`, exact score & commitment-slot binding, top-`k` dominance over ALL non-selected experts,
and normalized active-only weights)! -/
theorem moe_router_topk_sound {E k : Nat} (_hEMod : E < modulus) (hkPos : 0 < k)
    {scoresN : List Nat} {slots : List F}
    {idsF : List F} {actScoresN : List Nat} {actSlots : List F} {weightsN : List Nat}
    {bitMatrix : List (List Nat)}
    (hScLen : scoresN.length = E) (hSlLen : slots.length = E)
    (hIdsLen : idsF.length = k) (hActScLen : actScoresN.length = k)
    (hActSlLen : actSlots.length = k) (hWLen : weightsN.length = k)
    (hMatLen : bitMatrix.length = E)
    (hSteps : ∀ j (hj : j < E),
      ScanStepCert k j (scoresN[j]'(hScLen ▸ hj)) (slots[j]'(hSlLen ▸ hj))
        idsF actScoresN actSlots (bitMatrix[j]'(hMatLen ▸ hj)))
    (hCountOne : ∀ r, r < k →
      natSum ((List.range E).map fun j =>
        if hj : j < E then (bitMatrix[j]'(hMatLen ▸ hj))[r]?.getD 0 else 0) = 1)
    (hActSorted : ∀ r (hr : r + 1 < k),
      actScoresN[r + 1]'(hActScLen ▸ hr) ≤ actScoresN[r]'(hActScLen ▸ Nat.lt_of_succ_lt hr))
    (hWU16 : ∀ w ∈ weightsN, isU16 w)
    (hWSorted : ∀ r (hr : r + 1 < k),
      weightsN[r + 1]'(hWLen ▸ hr) ≤ weightsN[r]'(hWLen ▸ Nat.lt_of_succ_lt hr))
    (hWSum : natSum weightsN = weightScaleNat) :
    ∃ activeIds : List Nat,
      idsF = activeIds.map (fun (n : Nat) => (n : F)) ∧
      IsValidMoeTopK E k scoresN slots activeIds actScoresN actSlots weightsN := by
  -- Helper: adjacent descending inequality implies transitive descending inequality.
  have descTrans : ∀ (xs : List Nat),
      (∀ r (hr : r + 1 < xs.length), xs[r + 1]'hr ≤ xs[r]'(Nat.lt_of_succ_lt hr)) →
      ∀ r1 r2 (h12 : r1 ≤ r2) (hr2 : r2 < xs.length),
        xs[r2]'hr2 ≤ xs[r1]'(Nat.lt_of_le_of_lt h12 hr2) := by
    intro xs hadj r1 r2 h12 hr2
    induction r2 with
    | zero =>
      have : r1 = 0 := by omega
      subst this; exact Nat.le_refl _
    | succ m ih =>
      by_cases hEq : r1 = m + 1
      · subst hEq; exact Nat.le_refl _
      · have hle : r1 ≤ m := by omega
        exact Nat.le_trans (hadj m hr2) (ih hle (Nat.lt_of_succ_lt hr2))
  -- Helper: if a list of 0/1 values sums to 1, there is a unique index with value 1.
  have sumOneUnique : ∀ (n : Nat) (f : Nat → Nat),
      (∀ j < n, f j = 0 ∨ f j = 1) →
      natSum ((List.range n).map f) = 1 →
      ∃ j < n, f j = 1 ∧ ∀ j' < n, j' ≠ j → f j' = 0 := by
    intro n
    induction n with
    | zero => intro f _ h; simp [natSum] at h
    | succ m ih =>
      intro f hbits hsum
      have hsplit : natSum ((List.range (m + 1)).map f) =
          natSum ((List.range m).map f) + f m := by
        rw [List.range_succ, List.map_append, List.map_singleton]
        have hApp : ∀ l1 l2, natSum (l1 ++ l2) = natSum l1 + natSum l2 := by
          intro l1 l2; induction l1 with
          | nil => simp [natSum]
          | cons x xs ihA => simp only [List.cons_append, natSum, ihA]; omega
        rw [hApp]; simp [natSum]
      rw [hsplit] at hsum
      rcases hbits m (by omega) with hm0 | hm1
      · rw [hm0, Nat.add_zero] at hsum
        obtain ⟨j, hj, hfj, huniq⟩ := ih f (fun j hj => hbits j (by omega)) hsum
        refine ⟨j, by omega, hfj, fun j' hj' hne => ?_⟩
        by_cases hjm : j' = m
        · subst hjm; exact hm0
        · exact huniq j' (by omega) hne
      · have hZeroPrev : natSum ((List.range m).map f) = 0 := by omega
        have hAllZero : ∀ j < m, f j = 0 := by
          have hAux : ∀ (k : Nat), natSum ((List.range k).map f) = 0 → ∀ j < k, f j = 0 := by
            intro kk; induction kk with
            | zero => intro _ j hj; omega
            | succ p ihp =>
              intro hs j hj
              rw [List.range_succ, List.map_append, List.map_singleton] at hs
              have hApp : ∀ l1 l2, natSum (l1 ++ l2) = natSum l1 + natSum l2 := by
                intro l1 l2; induction l1 with
                | nil => simp [natSum]
                | cons x xs ihA => simp only [List.cons_append, natSum, ihA]; omega
              rw [hApp] at hs; simp only [natSum, Nat.add_zero] at hs
              by_cases hjp : j = p
              · subst hjp; omega
              · exact ihp (by omega) j (by omega)
          exact hAux m hZeroPrev
        refine ⟨m, by omega, hm1, fun j' hj' hne => hAllZero j' (by omega)⟩
  -- For each rank `r < k`, extract its unique matched expert index `pick r < E`.
  have hExRank : ∀ r (hr : r < k),
      ∃ j, ∃ hj : j < E,
        (bitMatrix[j]'(hMatLen ▸ hj))[r]?.getD 0 = 1 ∧
        ∀ j' (hj' : j' < E), j' ≠ j →
          (bitMatrix[j']'(hMatLen ▸ hj'))[r]?.getD 0 = 0 := by
    intro r hr
    let f : Nat → Nat := fun j =>
      if hj : j < E then (bitMatrix[j]'(hMatLen ▸ hj))[r]?.getD 0 else 0
    have hfBits : ∀ j < E, f j = 0 ∨ f j = 1 := by
      intro j hj
      simp only [f, hj, ↓reduceDIte]
      have hst := hSteps j hj
      have hrLen : r < (bitMatrix[j]'(hMatLen ▸ hj)).length := hst.bitsLen ▸ hr
      rw [List.getElem?_eq_getElem hrLen]; simp only [Option.getD_some]
      exact hst.allBits _ (List.getElem_mem hrLen)
    obtain ⟨j, hj, hfj1, huniq⟩ := sumOneUnique E f hfBits (hCountOne r hr)
    refine ⟨j, hj, ?_, fun j' hj' hne => ?_⟩
    · simpa only [f, hj, ↓reduceDIte] using hfj1
    · simpa only [f, hj', ↓reduceDIte] using huniq j' hj' hne
  -- Choose `pick : Fin k → Nat` via Classical.choose (standard axiom).
  let pick : Fin k → Nat := fun r => Classical.choose (hExRank r.val r.isLt)
  have hPickSpec : ∀ r : Fin k,
      ∃ hj : pick r < E,
        (bitMatrix[pick r]'(hMatLen ▸ hj))[r.val]?.getD 0 = 1 ∧
        ∀ j' (hj' : j' < E), j' ≠ pick r →
          (bitMatrix[j']'(hMatLen ▸ hj'))[r.val]?.getD 0 = 0 :=
    fun r => Classical.choose_spec (hExRank r.val r.isLt)
  have hPickLt : ∀ r : Fin k, pick r < E := fun r => (hPickSpec r).1
  have hPickOne : ∀ r : Fin k, (bitMatrix[pick r]'(hMatLen ▸ hPickLt r))[r.val]?.getD 0 = 1 :=
    fun r => (hPickSpec r).2.1
  have hPickZero : ∀ (r : Fin k) (j' : Nat) (hj' : j' < E), j' ≠ pick r →
      (bitMatrix[j']'(hMatLen ▸ hj'))[r.val]?.getD 0 = 0 :=
    fun r => (hPickSpec r).2.2
  -- Helper: sum of a list is ≥ any element; if two distinct positions are 1, sum ≥ 2.
  have natSum_ge_pair : ∀ (xs : List Nat) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
      a ≠ b → xs[a]'ha + xs[b]'hb ≤ natSum xs := by
    intro xs
    induction xs with
    | nil => intro a _ ha; simp at ha
    | cons x rest ih =>
      intro a b ha hb hne
      have hGeOne : ∀ (ys : List Nat) (idx : Nat) (hidx : idx < ys.length), ys[idx]'hidx ≤ natSum ys := by
        intro ys; induction ys with
        | nil => intro _ hi; simp at hi
        | cons y ys' ihy =>
          intro idx hidx
          cases idx with
          | zero => simp [natSum]
          | succ m =>
            have := ihy m (by simp at hidx; omega)
            simp only [List.getElem_cons_succ, natSum]; omega
      cases a with
      | zero =>
        cases b with
        | zero => exact absurd rfl hne
        | succ b' =>
          have := hGeOne rest b' (by simp at hb; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, natSum]; omega
      | succ a' =>
        cases b with
        | zero =>
          have := hGeOne rest a' (by simp at ha; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, natSum]; omega
        | succ b' =>
          have := ih a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
          simp only [List.getElem_cons_succ, natSum]; omega
  -- Prove `pick` is injective!
  have hPickInj : ∀ r1 r2 : Fin k, pick r1 = pick r2 → r1 = r2 := by
    intro r1 r2 hEq
    by_contra hNe
    have hNeVal : r1.val ≠ r2.val := fun h => hNe (Fin.ext h)
    have hj : pick r1 < E := hPickLt r1
    have hst := hSteps (pick r1) hj
    have hr1Len : r1.val < (bitMatrix[pick r1]'(hMatLen ▸ hj)).length := by
      rw [hst.bitsLen]; exact r1.isLt
    have hr2Len : r2.val < (bitMatrix[pick r1]'(hMatLen ▸ hj)).length := by
      rw [hst.bitsLen]; exact r2.isLt
    have hb1 : (bitMatrix[pick r1]'(hMatLen ▸ hj))[r1.val]'hr1Len = 1 := by
      have h := hPickOne r1
      rw [List.getElem?_eq_getElem hr1Len] at h; simpa using h
    have hb2 : (bitMatrix[pick r1]'(hMatLen ▸ hj))[r2.val]'hr2Len = 1 := by
      have h := hPickOne r2
      have hRowEq : bitMatrix[pick r2]'(hMatLen ▸ hPickLt r2) = bitMatrix[pick r1]'(hMatLen ▸ hj) := by
        congr 1; exact hEq.symm
      rw [hRowEq, List.getElem?_eq_getElem hr2Len] at h; simpa using h
    have hPair := natSum_ge_pair (bitMatrix[pick r1]'(hMatLen ▸ hj)) r1.val r2.val hr1Len hr2Len hNeVal
    have hAtMost := hst.atMostOne
    omega
  set activeIds : List Nat := (List.finRange k).map pick
  have hActIdsLen : activeIds.length = k := by simp [activeIds]
  have hActIdsGet : ∀ r (hr : r < k), activeIds[r]'(hActIdsLen ▸ hr) = pick ⟨r, hr⟩ := by
    intro r hr; simp [activeIds]
  -- Check binding at each rank `r`
  have hBindRank : ∀ r (hr : r < k),
      idsF[r]'(hIdsLen ▸ hr) = ((pick ⟨r, hr⟩ : Nat) : F) ∧
      actScoresN[r]'(hActScLen ▸ hr) = scoresN[pick ⟨r, hr⟩]'(hScLen ▸ hPickLt ⟨r, hr⟩) ∧
      actSlots[r]'(hActSlLen ▸ hr) = slots[pick ⟨r, hr⟩]'(hSlLen ▸ hPickLt ⟨r, hr⟩) := by
    intro r hr
    have hj : pick ⟨r, hr⟩ < E := hPickLt ⟨r, hr⟩
    have hst := hSteps (pick ⟨r, hr⟩) hj
    have hrLen : r < (bitMatrix[pick ⟨r, hr⟩]'(hMatLen ▸ hj)).length := by
      rw [hst.bitsLen]; exact hr
    have hb1 : (bitMatrix[pick ⟨r, hr⟩]'(hMatLen ▸ hj))[r]'hrLen = 1 := by
      have h := hPickOne ⟨r, hr⟩
      rw [List.getElem?_eq_getElem hrLen] at h; simpa using h
    obtain ⟨hId, hSc, hSl⟩ := hst.bindAt r hr hb1
    rw [List.getElem?_eq_getElem (hIdsLen ▸ hr)] at hId
    rw [List.getElem?_eq_getElem (hActScLen ▸ hr)] at hSc
    rw [List.getElem?_eq_getElem (hActSlLen ▸ hr)] at hSl
    simp only [Option.getD_some] at hId hSc hSl
    exact ⟨hId.symm, hSc.symm, hSl.symm⟩
  -- Prove `idsF = activeIds.map (fun (n : Nat) => (n : F))`
  have hIdsEq : idsF = activeIds.map (fun (n : Nat) => (n : F)) := by
    apply List.ext_getElem
    · simp [hIdsLen, hActIdsLen]
    · intro r h1 h2
      have hr : r < k := hIdsLen ▸ h1
      rw [List.getElem_map, hActIdsGet r hr]
      exact (hBindRank r hr).1
  -- Prove `activeIds.Nodup`
  have hNodup : activeIds.Nodup := by
    unfold activeIds
    exact List.Nodup.map (fun a b h => hPickInj a b h) (List.nodup_finRange k)
  -- Helper: if all elements of a list are 0, `natSum = 0`.
  have natSum_eq_zero : ∀ (xs : List Nat), (∀ i (hi : i < xs.length), xs[i]'hi = 0) → natSum xs = 0 := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hall
      have hx0 : x = 0 := hall 0 (by simp)
      have hr0 : natSum rest = 0 := ih (fun i hi => hall (i + 1) (by simp; omega))
      simp [natSum, hx0, hr0]
  refine ⟨activeIds, hIdsEq, {
    scoresLen := hScLen, slotsLen := hSlLen, idsLen := hActIdsLen,
    actScoresLen := hActScLen, actSlotsLen := hActSlLen, weightsLen := hWLen,
    allScoresU16 := fun s hs => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      exact (hSteps j (hScLen ▸ hj)).scoreU16,
    idsInBounds := fun r hr => by rw [hActIdsGet r hr]; exact hPickLt ⟨r, hr⟩,
    idsDistinct := hNodup,
    scoresBound := fun r hr => by simp only [hActIdsGet r hr]; exact (hBindRank r hr).2.1,
    slotsBound := fun r hr => by simp only [hActIdsGet r hr]; exact (hBindRank r hr).2.2,
    activeSorted := fun r1 r2 h12 hr2 =>
      descTrans actScoresN (fun r hr => hActSorted r (hActScLen ▸ hr)) r1 r2 h12 (hActScLen ▸ hr2),
    dominatesUnselected := fun j hj hnot r hr => by
      have hst := hSteps j hj
      have hAllZ : ∀ idx (hidx : idx < (bitMatrix[j]'(hMatLen ▸ hj)).length),
          (bitMatrix[j]'(hMatLen ▸ hj))[idx]'hidx = 0 := by
        intro idx hidx
        have hidxK : idx < k := hst.bitsLen ▸ hidx
        have hne : j ≠ pick ⟨idx, hidxK⟩ := by
          intro hEq
          apply hnot
          have hmem : pick ⟨idx, hidxK⟩ ∈ activeIds :=
            List.mem_map.mpr ⟨⟨idx, hidxK⟩, List.mem_finRange _, rfl⟩
          rwa [hEq]
        have h0 := hPickZero ⟨idx, hidxK⟩ j hj hne
        rw [List.getElem?_eq_getElem hidx] at h0; simpa using h0
      have hSum0 : natSum (bitMatrix[j]'(hMatLen ▸ hj)) = 0 := natSum_eq_zero _ hAllZ
      have hDomLast := hst.domUnselected hSum0 hkPos
      have hLastLt : k - 1 < actScoresN.length := by omega
      rw [List.getElem?_eq_getElem hLastLt] at hDomLast; simp only [Option.getD_some] at hDomLast
      have hGeLast := descTrans actScoresN (fun r' hr' => hActSorted r' (hActScLen ▸ hr'))
        r (k - 1) (by omega) hLastLt
      exact Nat.le_trans hDomLast hGeLast,
    weightsU16 := hWU16,
    weightsSorted := fun r1 r2 h12 hr2 =>
      descTrans weightsN (fun r hr => hWSorted r (hWLen ▸ hr)) r1 r2 h12 (hWLen ▸ hr2),
    weightsNormalized := hWSum
  }⟩

/-! ## Section 6: Headline AIR Soundness & Adversarial Negative-Control Theorems -/

/-- **Headline `2/8` AIR Soundness Theorem (`moe_router_top2_of_8_air_sound`)**:
Any accepting Formal Aiur `MoeRouter::verify_moe_top2_of_8` AIR trace proves ALL 6 cryptographic
MoE routing invariants (`IsValidMoeTopK 8 2`) over `Optimized.GenericArtifact`! -/
theorem moe_router_top2_of_8_air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {scoresF slotsF : List F}
    {id0 id1 as0F as1F sl0 sl1 w0F w1F outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (hScLen : scoresF.length = 8) (hSlLen : slotsF.length = 8)
    (checked : compiled.artifact.check rom ⟨"MoeRouter::verify_moe_top2_of_8", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [.tuple (scoresF.map Value.field), .tuple (slotsF.map Value.field),
        .tuple [.field id0, .field id1], .tuple [.field as0F, .field as1F],
        .tuple [.field sl0, .field sl1], .tuple [.field w0F, .field w1F]]))
    (decoded : output.decode specialized.program.enums = some (.field outF)) :
    ∃ (scoresN : List Nat) (i0 i1 as0N as1N w0N w1N : Nat),
      scoresF = scoresN.map (fun (n : Nat) => (n : F)) ∧
      id0 = (i0 : F) ∧ id1 = (i1 : F) ∧
      IsValidMoeTopK 8 2 scoresN slotsF [i0, i1] [as0N, as1N] [sl0, sl1] [w0N, w1N] ∧
      outF = 1 := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨scoresN, i0, i1, as0N, as1N, w0N, w1N, hSc, hi0, hi1, _, _, _, _, hValid, hout, _⟩ :=
    verify_moe_top2_of_8_eval_sound hScLen hSlLen hev
  cases hout
  exact ⟨scoresN, i0, i1, as0N, as1N, w0N, w1N, hSc, hi0, hi1, hValid, rfl⟩

/-- **Adversarial Negative Control #1**: Duplicate expert ID (`id0 = id1`) is rejected fail-closed! -/
theorem moe_router_rejects_duplicate_expert
    {scoresF slotsF : List F} {idDup as0F as1F sl0 sl1 w0F w1F : F}
    (hScLen : scoresF.length = 8) (hSlLen : slotsF.length = 8)
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "MoeRouter::verify_moe_top2_of_8"
      [.tuple (scoresF.map Value.field), .tuple (slotsF.map Value.field),
       .tuple [.field idDup, .field idDup], .tuple [.field as0F, .field as1F],
       .tuple [.field sl0, .field sl1], .tuple [.field w0F, .field w1F]] h r h' := by
  intro ev
  obtain ⟨_, i0, i1, _, _, _, _, _, hi0, hi1, _, _, _, _, hValid, _, _⟩ :=
    verify_moe_top2_of_8_eval_sound hScLen hSlLen ev
  have hm : modulus = 18446744069414584321 := rfl
  have hEqF : (i0 : F) = (i1 : F) := hi0.symm.trans hi1
  have hlt0 : i0 < 8 := hValid.idsInBounds 0 (by decide)
  have hlt1 : i1 < 8 := hValid.idsInBounds 1 (by decide)
  have hEqN := IxCCAiurZkml.natCast_inj (by omega) (by omega) hEqF
  have hnd := hValid.idsDistinct
  simp [hEqN] at hnd

/-- **Adversarial Negative Control #2**: Dishonest non-top-`k` selection (some unselected expert `j`
has strictly higher score than `as1N`) is rejected fail-closed! -/
theorem moe_router_rejects_non_topk
    {scoresN : List Nat} {slotsF : List F} {i0 i1 as0N as1N w0N w1N : Nat} {sl0 sl1 : F}
    (hScLen : scoresN.length = 8) (hSlLen : slotsF.length = 8)
    (hAllU16 : ∀ s ∈ scoresN, isU16 s) (hi0Lt : i0 < 8) (hi1Lt : i1 < 8)
    (has1U16 : isU16 as1N)
    {j : Nat} (hj : j < 8) (hjNe0 : j ≠ i0) (hjNe1 : j ≠ i1)
    (hHigher : as1N < scoresN[j]'(hScLen ▸ hj))
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "MoeRouter::verify_moe_top2_of_8"
      [.tuple ((scoresN.map fun (n : Nat) => (n : F)).map Value.field), .tuple (slotsF.map Value.field),
       .tuple [.field (i0 : F), .field (i1 : F)], .tuple [.field (as0N : F), .field (as1N : F)],
       .tuple [.field sl0, .field sl1], .tuple [.field (w0N : F), .field (w1N : F)]] h r h' := by
  intro ev
  obtain ⟨scoresN', i0', i1', as0N', as1N', _, _, hScEq, hi0Eq, hi1Eq, _, has1Eq, _, _, hValid, _, _⟩ :=
    verify_moe_top2_of_8_eval_sound (by simp [hScLen]) hSlLen ev
  have hm : modulus = 18446744069414584321 := rfl
  have hlt0' : i0' < 8 := hValid.idsInBounds 0 (by decide)
  have hlt1' : i1' < 8 := hValid.idsInBounds 1 (by decide)
  have hi0' : i0' = i0 := (IxCCAiurZkml.natCast_inj (by omega) (by omega) hi0Eq).symm
  have hi1' : i1' = i1 := (IxCCAiurZkml.natCast_inj (by omega) (by omega) hi1Eq).symm
  have hScSame : scoresN'[j]'(hValid.scoresLen ▸ hj) = scoresN[j]'(hScLen ▸ hj) := by
    have hGet := congrArg (fun l : List F => l[j]?) hScEq
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (hScLen ▸ hj),
        List.getElem?_eq_getElem (hValid.scoresLen ▸ hj)] at hGet
    simp only [Option.map_some, Option.some.injEq] at hGet
    have h1 := hAllU16 _ (List.getElem_mem (hScLen ▸ hj))
    have h2 := hValid.allScoresU16 _ (List.getElem_mem (hValid.scoresLen ▸ hj))
    exact (IxCCAiurZkml.natCast_inj (by unfold isU16 at h1; omega)
      (by unfold isU16 at h2; omega) hGet).symm
  have has1' : as1N' = as1N := by
    have hSc1 : as1N' = scoresN'[i1']'(hValid.scoresLen ▸ hlt1') := hValid.scoresBound 1 (by decide)
    have hU : isU16 as1N' := by
      rw [hSc1]; exact hValid.allScoresU16 _ (List.getElem_mem _)
    exact (IxCCAiurZkml.natCast_inj (by unfold isU16 at has1U16; omega)
      (by unfold isU16 at hU; omega) has1Eq).symm
  have hDom : scoresN'[j]'(hValid.scoresLen ▸ hj) ≤ as1N' :=
    hValid.dominatesUnselected j hj (by simp [hi0', hi1', hjNe0, hjNe1]) 1 (by decide)
  rw [hScSame, has1'] at hDom
  omega

/-- **Adversarial Negative Control #3**: Unnormalized routing weights (`w0 + w1 ≠ 16384`) are rejected! -/
theorem moe_router_rejects_unnormalized_weights
    {scoresF slotsF : List F} {id0 id1 as0F as1F sl0 sl1 : F} {w0N w1N : Nat}
    (hScLen : scoresF.length = 8) (hSlLen : slotsF.length = 8)
    (hw0 : isU16 w0N) (hw1 : isU16 w1N) (hBadSum : w0N + w1N ≠ weightScaleNat)
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "MoeRouter::verify_moe_top2_of_8"
      [.tuple (scoresF.map Value.field), .tuple (slotsF.map Value.field),
       .tuple [.field id0, .field id1], .tuple [.field as0F, .field as1F],
       .tuple [.field sl0, .field sl1], .tuple [.field (w0N : F), .field (w1N : F)]] h r h' := by
  intro ev
  obtain ⟨_, _, _, _, _, w0N', w1N', _, _, _, _, _, hw0Eq, hw1Eq, hValid, _, _⟩ :=
    verify_moe_top2_of_8_eval_sound hScLen hSlLen ev
  have hm : modulus = 18446744069414584321 := rfl
  have hU0 : isU16 w0N' := hValid.weightsU16 w0N' (by simp)
  have hU1 : isU16 w1N' := hValid.weightsU16 w1N' (by simp)
  have h0 : w0N = w0N' := IxCCAiurZkml.natCast_inj (by unfold isU16 at hw0; omega) (by unfold isU16 at hU0; omega) hw0Eq
  have h1 : w1N = w1N' := IxCCAiurZkml.natCast_inj (by unfold isU16 at hw1; omega) (by unfold isU16 at hU1; omega) hw1Eq
  have hNorm := hValid.weightsNormalized
  simp only [natSum, Nat.add_zero] at hNorm
  omega

/-! ## Section 7: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Quant.MoeRouter.moe_router_topk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moe_router_topk_sound

/-- info: 'IxCCAiurZkml.Quant.MoeRouter.moe_router_top2_of_8_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moe_router_top2_of_8_air_sound

/-- info: 'IxCCAiurZkml.Quant.MoeRouter.moe_router_rejects_duplicate_expert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moe_router_rejects_duplicate_expert

/-- info: 'IxCCAiurZkml.Quant.MoeRouter.moe_router_rejects_non_topk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moe_router_rejects_non_topk

/-- info: 'IxCCAiurZkml.Quant.MoeRouter.moe_router_rejects_unnormalized_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moe_router_rejects_unnormalized_weights

end IxCCAiurZkml.Quant.MoeRouter
