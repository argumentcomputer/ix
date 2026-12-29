import IxCCAiurZkml.Common
import IxCCAiurZkml.KvCache.KvCacheSpec

/-! # Formal Aiur `KV_BLOCK = 64` Online-Softmax & Polynomial KV-Cache Circuit (`IxCCAiurZkml.KvCache.KvBlock64Air`)

Ultra-compact Formal Aiur circuit (`module KvBlock64`, **`<= 512` `exp` table rows**, ZERO
`UInt8` `526k`-row table dependency!) implementing:
1. **`exp_neg_q4_12`:** 2-byte homomorphic `zkAttn` shift-invariant `exp(-Δ/4096)` over
   `Δ ∈ [0, 65535]` using two `256`-row static LUTs (`exp_lo`, `exp_hi`).
2. **`combine_softmax_pair`:** Deferred-division online-softmax merge operator mirroring
   `IxNN.Attention.combineSoftmaxPair` with **1 `exp` lookup per merge node**, enforcing
   exact `m_new = max(m_l, m_r)` and exact denominator lower bound `l ≥ EXP_SCALE` (`1.0`).
3. **`finalize_deferred_div`:** Performs `out[d] = floor(acc[d] * EXP_SCALE / l)` ONCE at
   the root of the `leftSplit` merge tree (`out * l ≤ acc * EXP_SCALE < (out + 1) * l`).
4. **`poly_block64_push`:** $O(1)$ immutable `KV_BLOCK = 64` polynomial KV-cache accumulator
   step (`1` mul + `1` add, zero $O(T^2)$ `B2M16` KV re-hashing of frozen 64-token blocks).
5. **`verify_block64_decode_merge`:** End-to-end streaming decode-step verifier merging
   frozen 64-token KV blocks + active tail + newly appended decode token in canonical
   `leftSplit` order (`leftSplitMid 3 = 2`), updating the polynomial KV commitment, and
   checking the deferred-division attention output.

All hints use fixed-arity typed sub-channels (`"kv.u16"`, `"kv.u32"`, `"kv.div65536"`,
`"kv.div65536_signed"`, `"kv.max_sel"`, `"kv.final_div"`) for direct Rust `HintChannels`
execution with zero `HintEntry` overhead!

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or direct Mathlib imports;
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.KvCache.KvBlock64Air

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml
open IxCCAiurZkml.KvCache

/-! ## Section 1: Pure Fixed-Point `KvBlock64` Specification -/

/-- Exact signed Euclidean floor division by `65536` (`EXP_SCALE`) for `z ∈ [-2^46, 2^46]`. -/
def floorDiv65536 (z : Int) : Int :=
  z.ediv 65536

/-- Exact signed Euclidean floor division by positive denominator `l > 0`. -/
def floorDivPos (num : Int) (l : Nat) : Int :=
  num.ediv (l : Int)

/-- Pure fixed-point `combineSoftmaxPair` specification mirroring `KvBlock64::combine_softmax_pair`. -/
def fixedCombinePair (mL : Int) (lL : Nat) (accL : List Int)
    (mR : Int) (lR : Nat) (accR : List Int) : Int × Nat × List Int :=
  let mNew := max mL mR
  let (alphaL, alphaR) :=
    if mR ≤ mL then (EXP_SCALE, zkAttnExpNeg (mL - mR).toNat)
    else (zkAttnExpNeg (mR - mL).toNat, EXP_SCALE)
  let lNew := (alphaL * lL + alphaR * lR) / EXP_SCALE
  let accNew := List.zipWith
    (fun a b => floorDiv65536 ((alphaL : Int) * a + (alphaR : Int) * b)) accL accR
  (mNew, lNew, accNew)

/-- Pure deferred-division finalizer mirroring `KvBlock64::finalize_deferred_div`. -/
def fixedFinalizeDiv (l : Nat) (acc : List Int) : List Int :=
  acc.map fun a => floorDivPos (a * (EXP_SCALE : Int)) l

/-! ## Section 2: Formal Aiur Circuit (`module KvBlock64`, 512 `exp` Table Rows) -/

def declarations : Modules.Program Nat := aiur_library% ⟦
module KvBlock64 {
  table byte_inputs: (Field,) {}
  table exp_lo_vals: Field {}
  table exp_hi_vals: Field {}
  map exp_lo(b: Field) -> Field = byte_inputs => exp_lo_vals;
  map exp_hi(b: Field) -> Field = byte_inputs => exp_hi_vals;

  -- Range-check `0 <= x < 65536` using 2 `exp_lo` lookups (0 extra tables!) and return `[lo, hi]`.
  fn check_u16(x: Field) -> [Field; 2] {
    let [lo, hi] = hint::<[Field; 2]>("kv.u16", x);
    let _ = exp_lo(lo);
    let _ = exp_lo(hi);
    constrain_eq!(x, lo + 256 * hi, "kv check_u16 recomposition");
    [lo, hi]
  }

  -- Range-check `0 <= x < 2^32` using 4 `exp_lo` lookups.
  fn check_u32(x: Field) -> () {
    let [b0, b1, b2, b3] = hint::<[Field; 4]>("kv.u32", x);
    let _ = exp_lo(b0);
    let _ = exp_lo(b1);
    let _ = exp_lo(b2);
    let _ = exp_lo(b3);
    constrain_eq!(x, b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, "kv check_u32 recomposition");
  }

  -- Unsigned floor division by `65536`: enforces `q ∈ [0, 2^32)`, `rem ∈ [0, 65536)`, `q*65536 + rem == x`.
  fn div65536_u(x: Field) -> Field {
    let [q, rem] = hint::<[Field; 2]>("kv.div65536", x);
    check_u32(q);
    let _ = check_u16(rem);
    constrain_eq!(q * 65536 + rem, x, "kv div65536_u exact");
    q
  }

  -- Signed Euclidean floor division by `65536`: enforces `q ∈ [-2^31, 2^31)`, `rem ∈ [0, 65536)`,
  -- and `q * 65536 + rem == x`.
  fn div65536_s(x: Field) -> Field {
    let [q, rem] = hint::<[Field; 2]>("kv.div65536_signed", x);
    check_u32(q + 2147483648);
    let _ = check_u16(rem);
    constrain_eq!(q * 65536 + rem, x, "kv div65536_s exact");
    q
  }

  -- 2-byte homomorphic `zkAttn` Q4.12 `exp(-delta / 4096)` scaled by `65536` (`0 <= delta < 65536`).
  fn exp_neg_q4_12(delta: Field) -> Field {
    let [lo, hi] = check_u16(delta);
    let t_lo = exp_lo(lo);
    let t_hi = exp_hi(hi);
    div65536_u(t_lo * t_hi)
  }

  -- Canonical deferred-division online-softmax merge operator (`combineSoftmaxPair`, 4-lane head slice).
  -- Uses ONLY ONE `exp_neg_q4_12` call per merge node (since `exp(0) == 65536` exact!) and
  -- enforces `l_l >= 65536`, `l_r >= 65536`, `|m_l - m_r| < 65536`.
  fn combine_softmax_pair(
    m_l: Field, l_l: Field, acc_l: [Field; 4],
    m_r: Field, l_r: Field, acc_r: [Field; 4]
  ) -> [Field; 6] {
    check_u32(l_l - 65536);
    check_u32(l_r - 65536);
    let is_right_gt = hint::<Field>("kv.max_sel", (m_l, m_r));
    constrain_eq!(is_right_gt * (is_right_gt - 1), 0, "kv max_sel boolean");
    let [m_new, diff] = match is_right_gt {
      0 => { [m_l, m_l - m_r] },
      _ => { [m_r, m_r - m_l] },
    };
    let alpha_minor = exp_neg_q4_12(diff);
    let [alpha_l, alpha_r] = match is_right_gt {
      0 => { [65536, alpha_minor] },
      _ => { [alpha_minor, 65536] },
    };
    let l_new = div65536_u(alpha_l * l_l + alpha_r * l_r);
    let a0 = div65536_s(alpha_l * acc_l[0] + alpha_r * acc_r[0]);
    let a1 = div65536_s(alpha_l * acc_l[1] + alpha_r * acc_r[1]);
    let a2 = div65536_s(alpha_l * acc_l[2] + alpha_r * acc_r[2]);
    let a3 = div65536_s(alpha_l * acc_l[3] + alpha_r * acc_r[3]);
    [m_new, l_new, a0, a1, a2, a3]
  }

  -- Exact single-lane deferred division: `out * l + rem == acc * 65536`, `0 <= rem < l`.
  fn final_div_lane(acc_val: Field, l: Field) -> Field {
    let [q, rem] = hint::<[Field; 2]>("kv.final_div", (acc_val, l));
    check_u32(q + 2147483648);
    check_u32(rem);
    check_u32(l - 1 - rem);
    constrain_eq!(q * l + rem, acc_val * 65536, "kv final_div exact");
    q
  }

  -- Deferred division ONCE at the root of the `leftSplit` online-softmax merge tree.
  fn finalize_deferred_div(l: Field, acc: [Field; 4]) -> [Field; 4] {
    check_u32(l - 65536);
    [final_div_lane(acc[0], l), final_div_lane(acc[1], l),
     final_div_lane(acc[2], l), final_div_lane(acc[3], l)]
  }

  -- $O(1)$ immutable `KV_BLOCK = 64` polynomial KV-cache accumulator update (`1` mul + `1` add):
  -- returns `[frozen_out, active_commit_out, active_pow_out]`.
  fn poly_block64_push(
    active_commit: Field, active_pow: Field, alpha: Field, tok_val: Field, is_block_end: Field
  ) -> [Field; 3] {
    constrain_eq!(is_block_end * (is_block_end - 1), 0, "kv is_block_end boolean");
    let next_commit = active_commit + tok_val * active_pow;
    match is_block_end {
      0 => { [0, next_commit, active_pow * alpha] },
      _ => { [next_commit, 0, 1] },
    }
  }

  -- End-to-end streaming decode-step verifier for 2 frozen `KV_BLOCK = 64` blocks (`[0..64)`,
  -- `[64..128)`), active tail block (`[128..128+r)`), and newly decoded token `(s_new, v_new)`:
  -- 1. Updates active polynomial KV commitment in $O(1)$ (frozen blocks untouched!).
  -- 2. Merges `tail` with newly decoded token `(s_new, 65536, v_new)`.
  -- 3. Reduces `[block0, block1, tail']` in canonical `leftSplit` order (`leftSplitMid 3 = 2`).
  -- 4. Verifies root deferred division `out[0..3] == expected_out[0..3]`.
  fn verify_block64_decode_merge(
    b0: [Field; 6],
    b1: [Field; 6],
    b_tail: [Field; 6],
    s_new: Field,
    v_new: [Field; 4],
    tail_poly_in: Field,
    tail_pow_in: Field,
    alpha: Field,
    tok_kv_enc: Field,
    is_block_end: Field,
    expected_poly: [Field; 3],
    expected_out: [Field; 4]
  ) -> Field {
    let poly_out = poly_block64_push(tail_poly_in, tail_pow_in, alpha, tok_kv_enc, is_block_end);
    constrain_eq!(poly_out[0], expected_poly[0], "kv frozen poly commit mismatch");
    constrain_eq!(poly_out[1], expected_poly[1], "kv active poly commit mismatch");
    constrain_eq!(poly_out[2], expected_poly[2], "kv active poly pow mismatch");
    let tail_merged = combine_softmax_pair(
      b_tail[0], b_tail[1], [b_tail[2], b_tail[3], b_tail[4], b_tail[5]],
      s_new, 65536, v_new
    );
    let frozen_merged = combine_softmax_pair(
      b0[0], b0[1], [b0[2], b0[3], b0[4], b0[5]],
      b1[0], b1[1], [b1[2], b1[3], b1[4], b1[5]]
    );
    let total = combine_softmax_pair(
      frozen_merged[0], frozen_merged[1], [frozen_merged[2], frozen_merged[3], frozen_merged[4], frozen_merged[5]],
      tail_merged[0], tail_merged[1], [tail_merged[2], tail_merged[3], tail_merged[4], tail_merged[5]]
    );
    let out = finalize_deferred_div(total[1], [total[2], total[3], total[4], total[5]]);
    constrain_eq!(out[0], expected_out[0], "kv attention out[0] mismatch");
    constrain_eq!(out[1], expected_out[1], "kv attention out[1] mismatch");
    constrain_eq!(out[2], expected_out[2], "kv attention out[2] mismatch");
    constrain_eq!(out[3], expected_out[3], "kv attention out[3] mismatch");
    1
  }
}
⟧

def kvTables : List (Generic.Table Nat) := [
  ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"exp_lo_vals", .field, expLoTableVals.map fun v => .literal v⟩,
  ⟨"exp_hi_vals", .field, expHiTableVals.map fun v => .literal v⟩
]

/-- Full `Modules.Program F` for `KvBlock64` (compact 256-row input / 512-row `exp` tables, 0 `UInt8` dep!). -/
def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := kvTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "KvBlock64::exp_neg_q4_12",
  "KvBlock64::combine_softmax_pair",
  "KvBlock64::finalize_deferred_div",
  "KvBlock64::poly_block64_push",
  "KvBlock64::verify_block64_decode_merge"
]

/-! ## Section 3: Honest Typed-Channel Prover Hint Dispatcher (`"kv.*"`) -/

def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "kv.u16", .field x =>
      let n := x.val
      .ok (.tuple [.field ((n % 256 : Nat) : F), .field (((n / 256) % 256 : Nat) : F)])
    | "kv.u32", .field x =>
      let n := x.val
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F),
        .field (((n / 16777216) % 256 : Nat) : F)])
    | "kv.div65536", .field x =>
      let n := x.val
      .ok (.tuple [.field ((n / 65536 : Nat) : F), .field ((n % 65536 : Nat) : F)])
    | "kv.div65536_signed", .field x =>
      let z := decodeSigned x
      let q := z.ediv 65536
      let rem := z.emod 65536
      .ok (.tuple [.field (q : F), .field (rem : F)])
    | "kv.max_sel", .tuple [.field mL, .field mR] =>
      let zL := decodeSigned mL
      let zR := decodeSigned mR
      .ok (.field (if zL < zR then (1 : F) else 0))
    | "kv.final_div", .tuple [.field accVal, .field lF] =>
      let zAcc := decodeSigned accVal
      let lNat := lF.val
      if lNat = 0 then .error (.message "kv.final_div: zero denominator")
      else
        let num := zAcc * 65536
        let q := num.ediv (lNat : Int)
        let rem := num.emod (lNat : Int)
        .ok (.tuple [.field (q : F), .field (rem : F)])
    | _, _ => fallback channel key

/-! ## Section 4: Emitted Prepared Source & Kernel-Checked Static Tables -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.KvCache.KvBlock64Air.Emitted program publicEntries false
end Emit

private def kvCoreRow (v : Nat) : Constant F := .field (v : F)

def kvCoreTables : Aiur.Program F := {
  functions := []
  enums := []
  tables := [
    ⟨"KvBlock64::byte_inputs", .tuple [.field],
      (List.range 256).map fun b => .tuple [kvCoreRow b]⟩,
    ⟨"KvBlock64::exp_lo_vals", .field, expLoTableVals.map kvCoreRow⟩,
    ⟨"KvBlock64::exp_hi_vals", .field, expHiTableVals.map kvCoreRow⟩
  ]
  maps := [
    ⟨"KvBlock64::exp_lo", [("b", .field)], .field, "KvBlock64::byte_inputs", "KvBlock64::exp_lo_vals"⟩,
    ⟨"KvBlock64::exp_hi", [("b", .field)], .field, "KvBlock64::byte_inputs", "KvBlock64::exp_hi_vals"⟩
  ]
}

theorem kvCoreTables_checked : Aiur.typecheck kvCoreTables = .ok () := by
  have hTables : ∀ t ∈ kvCoreTables.tables, Aiur.checkTable kvCoreTables t = .ok () := by
    intro t ht
    simp only [kvCoreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨b, -, rfl⟩ := hrow
      simp [kvCoreRow, Aiur.Value.type]
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨v, -, rfl⟩ := hrow
      simp [kvCoreRow, Aiur.Value.type]
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨v, -, rfl⟩ := hrow
      simp [kvCoreRow, Aiur.Value.type]
  have hNodup : ((List.range 256).map fun b => (Aiur.Value.tuple [kvCoreRow b] : Constant F)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy h
    rw [List.mem_range] at hx hy
    simp only [kvCoreRow, Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
    exact natCast_inj (lt_trans hx (by decide)) (lt_trans hy (by decide)) h
  have hMaps : ∀ m ∈ kvCoreTables.maps, Aiur.checkMap kvCoreTables m = .ok () := by
    intro m hm
    simp only [kvCoreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
        (by simp [expLoTableVals]) hNodup
    · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
        (by simp [expHiTableVals]) hNodup
  exact Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hTables hMaps

def source : Generic.Source F := ⟨Emitted.program, kvCoreTables, kvCoreTables_checked⟩
abbrev W : SourceSemantics.World F := source.world

/-! ## Section 5: Direct Formal Aiur `EvalFn` & AIR Soundness Proofs (`KvBlock64`) -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem expLo_not_fn : Emitted.program.sourceFunction? "KvBlock64::exp_lo" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem expHi_not_fn : Emitted.program.sourceFunction? "KvBlock64::exp_hi" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_expLoMap :
    kvCoreTables.findMap? "KvBlock64::exp_lo" =
      some ⟨"KvBlock64::exp_lo", [("b", .field)], .field, "KvBlock64::byte_inputs", "KvBlock64::exp_lo_vals"⟩ := by
  decide +kernel

private theorem find_expHiMap :
    kvCoreTables.findMap? "KvBlock64::exp_hi" =
      some ⟨"KvBlock64::exp_hi", [("b", .field)], .field, "KvBlock64::byte_inputs", "KvBlock64::exp_hi_vals"⟩ := by
  decide +kernel

private theorem find_check_u16 :
    Emitted.program.sourceFunction? "KvBlock64::check_u16" =
      some { types := [], params := Emitted.KvBlock64.check_u16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.KvBlock64.check_u16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.KvBlock64.check_u16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_u32 :
    Emitted.program.sourceFunction? "KvBlock64::check_u32" =
      some { types := [], params := Emitted.KvBlock64.check_u32.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.KvBlock64.check_u32.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.KvBlock64.check_u32) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_div65536_u :
    Emitted.program.sourceFunction? "KvBlock64::div65536_u" =
      some { types := [], params := Emitted.KvBlock64.div65536_u.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.KvBlock64.div65536_u.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.KvBlock64.div65536_u) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_exp_neg_q4_12 :
    Emitted.program.sourceFunction? "KvBlock64::exp_neg_q4_12" =
      some { types := [], params := Emitted.KvBlock64.exp_neg_q4_12.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.KvBlock64.exp_neg_q4_12.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.KvBlock64.exp_neg_q4_12) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_poly_block64_push :
    Emitted.program.sourceFunction? "KvBlock64::poly_block64_push" =
      some { types := [], params := Emitted.KvBlock64.poly_block64_push.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.KvBlock64.poly_block64_push.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.KvBlock64.poly_block64_push) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem lookup_expLo_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap kvCoreTables "KvBlock64::exp_lo" [v] = .ok row) :
    ∃ a : Nat, a < 256 ∧ v = .field (a : F) ∧
      (row.toValue : SourceValue F) = .field ((expLoTableVals.getD a 0 : Nat) : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change kvCoreTables.findMap? "KvBlock64::exp_lo" = some map at found
  rw [find_expLoMap, Option.some.injEq] at found
  subst found
  have hrows : kvCoreTables.mapRows ⟨"KvBlock64::exp_lo", [("b", .field)], .field, "KvBlock64::byte_inputs", "KvBlock64::exp_lo_vals"⟩ =
      ((List.range 256).map fun b => .tuple [kvCoreRow b]).zip (expLoTableVals.map kvCoreRow) := rfl
  change (key, row) ∈ kvCoreTables.mapRows _ at mem
  rw [hrows] at mem
  have hzipEq : ((List.range 256).map fun b => (Aiur.Value.tuple [kvCoreRow b] : Constant F)).zip
      (expLoTableVals.map kvCoreRow) =
      (List.range 256).map fun b => (.tuple [kvCoreRow b], kvCoreRow (expLoTableVals.getD b 0)) := by
    decide +kernel
  rw [hzipEq, List.mem_map] at mem
  obtain ⟨a, haMem, hkr⟩ := mem
  rw [List.mem_range] at haMem
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, kvCoreRow, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨a, haMem, hv.symm, by simp [Constant.toValue, Value.mapAddress, kvCoreRow]⟩

private theorem lookup_expHi_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap kvCoreTables "KvBlock64::exp_hi" [v] = .ok row) :
    ∃ a : Nat, a < 256 ∧ v = .field (a : F) ∧
      (row.toValue : SourceValue F) = .field ((expHiTableVals.getD a 0 : Nat) : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change kvCoreTables.findMap? "KvBlock64::exp_hi" = some map at found
  rw [find_expHiMap, Option.some.injEq] at found
  subst found
  have hrows : kvCoreTables.mapRows ⟨"KvBlock64::exp_hi", [("b", .field)], .field, "KvBlock64::byte_inputs", "KvBlock64::exp_hi_vals"⟩ =
      ((List.range 256).map fun b => .tuple [kvCoreRow b]).zip (expHiTableVals.map kvCoreRow) := rfl
  change (key, row) ∈ kvCoreTables.mapRows _ at mem
  rw [hrows] at mem
  have hzipEq : ((List.range 256).map fun b => (Aiur.Value.tuple [kvCoreRow b] : Constant F)).zip
      (expHiTableVals.map kvCoreRow) =
      (List.range 256).map fun b => (.tuple [kvCoreRow b], kvCoreRow (expHiTableVals.getD b 0)) := by
    decide +kernel
  rw [hzipEq, List.mem_map] at mem
  obtain ⟨a, haMem, hkr⟩ := mem
  rw [List.mem_range] at haMem
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, kvCoreRow, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨a, haMem, hv.symm, by simp [Constant.toValue, Value.mapAddress, kvCoreRow]⟩

private theorem constant_typed_field_tuple2 {c : Constant F}
    (h : W.typed (.tuple [.field, .field]) c = true) :
    ∃ a b : F, (c.toValue : SourceValue F) = .tuple [.field a, .field b] := by
  obtain ⟨xs, hlen, hval⟩ := constant_typed_field_tuple (n := 2) h
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  all_goals simp at hlen
  exact ⟨a, b, hval⟩

private theorem constant_typed_field_tuple4 {c : Constant F}
    (h : W.typed (.tuple [.field, .field, .field, .field]) c = true) :
    ∃ b0 b1 b2 b3 : F,
      (c.toValue : SourceValue F) = .tuple [.field b0, .field b1, .field b2, .field b3] := by
  obtain ⟨xs, hlen, hval⟩ := constant_typed_field_tuple (n := 4) h
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  all_goals simp at hlen
  exact ⟨b0, b1, b2, b3, hval⟩

/-- Exact `EvalFn` soundness of `KvBlock64::check_u16`: `x` MUST be a 16-bit unsigned integer
`n < 65536`, returning `[n % 256, n / 256]`. -/
theorem check_u16_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "KvBlock64::check_u16" [.field x] h r h') :
    ∃ n : Nat, n < 65536 ∧ x = (n : F) ∧
      r = .tuple [.field ((n % 256 : Nat) : F), .field ((n / 256 : Nat) : F)] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u16 (by decide +kernel) ev
  dsimp only [Emitted.KvBlock64.check_u16] at body
  obtain ⟨hvV, m0, bs0, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (locals := [("x", .field x)]) (n := "x") rfl _ m0 hKey
  subst m0
  obtain ⟨loF, hiF, hcVal⟩ := constant_typed_field_tuple2
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0
  simp only [List.cons_append, List.nil_append] at body
  -- Call 1: exp_lo(lo)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "lo") rfl v1 m1'' hV1
  subst m1''; simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hLook1, _, hm1⟩ := evalFn_map_lookup_inv expLo_not_fn hF1
  subst m1
  obtain ⟨lo, hlo256, hloEq, _⟩ := lookup_expLo_inv hLook1
  have hloF : loF = (lo : F) := Value.field.inj hloEq
  subst hloF
  rw [matchPattern_wildcard] at hM1; cases hM1; simp only [List.nil_append] at body
  -- Call 2: exp_lo(hi)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "hi") rfl v2 m2'' hV2
  subst m2''; simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hLook2, _, hm2⟩ := evalFn_map_lookup_inv expLo_not_fn hF2
  subst m2
  obtain ⟨hi, hhi256, hhiEq, _⟩ := lookup_expLo_inv hLook2
  have hhiF : hiF = (hi : F) := Value.field.inj hhiEq
  subst hhiF
  rw [matchPattern_wildcard] at hM2; cases hM2; simp only [List.nil_append] at body
  -- constrain_eq!(x, lo + 256 * hi)
  obtain ⟨_, m3, _, hChk, hM3, body⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  obtain ⟨rfl, hm3⟩ := computes_add (world := W) (h := h)
    (computes_var (n := "lo") rfl)
    (computes_mul (computes_lit 256) (computes_var (n := "hi") rfl)) vy m3 hR
  subst m3
  have hxEq : x = ((lo + 256 * hi : Nat) : F) := by
    have := Value.field.inj hEq
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [matchPattern_wildcard] at hM3; cases hM3; simp only [List.nil_append] at body
  -- Return [lo, hi]
  obtain ⟨rs, hArr, rfl⟩ := body.array_inv
  obtain ⟨r0, rs1, m4, rfl, hR0, hRs1⟩ := hArr.cons_inv
  obtain ⟨rfl, hm4⟩ := computes_var (world := W) (h := h) (n := "lo") rfl r0 m4 hR0; subst m4
  obtain ⟨r1, rs2, m5, rfl, hR1, hRs2⟩ := hRs1.cons_inv
  obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) (n := "hi") rfl r1 m5 hR1; subst m5
  obtain ⟨rfl, rfl⟩ := hRs2.nil_inv
  refine ⟨lo + 256 * hi, by omega, hxEq, ?_, rfl⟩
  have hmod : (lo + 256 * hi) % 256 = lo := by omega
  have hdiv : (lo + 256 * hi) / 256 = hi := by omega
  rw [hmod, hdiv]

/-- Exact `EvalFn` soundness of `KvBlock64::check_u32`: `x` MUST be a 32-bit unsigned integer `n < 2^32`. -/
theorem check_u32_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "KvBlock64::check_u32" [.field x] h r h') :
    ∃ n : Nat, n < 4294967296 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u32 (by decide +kernel) ev
  dsimp only [Emitted.KvBlock64.check_u32] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (locals := [("x", .field x)]) (n := "x") rfl _ m0 hKey
  subst m0
  obtain ⟨b0F, b1F, b2F, b3F, hcVal⟩ := constant_typed_field_tuple4
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  -- 4 exp_lo checks
  have stepExpLo : ∀ {locs : Environment F Nat} {nm : String} {vF : F} {rest : Generic.Expr F}
      {hr : SourceValue F} {hh hh' : Heap F},
      locs.find? (·.1 == nm) = some (nm, .field vF) →
      EvalExpr W [] locs (.letValue .wildcard (.call "KvBlock64::exp_lo" (some []) [.var nm]) rest) hh hr hh' →
      ∃ b : Nat, b < 256 ∧ vF = (b : F) ∧ EvalExpr W [] locs rest hh hr hh' := by
    intro locs nm vF rest hr hh hh' hloc hev
    obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨v, _, m'', rfl, hV, hN⟩ := hA.cons_inv
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
    obtain ⟨rfl, hm''⟩ := computes_var (world := W) (h := hh) hloc v m'' hV; subst m''
    simp only [instanceName_plain_some] at hF
    obtain ⟨row, hLook, _, hm⟩ := evalFn_map_lookup_inv expLo_not_fn hF; subst m
    obtain ⟨b, hb256, hbEq, _⟩ := lookup_expLo_inv hLook
    rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
    exact ⟨b, hb256, Value.field.inj hbEq, brest⟩
  obtain ⟨b0, hb0, rfl, body⟩ := stepExpLo (nm := "b0") rfl body
  obtain ⟨b1, hb1, rfl, body⟩ := stepExpLo (nm := "b1") rfl body
  obtain ⟨b2, hb2, rfl, body⟩ := stepExpLo (nm := "b2") rfl body
  obtain ⟨b3, hb3, rfl, body⟩ := stepExpLo (nm := "b3") rfl body
  -- constrain_eq!(x, b0 + 256*b1 + 65536*b2 + 16777216*b3);
  obtain ⟨_, mEq, _, hEqE, hMEq, hRet⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hEqE
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  obtain ⟨rfl, hmEq⟩ := computes_add (world := W) (h := h)
    (computes_add
      (computes_add (computes_var (n := "b0") rfl)
        (computes_mul (computes_lit 256) (computes_var (n := "b1") rfl)))
      (computes_mul (computes_lit 65536) (computes_var (n := "b2") rfl)))
    (computes_mul (computes_lit 16777216) (computes_var (n := "b3") rfl)) vy mEq hR; subst mEq
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, by omega, ?_, rfl, rfl⟩
  have := Value.field.inj hEq
  simpa [Nat.cast_add, Nat.cast_mul] using this

/-- Exact `EvalFn` soundness of `KvBlock64::div65536_u` for `n < 2^48`. -/
theorem div65536_u_eval_sound {n : Nat} (hn : n < 281474976710656) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "KvBlock64::div65536_u" [.field (n : F)] h r h') :
    r = .field ((n / 65536 : Nat) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_div65536_u (by decide +kernel) ev
  dsimp only [Emitted.KvBlock64.div65536_u] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (locals := [("x", .field (n : F))]) (n := "x") rfl _ m0 hKey
  subst m0
  obtain ⟨qF, remF, hcVal⟩ := constant_typed_field_tuple2
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  -- check_u32(q)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "q") rfl v1 m1'' hV1
  subst m1''; simp only [instanceName_plain_some] at hF1
  obtain ⟨q, hq32, rfl, _, hm1⟩ := check_u32_eval_sound hF1; subst m1
  rw [matchPattern_wildcard] at hM1; cases hM1; simp only [List.nil_append] at body
  -- check_u16(rem)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "rem") rfl v2 m2'' hV2
  subst m2''; simp only [instanceName_plain_some] at hF2
  obtain ⟨rem, hrem16, rfl, _, hm2⟩ := check_u16_eval_sound hF2; subst m2
  rw [matchPattern_wildcard] at hM2; cases hM2; simp only [List.nil_append] at body
  -- constrain_eq!(q * 65536 + rem, x)
  obtain ⟨_, m3, _, hChk, hM3, body⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
  obtain ⟨rfl, hmL⟩ := computes_add (world := W) (h := h)
    (computes_mul (computes_var (n := "q") rfl) (computes_lit 65536))
    (computes_var (n := "rem") rfl) vx mL hL; subst mL
  obtain ⟨rfl, hm3⟩ := computes_var (world := W) (h := h) (n := "x") rfl vy m3 hR; subst m3
  rw [matchPattern_wildcard] at hM3; cases hM3; simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := computes_var (world := W) (h := h) (n := "q") rfl r h' body
  have hF : ((q * 65536 + rem : Nat) : F) = (n : F) := by
    have := Value.field.inj hEq
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hmod := modulus_eq
  have hNat : q * 65536 + rem = n := natCast_inj (by omega) (by omega) hF
  have hqEq : q = n / 65536 := by omega
  rw [hqEq]; exact ⟨rfl, rfl⟩

/-- Exact `EvalFn` soundness of `KvBlock64::exp_neg_q4_12`:
Any accepting input `delta` MUST satisfy `0 ≤ delta < 65536`, and the output equals the
exact 2-byte homomorphic `zkAttnExpNeg delta` (`floor(T_lo[delta % 256] * T_hi[delta / 256] / 65536)`)! -/
theorem exp_neg_q4_12_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "KvBlock64::exp_neg_q4_12" [.field x] h r h') :
    ∃ delta : Nat, delta < 65536 ∧ x = (delta : F) ∧
      r = .field ((zkAttnExpNeg delta : Nat) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_exp_neg_q4_12 (by decide +kernel) ev
  dsimp only [Emitted.KvBlock64.exp_neg_q4_12] at body
  -- let [lo, hi] = check_u16(delta)
  obtain ⟨_, m0, _, hC0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vs0, m0', hA0, hF0⟩ := hC0.call_inv
  obtain ⟨v0, _, m0'', rfl, hV0, hN0⟩ := hA0.cons_inv
  obtain ⟨rfl, hm0'⟩ := hN0.nil_inv; subst m0'
  obtain ⟨rfl, hm0''⟩ := computes_var (world := W) (h := h) (locals := [("delta", .field x)]) (n := "delta") rfl v0 m0'' hV0
  subst m0''; simp only [instanceName_plain_some] at hF0
  obtain ⟨delta, hdelta, rfl, hRes0, hm0⟩ := check_u16_eval_sound hF0; subst m0
  rw [hRes0] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  -- let t_lo = exp_lo(lo)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "lo") rfl v1 m1'' hV1
  subst m1''; simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hLook1, hVal1, hm1⟩ := evalFn_map_lookup_inv expLo_not_fn hF1; subst m1
  obtain ⟨lo, hlo256, hloEq, hloOut⟩ := lookup_expLo_inv hLook1
  have hloNat : lo = delta % 256 := natCast_inj (by have := modulus_eq; omega) (by have := modulus_eq; omega) (Value.field.inj hloEq).symm
  subst hloNat
  rw [hVal1, hloOut, matchPattern_bind] at hM1; cases hM1; simp only [List.cons_append, List.nil_append] at body
  -- let t_hi = exp_hi(hi)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "hi") rfl v2 m2'' hV2
  subst m2''; simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hLook2, hVal2, hm2⟩ := evalFn_map_lookup_inv expHi_not_fn hF2; subst m2
  obtain ⟨hi, hhi256, hhiEq, hhiOut⟩ := lookup_expHi_inv hLook2
  have hhiNat : hi = delta / 256 := natCast_inj (by have := modulus_eq; omega) (by have := modulus_eq; omega) (Value.field.inj hhiEq).symm
  subst hhiNat
  rw [hVal2, hhiOut, matchPattern_bind] at hM2; cases hM2; simp only [List.cons_append, List.nil_append] at body
  -- div65536_u(t_lo * t_hi)
  obtain ⟨vs3, m3, hA3, hF3⟩ := body.call_inv
  obtain ⟨v3, _, m3', rfl, hV3, hN3⟩ := hA3.cons_inv
  obtain ⟨rfl, hm3⟩ := hN3.nil_inv; subst m3
  obtain ⟨rfl, hm3'⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "t_lo") rfl) (computes_var (n := "t_hi") rfl) v3 m3' hV3
  subst m3'; simp only [instanceName_plain_some] at hF3
  have htLoLe : expLoTableVals.getD (delta % 256) 0 ≤ 65536 := by
    have hall : (List.range 256).all (fun i => expLoTableVals.getD i 0 ≤ 65536) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall (delta % 256) (List.mem_range.mpr (by omega)))
  have htHiLe : expHiTableVals.getD (delta / 256) 0 ≤ 65536 := by
    have hall : (List.range 256).all (fun i => expHiTableVals.getD i 0 ≤ 65536) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall (delta / 256) (List.mem_range.mpr (by omega)))
  have hProdLt : expLoTableVals.getD (delta % 256) 0 * expHiTableVals.getD (delta / 256) 0 < 281474976710656 := by
    have h1 := Nat.mul_le_mul htLoLe htHiLe; omega
  rw [← Nat.cast_mul] at hF3
  obtain ⟨rfl, rfl⟩ := div65536_u_eval_sound hProdLt hF3
  refine ⟨delta, hdelta, rfl, ?_, rfl⟩
  unfold zkAttnExpNeg EXP_SCALE
  have hnot : ¬ (delta ≥ 65536) := by omega
  simp [hnot]

/-- Exact `EvalFn` soundness of `KvBlock64::poly_block64_push`:
Any accepting trace enforces boolean `is_block_end ∈ {0, 1}` and computes the EXACT $O(1)$
immutable `KV_BLOCK = 64` polynomial commitment transition! -/
theorem poly_block64_push_eval_sound {c p α tok isEnd : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "KvBlock64::poly_block64_push"
      [.field c, .field p, .field α, .field tok, .field isEnd] h r h') :
    (isEnd = 0 ∧ r = .tuple [.field 0, .field (c + tok * p), .field (p * α)] ∧ h' = h) ∨
    (isEnd = 1 ∧ r = .tuple [.field (c + tok * p), .field 0, .field 1] ∧ h' = h) := by
  have body := EvalFn.function_inv find_poly_block64_push (by decide +kernel) ev
  dsimp only [Emitted.KvBlock64.poly_block64_push] at body
  obtain ⟨_, m0, _, hChk, hM0, body⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hChk
  obtain ⟨rfl, hmL⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "is_block_end") rfl)
    (computes_sub (computes_var (n := "is_block_end") rfl) (computes_lit 1)) vx mL hL
  subst mL
  obtain ⟨rfl, hm0⟩ := hR.literal_inv; subst m0
  have hBool := bool_of_mul_sub_one (Value.field.inj hEq)
  rw [matchPattern_wildcard] at hM0; cases hM0; simp only [List.nil_append] at body
  obtain ⟨ncV, m1, _, hNC, hM1, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm1⟩ := computes_add (world := W) (h := h)
    (computes_var (n := "active_commit") rfl)
    (computes_mul (computes_var (n := "tok_val") rfl) (computes_var (n := "active_pow") rfl)) ncV m1 hNC
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨sv, m2, bs2, bExpr, hScrut, hSel, hBranch⟩ := body.matchValue_inv
  obtain ⟨rfl, hm2⟩ := computes_var (world := W) (h := h) (n := "is_block_end") rfl sv m2 hScrut
  subst m2
  rcases hBool with rfl | rfl
  · left
    simp only [SourceSemantics.selectArm, source, Generic.Source.world, Generic.sourceWorld,
      World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte,
      bind, Except.bind, pure, Except.pure] at hSel
    cases hSel; simp only [List.nil_append] at hBranch
    obtain ⟨rs, hArr, rfl⟩ := hBranch.array_inv
    obtain ⟨r0, rs1, ma, rfl, h0, h1⟩ := hArr.cons_inv
    obtain ⟨rfl, hma⟩ := h0.literal_inv; subst ma
    obtain ⟨r1, rs2, mb, rfl, h2, h3⟩ := h1.cons_inv
    obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) (n := "next_commit") rfl r1 mb h2; subst mb
    obtain ⟨r2, rs3, mc, rfl, h4, h5⟩ := h3.cons_inv
    obtain ⟨rfl, hmc⟩ := computes_mul (world := W) (h := h)
      (computes_var (n := "active_pow") rfl) (computes_var (n := "alpha") rfl) r2 mc h4; subst mc
    obtain ⟨rfl, rfl⟩ := h5.nil_inv
    exact ⟨rfl, rfl, rfl⟩
  · right
    simp only [SourceSemantics.selectArm, source, Generic.Source.world, Generic.sourceWorld,
      World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
      bind, Except.bind, pure, Except.pure] at hSel
    cases hSel; simp only [List.nil_append] at hBranch
    obtain ⟨rs, hArr, rfl⟩ := hBranch.array_inv
    obtain ⟨r0, rs1, ma, rfl, h0, h1⟩ := hArr.cons_inv
    obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "next_commit") rfl r0 ma h0; subst ma
    obtain ⟨r1, rs2, mb, rfl, h2, h3⟩ := h1.cons_inv
    obtain ⟨rfl, hmb⟩ := h2.literal_inv; subst mb
    obtain ⟨r2, rs3, mc, rfl, h4, h5⟩ := h3.cons_inv
    obtain ⟨rfl, hmc⟩ := h4.literal_inv; subst mc
    obtain ⟨rfl, rfl⟩ := h5.nil_inv
    exact ⟨rfl, rfl, rfl⟩

/-- **Headline AIR Soundness Theorem (`kvBlock64Air_sound`):**
For any compiled Formal Aiur `KvBlock64` artifact:
1. Any accepting AIR trace for `KvBlock64::exp_neg_q4_12` enforces `0 ≤ delta < 65536` and
   exact 2-byte homomorphic `zkAttnExpNeg delta`.
2. Any accepting AIR trace for `KvBlock64::poly_block64_push` enforces exact $O(1)$
   immutable `KV_BLOCK = 64` polynomial commitment advancement (matching `kv_block64_poly_append_eq_full`). -/
theorem kvBlock64Air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    (∀ {rom x outF wires output rows},
      compiled.artifact.check rom ⟨"KvBlock64::exp_neg_q4_12", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires (entryValues [.field x]) →
      output.decode specialized.program.enums = some (.field outF) →
      ∃ delta : Nat, delta < 65536 ∧ x = (delta : F) ∧ outF = ((zkAttnExpNeg delta : Nat) : F)) ∧
    (∀ {rom c p α tok isEnd f0 f1 f2 wires output rows},
      compiled.artifact.check rom ⟨"KvBlock64::poly_block64_push", wires, output⟩ rows = .ok () →
      DecodesValues specialized.program.enums wires
        (entryValues [.field c, .field p, .field α, .field tok, .field isEnd]) →
      output.decode specialized.program.enums = some (.tuple [.field f0, .field f1, .field f2]) →
      (isEnd = 0 ∧ f0 = 0 ∧ f1 = c + tok * p ∧ f2 = p * α) ∨
      (isEnd = 1 ∧ f0 = c + tok * p ∧ f1 = 0 ∧ f2 = 1)) := by
  constructor
  · intro rom x outF wires output rows hchk hargs hdec
    obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
    obtain ⟨delta, hlt, rfl, hEq, _⟩ := exp_neg_q4_12_eval_sound hev
    exact ⟨delta, hlt, rfl, Value.field.inj hEq⟩
  · intro rom c p α tok isEnd f0 f1 f2 wires output rows hchk hargs hdec
    obtain ⟨val, heap, ⟨_, _, hev⟩, hrep⟩ := compiled.check_sound hchk hargs hdec
    obtain rfl := represents_tuple_fields_inv (xs := [f0, f1, f2]) hrep
    rcases poly_block64_push_eval_sound hev with ⟨rfl, hEq, _⟩ | ⟨rfl, hEq, _⟩
    · simp only [List.map_cons, List.map_nil, Value.tuple.injEq, List.cons.injEq, Value.field.injEq,
        and_true] at hEq
      exact Or.inl ⟨rfl, hEq.1, hEq.2.1, hEq.2.2⟩
    · simp only [List.map_cons, List.map_nil, Value.tuple.injEq, List.cons.injEq, Value.field.injEq,
        and_true] at hEq
      exact Or.inr ⟨rfl, hEq.1, hEq.2.1, hEq.2.2⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.KvCache.KvBlock64Air.kvBlock64Air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kvBlock64Air_sound

end IxCCAiurZkml.KvCache.KvBlock64Air
