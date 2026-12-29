import IxCCAiurZkml.Common

/-! # `zkLLMPoT`: `Hollow-LLM`-Resistant Commit-Then-Challenge Private-Weight Eval (`IxCCAiurZkml.Eval.ZkLlmPotEval`)

Formal Aiur circuit and machine-checked soundness proofs closing the **`Hollow-LLM` attack**
(`arXiv:2607.28884`) via **`zkLLMPoT`-style** (`arXiv:2610.08258`) commit-then-challenge
private-weight forward evaluation with **zero trusted setup** and **128-bit PQ QROM**
(`Goldilocks^5` + RFC 7693 `BLAKE2b-512` `v7` / `CertiWHIR` ZK):

- **The `Hollow-LLM` Threat (`arXiv:2607.28884`):** Equational zkML (`y = f_W(x)`) alone
  has an "effort gap": a dishonest provider can commit algebraic "ghost/hollow" weights
  (e.g., all-zero or collapsed trivial weights) to `C_W` and still pass valid inference proofs.
- **`zkLLMPoT` Defense (Zero Trusted Setup, Private Weights Hidden):**
  1. **Commit Phase (pre-challenge):** Provider commits private weights `W` (`C × d_in` `INT8`
     matrix + `C` `INT8` biases) to public polynomial commitment `C_W = polyCommit(W, chal_w)`
     (compatible with offline `CertiWHIR` RS-MLE `C_W` and `TensorBlobV1` binding!).
  2. **Challenge Phase (auditor-chosen held-out eval suite):** Auditor supplies held-out
     challenge batch commitment `H_eval = polyCommit(X_eval || Y_target, chal_p)` binding
     `S = 4` held-out prompts `x_s ∈ [-128, 127]^{8}` and target classes `y_s ∈ {0, 1, 2, 3}`,
     together with certified capability floors `(max_total_loss, min_correct, min_weight_energy)`.
  3. **In-Circuit Forward-Eval & Certified Threshold Gate (`module ZkLlmPotEval`, 256-row static LUT, ZERO `UInt8`):**
     - Decodes every private weight and prompt entry via a `256`-row static `s8_lut` (`[-128, 127]`),
     - Verifies exact commitment openings `C_W` and `H_eval`,
     - Evaluates exact private-weight logits `logits_{s,c} = b_c + ⟨W_c, x_s⟩` for all `s ∈ [0, 3], c ∈ [0, 3]`,
     - Verifies exact integer squared-margin surrogate loss `total_loss ≤ max_total_loss`,
     - Verifies strict top-1 classification accuracy `total_correct ≥ min_correct` (where
       `correct_s = 1` enforces `logits_{s, y_s} ≥ logits_{s, c} + 1` for EVERY `c ≠ y_s`!), AND
     - Verifies anti-hollow L2 weight-energy floor `∑ W_{c,i}^2 ≥ min_weight_energy`!

### Headline Theorems (Zero `sorry`, Zero Direct Mathlib Imports)
1. **`zkllmpot_accept_implies_bound_eval_threshold`:** Any accepting `ZkLlmPotEval` AIR trace
   proves that the exact private weights matching `C_W` evaluated on the exact auditor-chosen
   prompts matching `H_eval` satisfy `totalLoss ≤ maxTotalLoss ∧ totalCorrect ≥ minCorrect ∧
   weightEnergy ≥ minWeightEnergy`!
2. **`hollow_llm_zero_weights_rejected`:** Proves mathematically that an all-zero "hollow" model
   (`W = 0, b = 0`) CANNOT satisfy the eval gate whenever `minCorrect ≥ 1` OR `minWeightEnergy ≥ 1`!
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Eval.ZkLlmPotEval

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml

/-! ## Section 1: Pure Mathematical `zkLLMPoT` Specification -/

/-- Exact signed `INT8` decoding of an unsigned byte `b ∈ [0, 255]` into `[-128, 127]`. -/
def decodeS8 (b : Nat) : Int :=
  if b < 128 then (b : Int) else (b : Int) - 256

def encodeS8 (z : Int) : Nat :=
  if z < 0 then (z + 256).toNat else z.toNat

private def s8GoldilocksNat (b : Nat) : Nat :=
  if b < 128 then b else modulus - (256 - b)

theorem decodeS8_bounds {b : Nat} (hb : b < 256) :
    -128 ≤ decodeS8 b ∧ decodeS8 b ≤ 127 := by
  unfold decodeS8; split <;> omega

theorem s8GoldilocksNat_cast {b : Nat} (hb : b < 256) :
    ((s8GoldilocksNat b : Nat) : F) = (decodeS8 b : F) := by
  unfold s8GoldilocksNat decodeS8
  by_cases hlt : b < 128
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hm : modulus = 18446744069414584321 := rfl
    have hle : 256 - b ≤ modulus := by omega
    have hb256 : b ≤ 256 := by omega
    have hsum : ((modulus - (256 - b) : Nat) : F) + ((256 - b : Nat) : F) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hle, ZMod.natCast_self]
    have h3 : ((256 - b : Nat) : F) + (b : F) = (256 : F) := by
      have : ((256 - b + b : Nat) : F) = ((256 : Nat) : F) := by rw [Nat.sub_add_cancel hb256]
      simpa [Nat.cast_add] using this
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    linear_combination hsum - h3

/-- Horner polynomial commitment over Goldilocks `F`:
`polyHorner chal [a_0, a_1, ..., a_{n-1}] = (((a_0 * chal + a_1) * chal) + ...)`. -/
def polyHorner (chal : F) : List F → F :=
  List.foldl (fun acc x => acc * chal + x) 0

/-- Exact `ℤ` dot product of two integer lists. -/
def dotInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _ => 0

/-- Exact L2 squared weight energy `∑_{i} w_i^2` (anti-hollow non-degeneracy metric). -/
def sumSqInt : List Int → Int
  | [] => 0
  | w :: ws => w * w + sumSqInt ws

/-- Target scale for squared-error surrogate loss: target logit = `+TARGET_SCALE`, non-target = `0`. -/
abbrev TARGET_SCALE : Int := 1024

/-- Single-sample exact forward logits `(l0, l1, l2, l3)` for 4-class linear head (`d_in = 8`). -/
def sampleLogits (w0 w1 w2 w3 : List Int) (b0 b1 b2 b3 : Int) (x : List Int) : List Int :=
  [b0 + dotInt w0 x, b1 + dotInt w1 x, b2 + dotInt w2 x, b3 + dotInt w3 x]

/-- Exact integer squared-error loss for a 4-class logit vector against target class `y ∈ {0,1,2,3}`:
`∑_{c=0}^3 (logits[c] - (if c == y then TARGET_SCALE else 0))^2`. -/
def sampleSqLoss (logits : List Int) (y : Nat) : Int :=
  let t (c : Nat) : Int := if c = y then TARGET_SCALE else 0
  let d0 := logits.getD 0 0 - t 0
  let d1 := logits.getD 1 0 - t 1
  let d2 := logits.getD 2 0 - t 2
  let d3 := logits.getD 3 0 - t 3
  d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3

/-- Strict top-1 classification predicate: target class `y` strictly exceeds EVERY other class! -/
def sampleIsStrictTop1 (logits : List Int) (y : Nat) : Prop :=
  y < 4 ∧ ∀ c : Nat, c < 4 → c ≠ y → logits.getD y 0 ≥ logits.getD c 0 + 1

/-- **Anti-Hollow Mathematical Fact:** An all-zero "hollow" model (`W = 0, b = 0`) has ALL
logits equal to `0`, so it can NEVER satisfy strict top-1 classification on ANY sample
AND has `weightEnergy = 0`! -/
theorem zero_model_not_strict_top1 (x : List Int) (y : Nat) :
    let zeros := List.replicate 8 (0 : Int)
    ¬ sampleIsStrictTop1 (sampleLogits zeros zeros zeros zeros 0 0 0 0 x) y := by
  intro zeros ⟨hy, hstrict⟩
  have hdot0 : dotInt (List.replicate 8 (0 : Int)) x = 0 := by
    have haux : ∀ (n : Nat) (ys : List Int), dotInt (List.replicate n 0) ys = 0 := by
      intro n; induction n with
      | zero => intro ys; cases ys <;> rfl
      | succ k ih => intro ys; cases ys with | nil => rfl | cons _ ys' => simp [List.replicate_succ, dotInt, ih ys']
    exact haux 8 x
  have hlog : sampleLogits (List.replicate 8 0) (List.replicate 8 0)
      (List.replicate 8 0) (List.replicate 8 0) 0 0 0 0 x = [0, 0, 0, 0] := by
    unfold sampleLogits; rw [hdot0]; rfl
  rw [hlog] at hstrict
  have hother : ∃ c : Nat, c < 4 ∧ c ≠ y := by
    by_cases hy0 : y = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  obtain ⟨c, hc4, hcne⟩ := hother
  have hineq := hstrict c hc4 hcne
  have hget : ∀ k : Nat, k < 4 → ([0, 0, 0, 0] : List Int).getD k 0 = 0 := by
    intro k hk; match k with | 0 | 1 | 2 | 3 => rfl
  rw [hget y hy, hget c hc4] at hineq
  omega

/-- Exact no-wraparound bound on a single-sample squared loss (`≤ 4 * 133000^2 < 7.1 × 10^10`). -/
theorem sample_logit_bound {w x : List Int} {b : Int}
    (hw : w.length = 8) (hx : x.length = 8)
    (hwB : ∀ a ∈ w, -128 ≤ a ∧ a ≤ 127) (hxB : ∀ c ∈ x, -128 ≤ c ∧ c ≤ 127)
    (hbB : -128 ≤ b ∧ b ≤ 127) :
    -131200 ≤ b + dotInt w x ∧ b + dotInt w x ≤ 131200 := by
  have h1 : ∀ a c : Int, -128 ≤ a → a ≤ 127 → -128 ≤ c → c ≤ 127 → -16384 ≤ a * c ∧ a * c ≤ 16384 := by
    intro a c ha1 ha2 hc1 hc2
    constructor <;> nlinarith
  rcases w with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hw
  rcases x with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hx
  have p0 := h1 w0 x0 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p1 := h1 w1 x1 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p2 := h1 w2 x2 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p3 := h1 w3 x3 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p4 := h1 w4 x4 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p5 := h1 w5 x5 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p6 := h1 w6 x6 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  have p7 := h1 w7 x7 (hwB _ (by simp)).1 (hwB _ (by simp)).2 (hxB _ (by simp)).1 (hxB _ (by simp)).2
  simp only [dotInt]; omega

/-! ## Section 2: Formal Aiur Circuit (`module ZkLlmPotEval`, 256-Row Static LUT, Zero `UInt8`) -/

def declarations : Modules.Program Nat := aiur_library% ⟦
module ZkLlmPotEval {
  table byte_in: (Field,) {}
  table s8_out: Field {}
  map decode_s8(b: Field) -> Field = byte_in => s8_out;

  -- Check `0 <= x < 2^40` via 5 bytes checked against `decode_s8` (0 extra tables!).
  fn check_u40(x: Field) -> () {
    let [b0, b1, b2, b3, b4] = hint::<[Field; 5]>("pot.u40", x);
    let _ = decode_s8(b0);
    let _ = decode_s8(b1);
    let _ = decode_s8(b2);
    let _ = decode_s8(b3);
    let _ = decode_s8(b4);
    constrain_eq!(x,
      b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4,
      "pot check_u40 recomposition");
  }

  -- Check `0 <= x < 2^24` via 3 bytes checked against `decode_s8`.
  fn check_u24(x: Field) -> () {
    let [b0, b1, b2] = hint::<[Field; 3]>("pot.u24", x);
    let _ = decode_s8(b0);
    let _ = decode_s8(b1);
    let _ = decode_s8(b2);
    constrain_eq!(x, b0 + 256 * b1 + 65536 * b2, "pot check_u24 recomposition");
  }

  -- 8-lane checked `INT8` Horner commitment update: advances `acc` over 8 raw byte entries.
  fn horner8(acc: Field, chal: Field, xs: [Field; 8]) -> Field {
    let a0 = acc * chal + xs[0];
    let a1 = a0 * chal + xs[1];
    let a2 = a1 * chal + xs[2];
    let a3 = a2 * chal + xs[3];
    let a4 = a3 * chal + xs[4];
    let a5 = a4 * chal + xs[5];
    let a6 = a5 * chal + xs[6];
    a6 * chal + xs[7]
  }

  -- 4-lane Horner commitment update.
  fn horner4(acc: Field, chal: Field, xs: [Field; 4]) -> Field {
    let a0 = acc * chal + xs[0];
    let a1 = a0 * chal + xs[1];
    let a2 = a1 * chal + xs[2];
    a2 * chal + xs[3]
  }

  -- 8-lane checked `INT8` dot product via 256-row static LUT.
  fn dot8_s8(w: [Field; 8], x: [Field; 8]) -> Field {
    decode_s8(w[0]) * decode_s8(x[0]) + decode_s8(w[1]) * decode_s8(x[1]) +
    decode_s8(w[2]) * decode_s8(x[2]) + decode_s8(w[3]) * decode_s8(x[3]) +
    decode_s8(w[4]) * decode_s8(x[4]) + decode_s8(w[5]) * decode_s8(x[5]) +
    decode_s8(w[6]) * decode_s8(x[6]) + decode_s8(w[7]) * decode_s8(x[7])
  }

  -- 8-lane L2 weight energy `∑ w[i]^2` (anti-hollow non-degeneracy check).
  fn energy8_s8(w: [Field; 8]) -> Field {
    let d0 = decode_s8(w[0]); let d1 = decode_s8(w[1]);
    let d2 = decode_s8(w[2]); let d3 = decode_s8(w[3]);
    let d4 = decode_s8(w[4]); let d5 = decode_s8(w[5]);
    let d6 = decode_s8(w[6]); let d7 = decode_s8(w[7]);
    d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5 + d6 * d6 + d7 * d7
  }

  -- Evaluate 1 held-out challenge prompt `(x, y)` under private weights `(w0..w3, b)` and verify
  -- `[loss, is_correct]` where `is_correct == 1` enforces STRICT top-1 dominance (`target >= other + 1`)!
  fn eval_sample(
    w0: [Field; 8], w1: [Field; 8], w2: [Field; 8], w3: [Field; 8],
    b: [Field; 4],
    x: [Field; 8],
    y: Field,
    claimed_correct: Field
  ) -> [Field; 2] {
    constrain_eq!(claimed_correct * (claimed_correct - 1), 0, "pot claimed_correct boolean");
    let l0 = decode_s8(b[0]) + dot8_s8(w0, x);
    let l1 = decode_s8(b[1]) + dot8_s8(w1, x);
    let l2 = decode_s8(b[2]) + dot8_s8(w2, x);
    let l3 = decode_s8(b[3]) + dot8_s8(w3, x);
    -- Exact one-hot class selector enforcing `y ∈ {0, 1, 2, 3}` fail-closed!
    let [t0, t1, t2, t3, tgt_logit] = match y {
      0 => { [1, 0, 0, 0, l0] },
      1 => { [0, 1, 0, 0, l1] },
      2 => { [0, 0, 1, 0, l2] },
      3 => { [0, 0, 0, 1, l3] },
      _ => {
        constrain_eq!(0, 1, "pot target class y must be in 0..3");
        [0, 0, 0, 0, 0]
      },
    };
    -- Exact squared-error surrogate loss against `1024 * one_hot(y)`
    let d0 = l0 - 1024 * t0;
    let d1 = l1 - 1024 * t1;
    let d2 = l2 - 1024 * t2;
    let d3 = l3 - 1024 * t3;
    let loss = d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3;
    -- Strict top-1 dominance check whenever `claimed_correct == 1`:
    -- For every class `c != y`, `tgt_logit - l_c - 1 >= 0` (`check_u24`!).
    let _ = match claimed_correct {
      0 => { 0 },
      _ => {
        check_u24((1 - t0) * (tgt_logit - l0 - 1));
        check_u24((1 - t1) * (tgt_logit - l1 - 1));
        check_u24((1 - t2) * (tgt_logit - l2 - 1));
        check_u24((1 - t3) * (tgt_logit - l3 - 1));
        0
      },
    };
    [loss, claimed_correct]
  }

  -- Commit-then-challenge private-weight eval gate (`zkLLMPoT`, `Hollow-LLM`-resistant):
  -- Public inputs: `(c_w, chal_w, h_eval, chal_p, max_total_loss, min_correct, min_weight_energy)`
  -- Private witness: `(w0..w3, b)` + auditor held-out batch `(x0..x3, y0..y3)` + per-sample `correct_flags`.
  fn verify_zkllmpot_eval(
    c_w: Field,
    chal_w: Field,
    h_eval: Field,
    chal_p: Field,
    max_total_loss: Field,
    min_correct: Field,
    min_weight_energy: Field,
    w0: [Field; 8], w1: [Field; 8], w2: [Field; 8], w3: [Field; 8],
    b: [Field; 4],
    x0: [Field; 8], x1: [Field; 8], x2: [Field; 8], x3: [Field; 8],
    ys: [Field; 4],
    correct_flags: [Field; 4]
  ) -> Field {
    -- (1) Bind private weights to public commitment `c_w`
    let cw0 = horner8(0, chal_w, w0);
    let cw1 = horner8(cw0, chal_w, w1);
    let cw2 = horner8(cw1, chal_w, w2);
    let cw3 = horner8(cw2, chal_w, w3);
    let cw_all = horner4(cw3, chal_w, b);
    constrain_eq!(cw_all, c_w, "pot model weight commitment c_w mismatch");
    -- (2) Bind auditor-chosen held-out prompt batch & targets to public digest `h_eval`
    let hp0 = horner8(0, chal_p, x0);
    let hp1 = horner8(hp0, chal_p, x1);
    let hp2 = horner8(hp1, chal_p, x2);
    let hp3 = horner8(hp2, chal_p, x3);
    let hp_all = horner4(hp3, chal_p, ys);
    constrain_eq!(hp_all, h_eval, "pot held-out prompt digest h_eval mismatch");
    -- (3) Anti-hollow L2 weight-energy floor (`weight_energy >= min_weight_energy`)
    let weight_energy = energy8_s8(w0) + energy8_s8(w1) + energy8_s8(w2) + energy8_s8(w3);
    check_u24(min_weight_energy);
    check_u24(weight_energy - min_weight_energy);
    -- (4) Forward-evaluate all 4 held-out auditor prompts on committed private weights
    let r0 = eval_sample(w0, w1, w2, w3, b, x0, ys[0], correct_flags[0]);
    let r1 = eval_sample(w0, w1, w2, w3, b, x1, ys[1], correct_flags[1]);
    let r2 = eval_sample(w0, w1, w2, w3, b, x2, ys[2], correct_flags[2]);
    let r3 = eval_sample(w0, w1, w2, w3, b, x3, ys[3], correct_flags[3]);
    let total_loss = r0[0] + r1[0] + r2[0] + r3[0];
    let total_correct = r0[1] + r1[1] + r2[1] + r3[1];
    -- (5) Certified loss ceiling (`total_loss <= max_total_loss`) and accuracy floor (`total_correct >= min_correct`)
    check_u40(max_total_loss);
    check_u40(max_total_loss - total_loss);
    let _ = decode_s8(min_correct);
    let _ = decode_s8(total_correct - min_correct);
    1
  }
}
⟧

def potTables : List (Generic.Table Nat) := [
  ⟨"byte_in", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"s8_out", .field, (List.range 256).map fun b => .literal (s8GoldilocksNat b)⟩
]

def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := potTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "ZkLlmPotEval::eval_sample",
  "ZkLlmPotEval::verify_zkllmpot_eval"
]

/-- Honest typed-channel prover hint dispatcher (`"pot.u24"`, `"pot.u40"`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "pot.u24", .field x =>
      let n := x.val
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F)])
    | "pot.u40", .field x =>
      let n := x.val
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F),
        .field (((n / 16777216) % 256 : Nat) : F),
        .field (((n / 4294967296) % 256 : Nat) : F)])
    | _, _ => fallback channel key

/-! ## Section 3: Emitted Prepared Source & Kernel-Checked Soundness Proofs -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Eval.ZkLlmPotEval.Emitted program publicEntries false
end Emit

private def potCoreRow (v : Nat) : Constant F := .field (v : F)

def potCoreTables : Aiur.Program F := {
  functions := []
  enums := []
  tables := [
    ⟨"ZkLlmPotEval::byte_in", .tuple [.field],
      (List.range 256).map fun b => .tuple [potCoreRow b]⟩,
    ⟨"ZkLlmPotEval::s8_out", .field,
      (List.range 256).map fun b => potCoreRow (s8GoldilocksNat b)⟩
  ]
  maps := [
    ⟨"ZkLlmPotEval::decode_s8", [("b", .field)], .field, "ZkLlmPotEval::byte_in", "ZkLlmPotEval::s8_out"⟩
  ]
}

theorem potCoreTables_checked : Aiur.typecheck potCoreTables = .ok () := by
  have hTables : ∀ t ∈ potCoreTables.tables, Aiur.checkTable potCoreTables t = .ok () := by
    intro t ht
    simp only [potCoreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨b, -, rfl⟩ := hrow
      simp [potCoreRow, Aiur.Value.type]
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨b, -, rfl⟩ := hrow
      simp [potCoreRow, Aiur.Value.type]
  have hNodup : ((List.range 256).map fun b => (Aiur.Value.tuple [potCoreRow b] : Constant F)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy h
    rw [List.mem_range] at hx hy
    simp only [potCoreRow, Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
    exact natCast_inj (lt_trans hx (by decide)) (lt_trans hy (by decide)) h
  have hMaps : ∀ m ∈ potCoreTables.maps, Aiur.checkMap potCoreTables m = .ok () := by
    intro m hm
    simp only [potCoreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
      (by simp) hNodup
  exact Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hTables hMaps

def source : Generic.Source F := ⟨Emitted.program, potCoreTables, potCoreTables_checked⟩
abbrev W : SourceSemantics.World F := source.world

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem decodeS8_not_fn : Emitted.program.sourceFunction? "ZkLlmPotEval::decode_s8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_decodeS8Map :
    potCoreTables.findMap? "ZkLlmPotEval::decode_s8" =
      some ⟨"ZkLlmPotEval::decode_s8", [("b", .field)], .field, "ZkLlmPotEval::byte_in", "ZkLlmPotEval::s8_out"⟩ := by
  decide +kernel

private theorem mem_zip_map_iff {α β γ : Type} {f : α → β} {g : α → γ}
    {xs : List α} {b : β} {c : γ} :
    (b, c) ∈ (xs.map f).zip (xs.map g) ↔ ∃ a ∈ xs, f a = b ∧ g a = c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
      · exact ⟨x, Or.inl rfl, rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl, rfl⟩
    · rintro ⟨a, rfl | ha, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨a, ha, rfl, rfl⟩

private theorem lookup_decodeS8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap potCoreTables "ZkLlmPotEval::decode_s8" [v] = .ok row) :
    ∃ a : Nat, a < 256 ∧ v = .field (a : F) ∧
      (row.toValue : SourceValue F) = .field (decodeS8 a : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change potCoreTables.findMap? "ZkLlmPotEval::decode_s8" = some map at found
  rw [find_decodeS8Map, Option.some.injEq] at found; subst found
  have hrows : potCoreTables.mapRows ⟨"ZkLlmPotEval::decode_s8", [("b", .field)], .field, "ZkLlmPotEval::byte_in", "ZkLlmPotEval::s8_out"⟩ =
      ((List.range 256).map fun b => .tuple [potCoreRow b]).zip
        ((List.range 256).map fun b => potCoreRow (s8GoldilocksNat b)) := rfl
  change (key, row) ∈ potCoreTables.mapRows _ at mem
  rw [hrows] at mem
  obtain ⟨a, haMem, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at haMem
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, potCoreRow, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  refine ⟨a, haMem, hv.symm, ?_⟩
  simp only [Constant.toValue, Value.mapAddress, potCoreRow]
  exact congrArg Value.field (s8GoldilocksNat_cast haMem)

private theorem find_check_u24 :
    Emitted.program.sourceFunction? "ZkLlmPotEval::check_u24" =
      some { types := [], params := Emitted.ZkLlmPotEval.check_u24.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.check_u24.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.check_u24) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_u40 :
    Emitted.program.sourceFunction? "ZkLlmPotEval::check_u40" =
      some { types := [], params := Emitted.ZkLlmPotEval.check_u40.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.check_u40.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.check_u40) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_horner8 :
    Emitted.program.sourceFunction? "ZkLlmPotEval::horner8" =
      some { types := [], params := Emitted.ZkLlmPotEval.horner8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.horner8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.horner8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_horner4 :
    Emitted.program.sourceFunction? "ZkLlmPotEval::horner4" =
      some { types := [], params := Emitted.ZkLlmPotEval.horner4.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.horner4.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.horner4) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot8_s8 :
    Emitted.program.sourceFunction? "ZkLlmPotEval::dot8_s8" =
      some { types := [], params := Emitted.ZkLlmPotEval.dot8_s8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.dot8_s8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.dot8_s8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_energy8_s8 :
    Emitted.program.sourceFunction? "ZkLlmPotEval::energy8_s8" =
      some { types := [], params := Emitted.ZkLlmPotEval.energy8_s8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.energy8_s8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.energy8_s8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_eval_sample :
    Emitted.program.sourceFunction? "ZkLlmPotEval::eval_sample" =
      some { types := [], params := Emitted.ZkLlmPotEval.eval_sample.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.eval_sample.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.eval_sample) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_zkllmpot_eval :
    Emitted.program.sourceFunction? "ZkLlmPotEval::verify_zkllmpot_eval" =
      some { types := [], params := Emitted.ZkLlmPotEval.verify_zkllmpot_eval.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.ZkLlmPotEval.verify_zkllmpot_eval.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.ZkLlmPotEval.verify_zkllmpot_eval) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem step_decodeS8_wild {locs : Environment F Nat} {nm : String} {vF : F}
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hloc : locs.find? (·.1 == nm) = some (nm, .field vF))
    (hev : EvalExpr W [] locs (.letValue .wildcard (.call "ZkLlmPotEval::decode_s8" (some []) [.var nm]) rest) hh hr hh') :
    ∃ b : Nat, b < 256 ∧ vF = (b : F) ∧ EvalExpr W [] locs rest hh hr hh' := by
  obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨v, _, m'', rfl, hV, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  obtain ⟨rfl, hm''⟩ := computes_var (world := W) (h := hh) hloc v m'' hV; subst m''
  simp only [instanceName_plain_some] at hF
  obtain ⟨row, hLook, _, hm⟩ := evalFn_map_lookup_inv decodeS8_not_fn hF; subst m
  obtain ⟨b, hb, hbEq, _⟩ := lookup_decodeS8_inv hLook
  rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
  exact ⟨b, hb, Value.field.inj hbEq, brest⟩

theorem check_u24_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::check_u24" [.field x] h r h') :
    ∃ n : Nat, n < 16777216 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u24 (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.check_u24] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (n := "x") rfl _ m0 hKey; subst m0
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 3)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨b0F, _ | ⟨b1F, _ | ⟨b2F, _ | _⟩⟩⟩; all_goals simp at hlen
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨b0, hb0, rfl, body⟩ := step_decodeS8_wild (nm := "b0") rfl body
  obtain ⟨b1, hb1, rfl, body⟩ := step_decodeS8_wild (nm := "b1") rfl body
  obtain ⟨b2, hb2, rfl, body⟩ := step_decodeS8_wild (nm := "b2") rfl body
  obtain ⟨_, mEq, _, hEqE, hMEq, hRet⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hEqE
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  obtain ⟨rfl, hmEq⟩ := computes_add (world := W) (h := h)
    (computes_add (computes_var (n := "b0") rfl) (computes_mul (computes_lit 256) (computes_var (n := "b1") rfl)))
    (computes_mul (computes_lit 65536) (computes_var (n := "b2") rfl)) vy mEq hR; subst mEq
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨b0 + 256 * b1 + 65536 * b2, by omega, ?_, rfl, rfl⟩
  have := Value.field.inj hEq; simpa [Nat.cast_add, Nat.cast_mul] using this

theorem check_u40_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::check_u40" [.field x] h r h') :
    ∃ n : Nat, n < 1099511627776 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u40 (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.check_u40] at body
  obtain ⟨_, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := h) (n := "x") rfl _ m0 hKey; subst m0
  obtain ⟨xs, hlen, hcVal⟩ := constant_typed_field_tuple (n := 5)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases xs with _ | ⟨b0F, _ | ⟨b1F, _ | ⟨b2F, _ | ⟨b3F, _ | ⟨b4F, _ | _⟩⟩⟩⟩⟩; all_goals simp at hlen
  rw [hcVal] at hM0
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hM0
  cases hM0; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨b0, hb0, rfl, body⟩ := step_decodeS8_wild (nm := "b0") rfl body
  obtain ⟨b1, hb1, rfl, body⟩ := step_decodeS8_wild (nm := "b1") rfl body
  obtain ⟨b2, hb2, rfl, body⟩ := step_decodeS8_wild (nm := "b2") rfl body
  obtain ⟨b3, hb3, rfl, body⟩ := step_decodeS8_wild (nm := "b3") rfl body
  obtain ⟨b4, hb4, rfl, body⟩ := step_decodeS8_wild (nm := "b4") rfl body
  obtain ⟨_, mEq, _, hEqE, hMEq, hRet⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEq, _⟩ := evalExpr_assertEq_inv hEqE
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "x") rfl vx mL hL; subst mL
  obtain ⟨rfl, hmEq⟩ := computes_add (world := W) (h := h)
    (computes_add (computes_add (computes_add (computes_var (n := "b0") rfl)
      (computes_mul (computes_lit 256) (computes_var (n := "b1") rfl)))
      (computes_mul (computes_lit 65536) (computes_var (n := "b2") rfl)))
      (computes_mul (computes_lit 16777216) (computes_var (n := "b3") rfl)))
    (computes_mul (computes_lit 4294967296) (computes_var (n := "b4") rfl)) vy mEq hR; subst mEq
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  obtain ⟨rs, hT, rfl⟩ := hRet.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4, by omega, ?_, rfl, rfl⟩
  have := Value.field.inj hEq; simpa [Nat.cast_add, Nat.cast_mul] using this

theorem horner8_eval_sound {acc chal : F} {xs : List F} (hx : xs.length = 8)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::horner8" [.field acc, .field chal, .tuple (xs.map Value.field)] h r h') :
    r = .field (xs.foldl (fun a x => a * chal + x) acc) ∧ h' = h := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hx
  have body := EvalFn.function_inv find_horner8 (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.horner8] at body
  have stepH : ∀ {locs : Environment F Nat} {accN nextN : String} {accV xV : F} {i : Nat}
      {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == accN) = some (accN, .field accV) →
      locs.find? (·.1 == "chal") = some ("chal", .field chal) →
      locs.find? (·.1 == "xs") = some ("xs", .tuple ([x0, x1, x2, x3, x4, x5, x6, x7].map Value.field)) →
      ([x0, x1, x2, x3, x4, x5, x6, x7])[i]? = some xV →
      EvalExpr W [] locs
        (.letValue (.bind nextN) (.binary .add (.binary .mul (.var accN) (.var "chal")) (.index (.var "xs") i)) rest) h res hh' →
      EvalExpr W [] ((nextN, .field (accV * chal + xV)) :: locs) rest h res hh' := by
    intro locs accN nextN accV xV i rest res hh' ha hc hxs hi hev
    obtain ⟨v, m, _, hE, hM, brest⟩ := hev.letValue_inv
    obtain ⟨rfl, hm⟩ := computes_add (computes_mul (computes_var ha) (computes_var hc)) (computes_idx_field hxs hi) v m hE
    subst m; rw [matchPattern_bind] at hM; cases hM; exact brest
  have body := stepH (accN := "acc") (nextN := "a0") (i := 0) rfl rfl rfl rfl body
  have body := stepH (accN := "a0") (nextN := "a1") (i := 1) rfl rfl rfl rfl body
  have body := stepH (accN := "a1") (nextN := "a2") (i := 2) rfl rfl rfl rfl body
  have body := stepH (accN := "a2") (nextN := "a3") (i := 3) rfl rfl rfl rfl body
  have body := stepH (accN := "a3") (nextN := "a4") (i := 4) rfl rfl rfl rfl body
  have body := stepH (accN := "a4") (nextN := "a5") (i := 5) rfl rfl rfl rfl body
  have body := stepH (accN := "a5") (nextN := "a6") (i := 6) rfl rfl rfl rfl body
  obtain ⟨rfl, rfl⟩ := computes_add (world := W) (h := h)
    (computes_mul (computes_var (n := "a6") rfl) (computes_var (n := "chal") rfl))
    (computes_idx_field (n := "xs") (i := 7) rfl rfl) r h' body
  exact ⟨rfl, rfl⟩

theorem horner4_eval_sound {acc chal : F} {xs : List F} (hx : xs.length = 4)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::horner4" [.field acc, .field chal, .tuple (xs.map Value.field)] h r h') :
    r = .field (xs.foldl (fun a x => a * chal + x) acc) ∧ h' = h := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩; all_goals simp at hx
  have body := EvalFn.function_inv find_horner4 (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.horner4] at body
  have stepH : ∀ {locs : Environment F Nat} {accN nextN : String} {accV xV : F} {i : Nat}
      {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == accN) = some (accN, .field accV) →
      locs.find? (·.1 == "chal") = some ("chal", .field chal) →
      locs.find? (·.1 == "xs") = some ("xs", .tuple ([x0, x1, x2, x3].map Value.field)) →
      ([x0, x1, x2, x3])[i]? = some xV →
      EvalExpr W [] locs
        (.letValue (.bind nextN) (.binary .add (.binary .mul (.var accN) (.var "chal")) (.index (.var "xs") i)) rest) h res hh' →
      EvalExpr W [] ((nextN, .field (accV * chal + xV)) :: locs) rest h res hh' := by
    intro locs accN nextN accV xV i rest res hh' ha hc hxs hi hev
    obtain ⟨v, m, _, hE, hM, brest⟩ := hev.letValue_inv
    obtain ⟨rfl, hm⟩ := computes_add (computes_mul (computes_var ha) (computes_var hc)) (computes_idx_field hxs hi) v m hE
    subst m; rw [matchPattern_bind] at hM; cases hM; exact brest
  have body := stepH (accN := "acc") (nextN := "a0") (i := 0) rfl rfl rfl rfl body
  have body := stepH (accN := "a0") (nextN := "a1") (i := 1) rfl rfl rfl rfl body
  have body := stepH (accN := "a1") (nextN := "a2") (i := 2) rfl rfl rfl rfl body
  obtain ⟨rfl, rfl⟩ := computes_add (world := W) (h := h)
    (computes_mul (computes_var (n := "a2") rfl) (computes_var (n := "chal") rfl))
    (computes_idx_field (n := "xs") (i := 3) rfl rfl) r h' body
  exact ⟨rfl, rfl⟩

private theorem dot8_s8_eval_sound {ws xs : List Nat} (hw : ws.length = 8) (hx : xs.length = 8)
    (hwB : ∀ a ∈ ws, a < 256) (hxB : ∀ b ∈ xs, b < 256)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::dot8_s8"
      [.tuple (ws.map fun (a : Nat) => .field (a : F)), .tuple (xs.map fun (b : Nat) => .field (b : F))] h r h') :
    r = .field (dotInt (ws.map decodeS8) (xs.map decodeS8) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_dot8_s8 (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.dot8_s8] at body
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hw
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hx
  have hDec : ∀ (nm : String) (ns : List Nat) (i : Nat) (a : Nat) (locs : Environment F Nat),
      a < 256 →
      locs.find? (·.1 == nm) = some (nm, .tuple ((ns.map fun (k : Nat) => (k : F)).map Value.field)) →
      ns[i]? = some a →
      ComputesAt W h locs (.call "ZkLlmPotEval::decode_s8" (some []) [.index (.var nm) i]) (decodeS8 a : F) := by
    intro nm ns i a locs ha hloc hi res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨va, _, mm', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hmm⟩ := hNa.nil_inv; subst mm
    have hi' : (ns.map fun (k : Nat) => (k : F))[i]? = some (a : F) := by
      rw [List.getElem?_map, hi]; rfl
    obtain ⟨rfl, hmm'⟩ := computes_idx_field (world := W) (h := h) hloc hi' va mm' hVa; subst mm'
    simp only [instanceName_plain_some] at hF
    obtain ⟨row, hLook, hVal, rfl⟩ := evalFn_map_lookup_inv decodeS8_not_fn hF
    obtain ⟨b, hb, hbEq, hbOut⟩ := lookup_decodeS8_inv hLook
    have heqN : a = b := natCast_inj (lt_trans ha (by decide)) (lt_trans hb (by decide)) (Value.field.inj hbEq)
    subst heqN; rw [hVal, hbOut]; exact ⟨rfl, rfl⟩
  have hmapW : ([w0, w1, w2, w3, w4, w5, w6, w7].map fun (a : Nat) => (Value.field (a : F) : SourceValue F)) =
      (([w0, w1, w2, w3, w4, w5, w6, w7].map fun (a : Nat) => (a : F)).map Value.field) := rfl
  have hmapX : ([x0, x1, x2, x3, x4, x5, x6, x7].map fun (a : Nat) => (Value.field (a : F) : SourceValue F)) =
      (([x0, x1, x2, x3, x4, x5, x6, x7].map fun (a : Nat) => (a : F)).map Value.field) := rfl
  rw [hmapW, hmapX] at body
  have term : ∀ {locs : Environment F Nat} (i a b : Nat), a < 256 → b < 256 →
      locs.find? (·.1 == "w") = some ("w", .tuple (([w0, w1, w2, w3, w4, w5, w6, w7].map fun (k : Nat) => (k : F)).map Value.field)) →
      locs.find? (·.1 == "x") = some ("x", .tuple (([x0, x1, x2, x3, x4, x5, x6, x7].map fun (k : Nat) => (k : F)).map Value.field)) →
      ([w0, w1, w2, w3, w4, w5, w6, w7])[i]? = some a →
      ([x0, x1, x2, x3, x4, x5, x6, x7])[i]? = some b →
      ComputesAt W h locs
        (.binary .mul (.call "ZkLlmPotEval::decode_s8" (some []) [.index (.var "w") i])
                      (.call "ZkLlmPotEval::decode_s8" (some []) [.index (.var "x") i]))
        ((decodeS8 a * decodeS8 b : Int) : F) := by
    intro locs i a b ha hb hwl hxl hwi hxi
    simpa [Int.cast_mul] using computes_mul (hDec "w" _ i a _ ha hwl hwi) (hDec "x" _ i b _ hb hxl hxi)
  obtain ⟨rfl, rfl⟩ :=
    (computes_add (computes_add (computes_add (computes_add (computes_add (computes_add (computes_add
      (term 0 w0 x0 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl)
      (term 1 w1 x1 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl))
      (term 2 w2 x2 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl))
      (term 3 w3 x3 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl))
      (term 4 w4 x4 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl))
      (term 5 w5 x5 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl))
      (term 6 w6 x6 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl))
      (term 7 w7 x7 (hwB _ (by simp)) (hxB _ (by simp)) rfl rfl rfl rfl)) r h' body
  refine ⟨?_, rfl⟩
  congr 1; simp only [dotInt, List.map_cons, List.map_nil, Int.cast_add, add_zero, add_assoc]

private theorem energy8_s8_eval_sound {ws : List Nat} (hw : ws.length = 8)
    (hwB : ∀ a ∈ ws, a < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::energy8_s8" [.tuple (ws.map fun (a : Nat) => .field (a : F))] h r h') :
    r = .field (sumSqInt (ws.map decodeS8) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_energy8_s8 (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.energy8_s8] at body
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hw
  have hmapW : ([w0, w1, w2, w3, w4, w5, w6, w7].map fun (a : Nat) => (Value.field (a : F) : SourceValue F)) =
      (([w0, w1, w2, w3, w4, w5, w6, w7].map fun (a : Nat) => (a : F)).map Value.field) := rfl
  rw [hmapW] at body
  have stepD : ∀ {locs : Environment F Nat} {nm : String} {i a : Nat} {rest : Generic.Expr F}
      {res : SourceValue F} {hh' : Heap F},
      a < 256 →
      locs.find? (·.1 == "w") = some ("w", .tuple (([w0, w1, w2, w3, w4, w5, w6, w7].map fun (k : Nat) => (k : F)).map Value.field)) →
      ([w0, w1, w2, w3, w4, w5, w6, w7])[i]? = some a →
      EvalExpr W [] locs (.letValue (.bind nm) (.call "ZkLlmPotEval::decode_s8" (some []) [.index (.var "w") i]) rest) h res hh' →
      EvalExpr W [] ((nm, .field (decodeS8 a : F)) :: locs) rest h res hh' := by
    intro locs nm i a rest res hh' ha hloc hi hev
    obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨va, _, m'', rfl, hVa, hNa⟩ := hA.cons_inv
    obtain ⟨rfl, hm'⟩ := hNa.nil_inv; subst m'
    have hi' : ([w0, w1, w2, w3, w4, w5, w6, w7].map fun (k : Nat) => (k : F))[i]? = some (a : F) := by
      rw [List.getElem?_map, hi]; rfl
    obtain ⟨rfl, hm''⟩ := computes_idx_field (world := W) (h := h) hloc hi' va m'' hVa; subst m''
    simp only [instanceName_plain_some] at hF
    obtain ⟨row, hLook, hVal, hm⟩ := evalFn_map_lookup_inv decodeS8_not_fn hF; subst m
    obtain ⟨b, hb, hbEq, hbOut⟩ := lookup_decodeS8_inv hLook
    have heqN : a = b := natCast_inj (lt_trans ha (by decide)) (lt_trans hb (by decide)) (Value.field.inj hbEq)
    subst heqN; rw [hVal, hbOut, matchPattern_bind] at hM; cases hM; exact brest
  have body := stepD (nm := "d0") (i := 0) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d1") (i := 1) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d2") (i := 2) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d3") (i := 3) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d4") (i := 4) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d5") (i := 5) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d6") (i := 6) (hwB _ (by simp)) rfl rfl body
  have body := stepD (nm := "d7") (i := 7) (hwB _ (by simp)) rfl rfl body
  have sq : ∀ {locs : Environment F Nat} (nm : String) (z : Int),
      locs.find? (·.1 == nm) = some (nm, .field (z : F)) →
      ComputesAt W h locs (.binary .mul (.var nm) (.var nm)) ((z * z : Int) : F) := fun nm z hloc => by
    simpa [Int.cast_mul] using computes_mul (computes_var hloc) (computes_var hloc)
  obtain ⟨rfl, rfl⟩ :=
    (computes_add (computes_add (computes_add (computes_add (computes_add (computes_add (computes_add
      (sq "d0" _ rfl) (sq "d1" _ rfl)) (sq "d2" _ rfl)) (sq "d3" _ rfl))
      (sq "d4" _ rfl)) (sq "d5" _ rfl)) (sq "d6" _ rfl)) (sq "d7" _ rfl)) r h' body
  refine ⟨?_, rfl⟩
  congr 1; simp only [sumSqInt, List.map_cons, List.map_nil, Int.cast_add, add_zero, add_assoc]

/-- Exact `EvalFn` soundness of `ZkLlmPotEval::eval_sample`:
enforces `y ∈ {0, 1, 2, 3}`, `claimedCorrect ∈ {0, 1}`, exact integer squared loss `sampleSqLoss`,
and whenever `claimedCorrect = 1`, PROVES `sampleIsStrictTop1 logits y`! -/
theorem eval_sample_eval_sound
    {w0 w1 w2 w3 x : List Nat} {b : List Nat} {y : Nat} {cF : F}
    (hw0 : w0.length = 8) (hw1 : w1.length = 8) (hw2 : w2.length = 8) (hw3 : w3.length = 8)
    (hx : x.length = 8) (hb : b.length = 4)
    (hw0B : ∀ a ∈ w0, a < 256) (hw1B : ∀ a ∈ w1, a < 256)
    (hw2B : ∀ a ∈ w2, a < 256) (hw3B : ∀ a ∈ w3, a < 256)
    (hxB : ∀ a ∈ x, a < 256) (hbB : ∀ a ∈ b, a < 256) (hy4 : y < 4)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::eval_sample"
      [.tuple (w0.map fun (a : Nat) => .field (a : F)), .tuple (w1.map fun (a : Nat) => .field (a : F)),
       .tuple (w2.map fun (a : Nat) => .field (a : F)), .tuple (w3.map fun (a : Nat) => .field (a : F)),
       .tuple (b.map fun (a : Nat) => .field (a : F)), .tuple (x.map fun (a : Nat) => .field (a : F)),
       .field (y : F), .field cF] h r h') :
    let logits := sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
      (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0))
      (x.map decodeS8)
    (cF = 0 ∨ cF = 1) ∧
    (cF = 1 → sampleIsStrictTop1 logits y) ∧
    r = .tuple [.field (sampleSqLoss logits y : F), .field cF] ∧ h' = h ∧
    0 ≤ sampleSqLoss logits y ∧ sampleSqLoss logits y ≤ 71000000000 := by
  have body := EvalFn.function_inv find_eval_sample (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.eval_sample] at body
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩; all_goals simp at hb
  -- Step 1: claimed_correct boolean
  obtain ⟨_, m0, _, hChk0, hM0, body⟩ := body.letValue_inv
  obtain ⟨vx0, mL0, vy0, hL0, hR0, hEq0, _⟩ := evalExpr_assertEq_inv hChk0
  obtain ⟨rfl, hmL0⟩ := computes_mul (world := W) (h := h)
    (computes_var (n := "claimed_correct") rfl)
    (computes_sub (computes_var (n := "claimed_correct") rfl) (computes_lit 1)) vx0 mL0 hL0; subst mL0
  obtain ⟨rfl, hm0⟩ := hR0.literal_inv; subst m0
  have hcBool := bool_of_mul_sub_one (Value.field.inj hEq0)
  rw [matchPattern_wildcard] at hM0; cases hM0; simp only [List.nil_append] at body
  -- Step 2: compute l0..l3
  have stepLogit : ∀ {locs : Environment F Nat} {lN wN : String} {wi : List Nat} {j bj : Nat}
      {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      wi.length = 8 → (∀ a ∈ wi, a < 256) → bj < 256 →
      locs.find? (·.1 == wN) = some (wN, .tuple (wi.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "x") = some ("x", .tuple (x.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "b") = some ("b", .tuple ([b0, b1, b2, b3].map fun (a : Nat) => .field (a : F))) →
      ([b0, b1, b2, b3])[j]? = some bj →
      EvalExpr W [] locs
        (.letValue (.bind lN)
          (.binary .add (.call "ZkLlmPotEval::decode_s8" (some []) [.index (.var "b") j])
                        (.call "ZkLlmPotEval::dot8_s8" (some []) [.var wN, .var "x"])) rest) h res hh' →
      EvalExpr W [] ((lN, .field ((decodeS8 bj + dotInt (wi.map decodeS8) (x.map decodeS8) : Int) : F)) :: locs)
        rest h res hh' := by
    intro locs lN wN wi j bj rest res hh' hwi hwib hbj hwloc hxloc hbloc hjb hev
    obtain ⟨v, m, _, hE, hM, brest⟩ := hev.letValue_inv
    have hBDec : ComputesAt W h locs (.call "ZkLlmPotEval::decode_s8" (some []) [.index (.var "b") j]) (decodeS8 bj : F) := by
      intro dres dhh dhev
      obtain ⟨dvs, dm, dA, dF⟩ := dhev.call_inv
      obtain ⟨dva, _, dm', rfl, dVa, dNa⟩ := dA.cons_inv
      obtain ⟨rfl, hdm⟩ := dNa.nil_inv; subst dm
      obtain ⟨inp, dv, dp⟩ := evalExpr_index_inv dVa
      obtain ⟨dhl, hdm'⟩ := dv.var_inv; subst dm'; rw [hbloc] at dhl; cases dhl
      simp only [projectValue, List.getElem?_map, hjb, Option.map_some, pure, Except.pure,
        Except.ok.injEq] at dp; cases dp
      simp only [instanceName_plain_some] at dF
      obtain ⟨row, hLook, hVal, rfl⟩ := evalFn_map_lookup_inv decodeS8_not_fn dF
      obtain ⟨bn, hbn, hbEq, hbOut⟩ := lookup_decodeS8_inv hLook
      have heqN : bj = bn := natCast_inj (lt_trans hbj (by decide)) (lt_trans hbn (by decide)) (Value.field.inj hbEq)
      subst heqN; rw [hVal, hbOut]; exact ⟨rfl, rfl⟩
    have hDotC : ComputesAt W h locs (.call "ZkLlmPotEval::dot8_s8" (some []) [.var wN, .var "x"])
        (dotInt (wi.map decodeS8) (x.map decodeS8) : F) := by
      intro dres dhh dhev
      obtain ⟨dvs, dm, dA, dF⟩ := dhev.call_inv
      obtain ⟨dv0, _, dma, rfl, dV0, dA1⟩ := dA.cons_inv
      obtain ⟨hl0, hdma⟩ := dV0.var_inv; subst dma; rw [hwloc] at hl0; cases hl0
      obtain ⟨dv1, _, dmb, rfl, dV1, dN⟩ := dA1.cons_inv
      obtain ⟨hl1, hdmb⟩ := dV1.var_inv; subst dmb; rw [hxloc] at hl1; cases hl1
      obtain ⟨rfl, hdm⟩ := dN.nil_inv; subst dm; simp only [instanceName_plain_some] at dF
      exact dot8_s8_eval_sound hwi hx hwib hxB dF
    have hAddC := computes_add hBDec hDotC
    obtain ⟨rfl, hm⟩ := hAddC v m hE; subst m
    rw [← Int.cast_add, matchPattern_bind] at hM; cases hM; exact brest
  have body := stepLogit (lN := "l0") (wN := "w0") (j := 0) hw0 hw0B (hbB _ (by simp)) rfl rfl rfl rfl body
  have body := stepLogit (lN := "l1") (wN := "w1") (j := 1) hw1 hw1B (hbB _ (by simp)) rfl rfl rfl rfl body
  have body := stepLogit (lN := "l2") (wN := "w2") (j := 2) hw2 hw2B (hbB _ (by simp)) rfl rfl rfl rfl body
  have body := stepLogit (lN := "l3") (wN := "w3") (j := 3) hw3 hw3B (hbB _ (by simp)) rfl rfl rfl rfl body
  set z0 : Int := decodeS8 b0 + dotInt (w0.map decodeS8) (x.map decodeS8)
  set z1 : Int := decodeS8 b1 + dotInt (w1.map decodeS8) (x.map decodeS8)
  set z2 : Int := decodeS8 b2 + dotInt (w2.map decodeS8) (x.map decodeS8)
  set z3 : Int := decodeS8 b3 + dotInt (w3.map decodeS8) (x.map decodeS8)
  have hS8MapB : ∀ (ns : List Nat), (∀ a ∈ ns, a < 256) → ∀ v ∈ ns.map decodeS8, -128 ≤ v ∧ v ≤ 127 := by
    intro ns hns v hv; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv; exact decodeS8_bounds (hns a ha)
  have hz0B := sample_logit_bound (by simp [hw0]) (by simp [hx]) (hS8MapB w0 hw0B) (hS8MapB x hxB) (decodeS8_bounds (hbB b0 (by simp)))
  have hz1B := sample_logit_bound (by simp [hw1]) (by simp [hx]) (hS8MapB w1 hw1B) (hS8MapB x hxB) (decodeS8_bounds (hbB b1 (by simp)))
  have hz2B := sample_logit_bound (by simp [hw2]) (by simp [hx]) (hS8MapB w2 hw2B) (hS8MapB x hxB) (decodeS8_bounds (hbB b2 (by simp)))
  have hz3B := sample_logit_bound (by simp [hw3]) (by simp [hx]) (hS8MapB w3 hw3B) (hS8MapB x hxB) (decodeS8_bounds (hbB b3 (by simp)))
  -- Step 3: match y => [t0, t1, t2, t3, tgt_logit]
  obtain ⟨vMatch, mM, _, hMatch, hMM, body⟩ := body.letValue_inv
  obtain ⟨sv, mS, _, bExpr, hScrut, hSel, hBr⟩ := hMatch.matchValue_inv
  obtain ⟨rfl, hmS⟩ := computes_var (world := W) (h := h) (n := "y") rfl sv mS hScrut; subst mS
  set t0Z : Int := if 0 = y then 1 else 0
  set t1Z : Int := if 1 = y then 1 else 0
  set t2Z : Int := if 2 = y then 1 else 0
  set t3Z : Int := if 3 = y then 1 else 0
  set tgtZ : Int := [z0, z1, z2, z3].getD y 0
  have hMatchOut : vMatch = .tuple [.field (t0Z : F), .field (t1Z : F), .field (t2Z : F), .field (t3Z : F), .field (tgtZ : F)] ∧ mM = h := by
    rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [SourceSemantics.selectArm, W, source, Generic.Source.world, Generic.sourceWorld,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, Nat.cast_zero,
        ↓reduceIte, bind, Except.bind, pure, Except.pure] at hSel
      cases hSel; simp only [List.nil_append] at hBr
      obtain ⟨rs, hA, rfl⟩ := hBr.array_inv
      obtain ⟨_, _, m1, rfl, e1, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm1⟩ := e1.literal_inv; subst m1
      obtain ⟨_, _, m2, rfl, e2, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm2⟩ := e2.literal_inv; subst m2
      obtain ⟨_, _, m3, rfl, e3, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm3⟩ := e3.literal_inv; subst m3
      obtain ⟨_, _, m4, rfl, e4, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm4⟩ := e4.literal_inv; subst m4
      obtain ⟨_, _, m5, rfl, e5, hA⟩ := hA.cons_inv
      obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) (n := "l0") rfl _ m5 e5; subst m5
      obtain ⟨rfl, rfl⟩ := hA.nil_inv; simp [t0Z, t1Z, t2Z, t3Z, tgtZ]
    · simp only [SourceSemantics.selectArm, W, source, Generic.Source.world, Generic.sourceWorld,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, Nat.cast_one,
        ↓reduceIte, bind, Except.bind, pure, Except.pure] at hSel
      cases hSel; simp only [List.nil_append] at hBr
      obtain ⟨rs, hA, rfl⟩ := hBr.array_inv
      obtain ⟨_, _, m1, rfl, e1, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm1⟩ := e1.literal_inv; subst m1
      obtain ⟨_, _, m2, rfl, e2, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm2⟩ := e2.literal_inv; subst m2
      obtain ⟨_, _, m3, rfl, e3, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm3⟩ := e3.literal_inv; subst m3
      obtain ⟨_, _, m4, rfl, e4, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm4⟩ := e4.literal_inv; subst m4
      obtain ⟨_, _, m5, rfl, e5, hA⟩ := hA.cons_inv
      obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) (n := "l1") rfl _ m5 e5; subst m5
      obtain ⟨rfl, rfl⟩ := hA.nil_inv; simp [t0Z, t1Z, t2Z, t3Z, tgtZ]
    · simp only [SourceSemantics.selectArm, W, source, Generic.Source.world, Generic.sourceWorld,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, Nat.cast_ofNat,
        ↓reduceIte, bind, Except.bind, pure, Except.pure] at hSel
      cases hSel; simp only [List.nil_append] at hBr
      obtain ⟨rs, hA, rfl⟩ := hBr.array_inv
      obtain ⟨_, _, m1, rfl, e1, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm1⟩ := e1.literal_inv; subst m1
      obtain ⟨_, _, m2, rfl, e2, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm2⟩ := e2.literal_inv; subst m2
      obtain ⟨_, _, m3, rfl, e3, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm3⟩ := e3.literal_inv; subst m3
      obtain ⟨_, _, m4, rfl, e4, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm4⟩ := e4.literal_inv; subst m4
      obtain ⟨_, _, m5, rfl, e5, hA⟩ := hA.cons_inv
      obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) (n := "l2") rfl _ m5 e5; subst m5
      obtain ⟨rfl, rfl⟩ := hA.nil_inv; simp [t0Z, t1Z, t2Z, t3Z, tgtZ]
    · simp only [SourceSemantics.selectArm, W, source, Generic.Source.world, Generic.sourceWorld,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, Nat.cast_ofNat,
        ↓reduceIte, bind, Except.bind, pure, Except.pure] at hSel
      cases hSel; simp only [List.nil_append] at hBr
      obtain ⟨rs, hA, rfl⟩ := hBr.array_inv
      obtain ⟨_, _, m1, rfl, e1, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm1⟩ := e1.literal_inv; subst m1
      obtain ⟨_, _, m2, rfl, e2, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm2⟩ := e2.literal_inv; subst m2
      obtain ⟨_, _, m3, rfl, e3, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm3⟩ := e3.literal_inv; subst m3
      obtain ⟨_, _, m4, rfl, e4, hA⟩ := hA.cons_inv; obtain ⟨rfl, hm4⟩ := e4.literal_inv; subst m4
      obtain ⟨_, _, m5, rfl, e5, hA⟩ := hA.cons_inv
      obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) (n := "l3") rfl _ m5 e5; subst m5
      obtain ⟨rfl, rfl⟩ := hA.nil_inv; simp [t0Z, t1Z, t2Z, t3Z, tgtZ]
  obtain ⟨rfl, hmM⟩ := hMatchOut; subst mM
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hMM
  cases hMM; simp only [List.cons_append, List.nil_append] at body
  -- Step 4: d0..d3 and loss
  have stepD : ∀ {locs : Environment F Nat} {dN lN tN : String} {zL zT : Int} {rest : Generic.Expr F}
      {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == lN) = some (lN, .field (zL : F)) →
      locs.find? (·.1 == tN) = some (tN, .field (zT : F)) →
      EvalExpr W [] locs
        (.letValue (.bind dN) (.binary .sub (.var lN) (.binary .mul (.literal 1024) (.var tN))) rest) h res hh' →
      EvalExpr W [] ((dN, .field ((zL - 1024 * zT : Int) : F)) :: locs) rest h res hh' := by
    intro locs dN lN tN zL zT rest res hh' hl ht hev
    obtain ⟨v, m, _, hE, hM, brest⟩ := hev.letValue_inv
    obtain ⟨rfl, hm⟩ := computes_sub (computes_var hl) (computes_mul (computes_lit 1024) (computes_var ht)) v m hE
    subst m; rw [show (zL : F) - 1024 * (zT : F) = ((zL - 1024 * zT : Int) : F) by push_cast; rfl,
      matchPattern_bind] at hM; cases hM; exact brest
  have body := stepD (dN := "d0") (lN := "l0") (tN := "t0") rfl rfl body
  have body := stepD (dN := "d1") (lN := "l1") (tN := "t1") rfl rfl body
  have body := stepD (dN := "d2") (lN := "l2") (tN := "t2") rfl rfl body
  have body := stepD (dN := "d3") (lN := "l3") (tN := "t3") rfl rfl body
  obtain ⟨vLoss, mL, _, hLoss, hML, body⟩ := body.letValue_inv
  have sq : ∀ {locs : Environment F Nat} (nm : String) (z : Int),
      locs.find? (·.1 == nm) = some (nm, .field (z : F)) →
      ComputesAt W h locs (.binary .mul (.var nm) (.var nm)) ((z * z : Int) : F) := fun nm z hloc => by
    simpa [Int.cast_mul] using computes_mul (computes_var hloc) (computes_var hloc)
  obtain ⟨rfl, hmL⟩ := (computes_add (computes_add (computes_add
    (sq "d0" _ rfl) (sq "d1" _ rfl)) (sq "d2" _ rfl)) (sq "d3" _ rfl)) vLoss mL hLoss; subst mL
  rw [matchPattern_bind] at hML; cases hML; simp only [List.cons_append, List.nil_append] at body
  -- Step 5: match claimed_correct
  obtain ⟨_, mC, _, hMC, hMMC, body⟩ := body.letValue_inv
  obtain ⟨svc, mSc, _, bExprC, hScrutC, hSelC, hBrC⟩ := hMC.matchValue_inv
  obtain ⟨rfl, hmSc⟩ := computes_var (world := W) (h := h) (n := "claimed_correct") rfl svc mSc hScrutC; subst mSc
  have hTop1 : (cF = 1 → sampleIsStrictTop1 [z0, z1, z2, z3] y) ∧ mC = h := by
    rcases hcBool with rfl | rfl
    · simp only [SourceSemantics.selectArm, source, Generic.Source.world, Generic.sourceWorld,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, ↓reduceIte,
        bind, Except.bind, pure, Except.pure] at hSelC
      cases hSelC; simp only [List.nil_append] at hBrC
      obtain ⟨_, rfl⟩ := hBrC.literal_inv
      exact ⟨fun h01 => False.elim ((by decide : (0 : F) ≠ 1) h01), rfl⟩
    · simp only [SourceSemantics.selectArm, source, Generic.Source.world, Generic.sourceWorld,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        bind, Except.bind, pure, Except.pure] at hSelC
      cases hSelC; simp only [List.nil_append] at hBrC
      have stepChk : ∀ {locs : Environment F Nat} {tN lN : String} {zT zL : Int} {rest : Generic.Expr F}
          {res : SourceValue F} {hh' : Heap F},
          -131200 ≤ zL → zL ≤ 131200 → -131200 ≤ tgtZ → tgtZ ≤ 131200 → (zT = 0 ∨ zT = 1) →
          locs.find? (·.1 == tN) = some (tN, .field (zT : F)) →
          locs.find? (·.1 == "tgt_logit") = some ("tgt_logit", .field (tgtZ : F)) →
          locs.find? (·.1 == lN) = some (lN, .field (zL : F)) →
          EvalExpr W [] locs
            (.letValue .wildcard (.call "ZkLlmPotEval::check_u24" (some [])
              [.binary .mul (.binary .sub (.literal 1) (.var tN))
                            (.binary .sub (.binary .sub (.var "tgt_logit") (.var lN)) (.literal 1))]) rest) h res hh' →
          (zT = 0 → tgtZ ≥ zL + 1) ∧ EvalExpr W [] locs rest h res hh' := by
        intro locs tN lN zT zL rest res hh' hl1 hl2 ht1 ht2 hztB htl htg hll hev
        obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
        obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
        obtain ⟨va, _, m'', rfl, hVa, hN⟩ := hA.cons_inv
        obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
        obtain ⟨rfl, hm''⟩ :=
          (computes_mul (world := W) (h := h)
            (computes_sub (computes_lit 1) (computes_var htl))
            (computes_sub (computes_sub (computes_var htg) (computes_var hll)) (computes_lit 1)))
          va m'' hVa
        subst m''
        simp only [instanceName_plain_some] at hF
        obtain ⟨nU, hnLt, hnEq, _, hm⟩ := check_u24_eval_sound hF; subst m
        rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
        refine ⟨fun hz0 => ?_, brest⟩
        subst hz0
        have hZ : tgtZ - zL - 1 = (nU : Int) := by
          apply intCast_inj (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
            (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
          simpa [Int.cast_sub, Int.cast_one, Int.cast_natCast] using hnEq
        omega
      have htgtB : -131200 ≤ tgtZ ∧ tgtZ ≤ 131200 := by
        dsimp only [tgtZ]
        rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl | rfl | rfl | rfl
        · exact hz0B
        · exact hz1B
        · exact hz2B
        · exact hz3B
      obtain ⟨hdom0, hBrC⟩ := stepChk (tN := "t0") (lN := "l0") hz0B.1 hz0B.2 htgtB.1 htgtB.2 (by unfold t0Z; split <;> simp) rfl rfl rfl hBrC
      obtain ⟨hdom1, hBrC⟩ := stepChk (tN := "t1") (lN := "l1") hz1B.1 hz1B.2 htgtB.1 htgtB.2 (by unfold t1Z; split <;> simp) rfl rfl rfl hBrC
      obtain ⟨hdom2, hBrC⟩ := stepChk (tN := "t2") (lN := "l2") hz2B.1 hz2B.2 htgtB.1 htgtB.2 (by unfold t2Z; split <;> simp) rfl rfl rfl hBrC
      obtain ⟨hdom3, hBrC⟩ := stepChk (tN := "t3") (lN := "l3") hz3B.1 hz3B.2 htgtB.1 htgtB.2 (by unfold t3Z; split <;> simp) rfl rfl rfl hBrC
      obtain ⟨_, rfl⟩ := hBrC.literal_inv
      refine ⟨fun _ => ⟨hy4, fun c hc4 hcne => ?_⟩, rfl⟩
      match c with
      | 0 => exact hdom0 (by unfold t0Z; simp [hcne])
      | 1 => exact hdom1 (by unfold t1Z; simp [hcne])
      | 2 => exact hdom2 (by unfold t2Z; simp [hcne])
      | 3 => exact hdom3 (by unfold t3Z; simp [hcne])
      | n + 4 => omega
  obtain ⟨hTop1Imp, hmC⟩ := hTop1; subst mC
  rw [matchPattern_wildcard] at hMMC; cases hMMC; simp only [List.nil_append] at body
  -- Return [loss, claimed_correct]
  obtain ⟨rs, hArr, rfl⟩ := body.array_inv
  obtain ⟨r0, rs1, m1, rfl, hR0, hRs1⟩ := hArr.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_var (world := W) (h := h) (n := "loss") rfl r0 m1 hR0; subst m1
  obtain ⟨r1, rs2, m2, rfl, hR1, hRs2⟩ := hRs1.cons_inv
  obtain ⟨rfl, hm2⟩ := computes_var (world := W) (h := h) (n := "claimed_correct") rfl r1 m2 hR1; subst m2
  obtain ⟨rfl, rfl⟩ := hRs2.nil_inv
  have hLossEq : sampleSqLoss [z0, z1, z2, z3] y =
      (z0 - 1024 * t0Z) * (z0 - 1024 * t0Z) + (z1 - 1024 * t1Z) * (z1 - 1024 * t1Z) +
      (z2 - 1024 * t2Z) * (z2 - 1024 * t2Z) + (z3 - 1024 * t3Z) * (z3 - 1024 * t3Z) := by
    unfold sampleSqLoss TARGET_SCALE t0Z t1Z t2Z t3Z
    match y with | 0 | 1 | 2 | 3 => simp | n + 4 => omega
  have hSqBnd : ∀ (z t : Int), -131200 ≤ z → z ≤ 131200 → (t = 0 ∨ t = 1) →
      0 ≤ (z - 1024 * t) * (z - 1024 * t) ∧ (z - 1024 * t) * (z - 1024 * t) ≤ 17750000000 := by
    intro z t hz1 hz2 ht
    have hd : -133000 ≤ z - 1024 * t ∧ z - 1024 * t ≤ 133000 := by rcases ht with rfl | rfl <;> omega
    have hnn : 0 ≤ (z - 1024 * t) * (z - 1024 * t) := by
      by_cases h0 : 0 ≤ z - 1024 * t
      · exact Int.mul_nonneg h0 h0
      · have := Int.mul_nonneg (show 0 ≤ -(z - 1024 * t) by omega) (show 0 ≤ -(z - 1024 * t) by omega)
        rwa [Int.neg_mul_neg] at this
    have hhi : (z - 1024 * t) * (z - 1024 * t) ≤ 17750000000 := by
      have habs : ∀ u : Int, -133000 ≤ u → u ≤ 133000 → u * u ≤ 133000 * 133000 := by
        intro u hu1 hu2
        by_cases h0 : 0 ≤ u
        · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hu2 h0) (Int.mul_le_mul_of_nonneg_left hu2 (by omega))
        · have hneg : 0 ≤ -u ∧ -u ≤ 133000 := by omega
          have := Int.le_trans (Int.mul_le_mul_of_nonneg_right hneg.2 hneg.1) (Int.mul_le_mul_of_nonneg_left hneg.2 (by omega))
          rwa [Int.neg_mul_neg] at this
      have := habs (z - 1024 * t) hd.1 hd.2; omega
    exact ⟨hnn, hhi⟩
  have hB0 := hSqBnd z0 t0Z hz0B.1 hz0B.2 (by unfold t0Z; split <;> simp)
  have hB1 := hSqBnd z1 t1Z hz1B.1 hz1B.2 (by unfold t1Z; split <;> simp)
  have hB2 := hSqBnd z2 t2Z hz2B.1 hz2B.2 (by unfold t2Z; split <;> simp)
  have hB3 := hSqBnd z3 t3Z hz3B.1 hz3B.2 (by unfold t3Z; split <;> simp)
  have hLogitsEq : sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
      (decodeS8 ([b0, b1, b2, b3].getD 0 0)) (decodeS8 ([b0, b1, b2, b3].getD 1 0))
      (decodeS8 ([b0, b1, b2, b3].getD 2 0)) (decodeS8 ([b0, b1, b2, b3].getD 3 0)) (x.map decodeS8) =
      [z0, z1, z2, z3] := rfl
  refine ⟨hcBool, hTop1Imp, ?_, rfl, by rw [hLogitsEq, hLossEq]; omega, by rw [hLogitsEq, hLossEq]; omega⟩
  rw [hLogitsEq, hLossEq]
  simp only [Int.cast_add]

/-- **Headline `zkLLMPoT` Theorem (`zkllmpot_accept_implies_bound_eval_threshold`):**
Any accepting `ZkLlmPotEval::verify_zkllmpot_eval` trace proves:
1. Private weights `(w0..w3, b)` open to public model commitment `c_w` under `chal_w`,
2. Held-out challenge prompts & labels `(x0..x3, ys)` open to auditor digest `h_eval` under `chal_p`,
3. Weight energy `∑ W^2 ≥ minWeightEnergy` (anti-hollow floor),
4. Exact squared-error loss across all 4 held-out prompts satisfies `totalLoss ≤ maxTotalLoss`, AND
5. At least `minCorrect` held-out prompts satisfy strict top-1 dominance `sampleIsStrictTop1`! -/
theorem zkllmpot_accept_implies_bound_eval_threshold
    {cW chalW hEval chalP : F} {maxLoss minCorrect minEnergy : Nat}
    {w0 w1 w2 w3 x0 x1 x2 x3 : List Nat} {b ys : List Nat} {c0 c1 c2 c3 : F}
    (hw0 : w0.length = 8) (hw1 : w1.length = 8) (hw2 : w2.length = 8) (hw3 : w3.length = 8)
    (hx0 : x0.length = 8) (hx1 : x1.length = 8) (hx2 : x2.length = 8) (hx3 : x3.length = 8)
    (hb : b.length = 4) (hys : ys.length = 4)
    (hw0B : ∀ a ∈ w0, a < 256) (hw1B : ∀ a ∈ w1, a < 256)
    (hw2B : ∀ a ∈ w2, a < 256) (hw3B : ∀ a ∈ w3, a < 256)
    (hx0B : ∀ a ∈ x0, a < 256) (hx1B : ∀ a ∈ x1, a < 256)
    (hx2B : ∀ a ∈ x2, a < 256) (hx3B : ∀ a ∈ x3, a < 256)
    (hbB : ∀ a ∈ b, a < 256) (hysB : ∀ y ∈ ys, y < 4)
    (hMaxLossLt : maxLoss < 1099511627776) (hMinCorrLt : minCorrect < 256) (hMinEnLt : minEnergy < 16777216)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ZkLlmPotEval::verify_zkllmpot_eval"
      [.field cW, .field chalW, .field hEval, .field chalP,
       .field (maxLoss : F), .field (minCorrect : F), .field (minEnergy : F),
       .tuple (w0.map fun (a : Nat) => .field (a : F)), .tuple (w1.map fun (a : Nat) => .field (a : F)),
       .tuple (w2.map fun (a : Nat) => .field (a : F)), .tuple (w3.map fun (a : Nat) => .field (a : F)),
       .tuple (b.map fun (a : Nat) => .field (a : F)),
       .tuple (x0.map fun (a : Nat) => .field (a : F)), .tuple (x1.map fun (a : Nat) => .field (a : F)),
       .tuple (x2.map fun (a : Nat) => .field (a : F)), .tuple (x3.map fun (a : Nat) => .field (a : F)),
       .tuple (ys.map fun (a : Nat) => .field (a : F)),
       .tuple [.field c0, .field c1, .field c2, .field c3]] h r h') :
    let wF := (w0 ++ w1 ++ w2 ++ w3 ++ b).map fun (a : Nat) => (a : F)
    let pF := (x0 ++ x1 ++ x2 ++ x3 ++ ys).map fun (a : Nat) => (a : F)
    let energy := sumSqInt (w0.map decodeS8) + sumSqInt (w1.map decodeS8) +
                  sumSqInt (w2.map decodeS8) + sumSqInt (w3.map decodeS8)
    let l0 := sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
                (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x0.map decodeS8)
    let l1 := sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
                (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x1.map decodeS8)
    let l2 := sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
                (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x2.map decodeS8)
    let l3 := sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
                (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x3.map decodeS8)
    let totLoss := sampleSqLoss l0 (ys.getD 0 0) + sampleSqLoss l1 (ys.getD 1 0) +
                   sampleSqLoss l2 (ys.getD 2 0) + sampleSqLoss l3 (ys.getD 3 0)
    polyHorner chalW wF = cW ∧
    polyHorner chalP pF = hEval ∧
    energy ≥ (minEnergy : Int) ∧
    totLoss ≤ (maxLoss : Int) ∧
    ((c0 = 1 → sampleIsStrictTop1 l0 (ys.getD 0 0)) ∧
     (c1 = 1 → sampleIsStrictTop1 l1 (ys.getD 1 0)) ∧
     (c2 = 1 → sampleIsStrictTop1 l2 (ys.getD 2 0)) ∧
     (c3 = 1 → sampleIsStrictTop1 l3 (ys.getD 3 0))) ∧
    ((if c0 = 1 then 1 else 0) + (if c1 = 1 then 1 else 0) +
     (if c2 = 1 then 1 else 0) + (if c3 = 1 then 1 else 0) ≥ minCorrect) ∧
    r = .field 1 ∧ h' = h := by
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩⟩; all_goals simp at hys
  have body := EvalFn.function_inv find_verify_zkllmpot_eval (by decide +kernel) ev
  dsimp only [Emitted.ZkLlmPotEval.verify_zkllmpot_eval] at body
  -- Helper: invert horner8 / horner4 calls
  have stepH8 : ∀ {locs : Environment F Nat} {nextN chalN arrN : String} {accV chalV : F}
      {ns : List Nat} {accExpr : Generic.Expr F} {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      ns.length = 8 →
      ComputesAt W h locs accExpr accV →
      locs.find? (·.1 == chalN) = some (chalN, .field chalV) →
      locs.find? (·.1 == arrN) = some (arrN, .tuple (ns.map fun (a : Nat) => .field (a : F))) →
      EvalExpr W [] locs (.letValue (.bind nextN)
        (.call "ZkLlmPotEval::horner8" (some []) [accExpr, .var chalN, .var arrN]) rest) h res hh' →
      EvalExpr W [] ((nextN, .field ((ns.map fun (a : Nat) => (a : F)).foldl (fun a x => a * chalV + x) accV)) :: locs) rest h res hh' := by
    intro locs nextN chalN arrN accV chalV ns accExpr rest res hh' hlen hacc hch harr hev
    obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨v0, _, ma, rfl, hV0, hA1⟩ := hA.cons_inv
    obtain ⟨rfl, hma⟩ := hacc v0 ma hV0; subst ma
    obtain ⟨v1, _, mb, rfl, hV1, hA2⟩ := hA1.cons_inv
    obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) hch v1 mb hV1; subst mb
    obtain ⟨v2, _, mc, rfl, hV2, hN⟩ := hA2.cons_inv
    obtain ⟨hl2, hmc⟩ := hV2.var_inv; subst mc; rw [harr] at hl2; cases hl2
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
    have hmap : (ns.map fun (a : Nat) => (Value.field (a : F) : SourceValue F)) = (ns.map fun (a : Nat) => (a : F)).map Value.field := by
      simp [List.map_map]
    rw [hmap] at hF
    obtain ⟨rfl, hm⟩ := horner8_eval_sound (by simp [hlen]) hF; subst m
    rw [matchPattern_bind] at hM; cases hM; exact brest
  have stepH4 : ∀ {locs : Environment F Nat} {nextN accN chalN arrN : String} {accV chalV : F}
      {ns : List Nat} {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      ns.length = 4 →
      locs.find? (·.1 == accN) = some (accN, .field accV) →
      locs.find? (·.1 == chalN) = some (chalN, .field chalV) →
      locs.find? (·.1 == arrN) = some (arrN, .tuple (ns.map fun (a : Nat) => .field (a : F))) →
      EvalExpr W [] locs (.letValue (.bind nextN)
        (.call "ZkLlmPotEval::horner4" (some []) [.var accN, .var chalN, .var arrN]) rest) h res hh' →
      EvalExpr W [] ((nextN, .field ((ns.map fun (a : Nat) => (a : F)).foldl (fun a x => a * chalV + x) accV)) :: locs) rest h res hh' := by
    intro locs nextN accN chalN arrN accV chalV ns rest res hh' hlen hacc hch harr hev
    obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
    obtain ⟨v0, _, ma, rfl, hV0, hA1⟩ := hA.cons_inv
    obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) hacc v0 ma hV0; subst ma
    obtain ⟨v1, _, mb, rfl, hV1, hA2⟩ := hA1.cons_inv
    obtain ⟨rfl, hmb⟩ := computes_var (world := W) (h := h) hch v1 mb hV1; subst mb
    obtain ⟨v2, _, mc, rfl, hV2, hN⟩ := hA2.cons_inv
    obtain ⟨hl2, hmc⟩ := hV2.var_inv; subst mc; rw [harr] at hl2; cases hl2
    obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
    have hmap : (ns.map fun (a : Nat) => (Value.field (a : F) : SourceValue F)) = (ns.map fun (a : Nat) => (a : F)).map Value.field := by
      simp [List.map_map]
    rw [hmap] at hF
    obtain ⟨rfl, hm⟩ := horner4_eval_sound (by simp [hlen]) hF; subst m
    rw [matchPattern_bind] at hM; cases hM; exact brest
  -- (1) c_w commitment
  have body := stepH8 (nextN := "cw0") (chalN := "chal_w") (arrN := "w0") hw0 (computes_lit 0) rfl rfl body
  have body := stepH8 (nextN := "cw1") (chalN := "chal_w") (arrN := "w1") hw1 (computes_var (n := "cw0") rfl) rfl rfl body
  have body := stepH8 (nextN := "cw2") (chalN := "chal_w") (arrN := "w2") hw2 (computes_var (n := "cw1") rfl) rfl rfl body
  have body := stepH8 (nextN := "cw3") (chalN := "chal_w") (arrN := "w3") hw3 (computes_var (n := "cw2") rfl) rfl rfl body
  have body := stepH4 (nextN := "cw_all") (accN := "cw3") (chalN := "chal_w") (arrN := "b") hb rfl rfl rfl body
  obtain ⟨_, mCW, _, hChkCW, hMCW, body⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEqCW, _⟩ := evalExpr_assertEq_inv hChkCW
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "cw_all") rfl vx mL hL; subst mL
  obtain ⟨rfl, hmCW⟩ := computes_var (world := W) (h := h) (n := "c_w") rfl vy mCW hR; subst mCW
  have hCwBind : polyHorner chalW ((w0 ++ w1 ++ w2 ++ w3 ++ b).map fun (a : Nat) => (a : F)) = cW := by
    have hEq := Value.field.inj hEqCW
    simpa [polyHorner, List.map_append, List.foldl_append] using hEq
  rw [matchPattern_wildcard] at hMCW; cases hMCW; simp only [List.nil_append] at body
  -- (2) h_eval commitment
  have body := stepH8 (nextN := "hp0") (chalN := "chal_p") (arrN := "x0") hx0 (computes_lit 0) rfl rfl body
  have body := stepH8 (nextN := "hp1") (chalN := "chal_p") (arrN := "x1") hx1 (computes_var (n := "hp0") rfl) rfl rfl body
  have body := stepH8 (nextN := "hp2") (chalN := "chal_p") (arrN := "x2") hx2 (computes_var (n := "hp1") rfl) rfl rfl body
  have body := stepH8 (nextN := "hp3") (chalN := "chal_p") (arrN := "x3") hx3 (computes_var (n := "hp2") rfl) rfl rfl body
  have body := stepH4 (nextN := "hp_all") (accN := "hp3") (chalN := "chal_p") (arrN := "ys") (by simp) rfl rfl rfl body
  obtain ⟨_, mHP, _, hChkHP, hMHP, body⟩ := body.letValue_inv
  obtain ⟨vx, mL, vy, hL, hR, hEqHP, _⟩ := evalExpr_assertEq_inv hChkHP
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "hp_all") rfl vx mL hL; subst mL
  obtain ⟨rfl, hmHP⟩ := computes_var (world := W) (h := h) (n := "h_eval") rfl vy mHP hR; subst mHP
  have hHpBind : polyHorner chalP ((x0 ++ x1 ++ x2 ++ x3 ++ [y0, y1, y2, y3]).map fun (a : Nat) => (a : F)) = hEval := by
    have hEq := Value.field.inj hEqHP
    simpa [polyHorner, List.map_append, List.foldl_append] using hEq
  rw [matchPattern_wildcard] at hMHP; cases hMHP; simp only [List.nil_append] at body
  -- (3) Anti-hollow weight_energy
  have hEnCall : ∀ {locs : Environment F Nat} (wN : String) (wi : List Nat),
      wi.length = 8 → (∀ a ∈ wi, a < 256) →
      locs.find? (·.1 == wN) = some (wN, .tuple (wi.map fun (a : Nat) => .field (a : F))) →
      ComputesAt W h locs (.call "ZkLlmPotEval::energy8_s8" (some []) [.var wN]) (sumSqInt (wi.map decodeS8) : F) := by
    intro locs wN wi hlen hwb hloc res hh hev
    obtain ⟨vs, mm, hA, hF⟩ := hev.call_inv
    obtain ⟨v0, _, mm', rfl, hV0, hN⟩ := hA.cons_inv
    obtain ⟨hl0, hmm'⟩ := hV0.var_inv; subst mm'; rw [hloc] at hl0; cases hl0
    obtain ⟨rfl, hmm⟩ := hN.nil_inv; subst mm; simp only [instanceName_plain_some] at hF
    exact energy8_s8_eval_sound hlen hwb hF
  obtain ⟨vEn, mEn, _, hEnE, hMEn, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmEn⟩ := (computes_add (computes_add (computes_add
    (hEnCall "w0" w0 hw0 hw0B rfl) (hEnCall "w1" w1 hw1 hw1B rfl))
    (hEnCall "w2" w2 hw2 hw2B rfl)) (hEnCall "w3" w3 hw3 hw3B rfl)) vEn mEn hEnE; subst mEn
  rw [matchPattern_bind] at hMEn; cases hMEn; simp only [List.cons_append, List.nil_append] at body
  -- check_u24(min_weight_energy), check_u24(weight_energy - min_weight_energy)
  obtain ⟨_, mE1, _, hCE1, hME1, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hCE1.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "min_weight_energy") rfl v0 ma hV0; subst ma
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨_, _, _, _, hmE1⟩ := check_u24_eval_sound hF; subst mE1
  rw [matchPattern_wildcard] at hME1; cases hME1; simp only [List.nil_append] at body
  obtain ⟨_, mE2, _, hCE2, hME2, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hCE2.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hma⟩ := computes_sub (world := W) (h := h)
    (computes_var (n := "weight_energy") rfl) (computes_var (n := "min_weight_energy") rfl) v0 ma hV0; subst ma
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨enSlack, henSlackLt, henSlackEq, _, hmE2⟩ := check_u24_eval_sound hF; subst mE2
  rw [matchPattern_wildcard] at hME2; cases hME2; simp only [List.nil_append] at body
  have hSq8Bnd : ∀ (wi : List Nat), wi.length = 8 → (∀ a ∈ wi, a < 256) →
      0 ≤ sumSqInt (wi.map decodeS8) ∧ sumSqInt (wi.map decodeS8) ≤ 131072 := by
    intro wi hlen hwb
    have h1 : ∀ a : Nat, a < 256 → 0 ≤ decodeS8 a * decodeS8 a ∧ decodeS8 a * decodeS8 a ≤ 16384 := by
      intro a ha; have hb' := decodeS8_bounds ha
      by_cases h0 : 0 ≤ decodeS8 a
      · exact ⟨Int.mul_nonneg h0 h0, by
          have := Int.le_trans (Int.mul_le_mul_of_nonneg_right (show decodeS8 a ≤ 128 by omega) h0)
            (Int.mul_le_mul_of_nonneg_left (show decodeS8 a ≤ 128 by omega) (by omega)); omega⟩
      · have hneg : 0 ≤ -decodeS8 a ∧ -decodeS8 a ≤ 128 := by omega
        have hnn := Int.mul_nonneg hneg.1 hneg.1
        have hhi := Int.le_trans (Int.mul_le_mul_of_nonneg_right hneg.2 hneg.1) (Int.mul_le_mul_of_nonneg_left hneg.2 (by omega))
        rw [Int.neg_mul_neg] at hnn hhi; omega
    rcases wi with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp at hlen
    have q0 := h1 a0 (hwb _ (by simp)); have q1 := h1 a1 (hwb _ (by simp))
    have q2 := h1 a2 (hwb _ (by simp)); have q3 := h1 a3 (hwb _ (by simp))
    have q4 := h1 a4 (hwb _ (by simp)); have q5 := h1 a5 (hwb _ (by simp))
    have q6 := h1 a6 (hwb _ (by simp)); have q7 := h1 a7 (hwb _ (by simp))
    simp only [sumSqInt, List.map_cons, List.map_nil]; omega
  set energyZ := sumSqInt (w0.map decodeS8) + sumSqInt (w1.map decodeS8) +
                 sumSqInt (w2.map decodeS8) + sumSqInt (w3.map decodeS8)
  have hEnB0 := hSq8Bnd w0 hw0 hw0B; have hEnB1 := hSq8Bnd w1 hw1 hw1B
  have hEnB2 := hSq8Bnd w2 hw2 hw2B; have hEnB3 := hSq8Bnd w3 hw3 hw3B
  have hEnGe : energyZ ≥ (minEnergy : Int) := by
    have hZ : energyZ - (minEnergy : Int) = (enSlack : Int) := by
      apply intCast_inj (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
        (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
      simpa [energyZ, Int.cast_add, Int.cast_sub, Int.cast_natCast] using henSlackEq
    omega
  -- (4) eval_sample for all 4 held-out prompts
  have stepSample : ∀ {locs : Environment F Nat} {rN xN : String} {xi : List Nat} {idx yi : Nat} {ci : F}
      {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      xi.length = 8 → (∀ a ∈ xi, a < 256) → yi < 4 →
      locs.find? (·.1 == "w0") = some ("w0", .tuple (w0.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "w1") = some ("w1", .tuple (w1.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "w2") = some ("w2", .tuple (w2.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "w3") = some ("w3", .tuple (w3.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "b") = some ("b", .tuple (b.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == xN) = some (xN, .tuple (xi.map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "ys") = some ("ys", .tuple ([y0, y1, y2, y3].map fun (a : Nat) => .field (a : F))) →
      locs.find? (·.1 == "correct_flags") = some ("correct_flags", .tuple [.field c0, .field c1, .field c2, .field c3]) →
      ([y0, y1, y2, y3])[idx]? = some yi →
      ([c0, c1, c2, c3])[idx]? = some ci →
      EvalExpr W [] locs (.letValue (.bind rN) (.call "ZkLlmPotEval::eval_sample" (some [])
        [.var "w0", .var "w1", .var "w2", .var "w3", .var "b", .var xN,
         .index (.var "ys") idx, .index (.var "correct_flags") idx]) rest) h res hh' →
      let li := sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
                  (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (xi.map decodeS8)
      (ci = 0 ∨ ci = 1) ∧ (ci = 1 → sampleIsStrictTop1 li yi) ∧
      (0 ≤ sampleSqLoss li yi ∧ sampleSqLoss li yi ≤ 71000000000) ∧
      EvalExpr W [] ((rN, .tuple [.field (sampleSqLoss li yi : F), .field ci]) :: locs) rest h res hh' := by
    intro locs rN xN xi idx yi ci rest res hh' hxi hxib hyi lw0 lw1 lw2 lw3 lb lx lys lcf hyidx hcidx hev
    obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
    obtain ⟨vs, m', hA0, hF⟩ := hC.call_inv
    obtain ⟨_, _, m1, rfl, e1, hA1⟩ := hA0.cons_inv; obtain ⟨hl, hm1⟩ := e1.var_inv; subst m1; rw [lw0] at hl; cases hl
    obtain ⟨_, _, m2, rfl, e2, hA2⟩ := hA1.cons_inv; obtain ⟨hl, hm2⟩ := e2.var_inv; subst m2; rw [lw1] at hl; cases hl
    obtain ⟨_, _, m3, rfl, e3, hA3⟩ := hA2.cons_inv; obtain ⟨hl, hm3⟩ := e3.var_inv; subst m3; rw [lw2] at hl; cases hl
    obtain ⟨_, _, m4, rfl, e4, hA4⟩ := hA3.cons_inv; obtain ⟨hl, hm4⟩ := e4.var_inv; subst m4; rw [lw3] at hl; cases hl
    obtain ⟨_, _, m5, rfl, e5, hA5⟩ := hA4.cons_inv; obtain ⟨hl, hm5⟩ := e5.var_inv; subst m5; rw [lb] at hl; cases hl
    obtain ⟨_, _, m6, rfl, e6, hA6⟩ := hA5.cons_inv; obtain ⟨hl, hm6⟩ := e6.var_inv; subst m6; rw [lx] at hl; cases hl
    obtain ⟨_, _, m7, rfl, e7, hA7⟩ := hA6.cons_inv
    obtain ⟨inp7, ev7, hp7⟩ := evalExpr_index_inv e7
    obtain ⟨hl7, hm7⟩ := ev7.var_inv; subst m7; rw [lys] at hl7; cases hl7
    simp only [projectValue, List.getElem?_map, hyidx, Option.map_some, pure, Except.pure, Except.ok.injEq] at hp7; cases hp7
    obtain ⟨_, _, m8, rfl, e8, hA8⟩ := hA7.cons_inv
    obtain ⟨inp8, ev8, hp8⟩ := evalExpr_index_inv e8
    obtain ⟨hl8, hm8⟩ := ev8.var_inv; subst m8; rw [lcf] at hl8; cases hl8
    have hcfMap : ([Value.field c0, Value.field c1, Value.field c2, Value.field c3] : List (SourceValue F)) =
        [c0, c1, c2, c3].map Value.field := rfl
    rw [hcfMap] at hp8
    simp only [projectValue, List.getElem?_map, hcidx, Option.map_some, pure, Except.pure, Except.ok.injEq] at hp8; cases hp8
    obtain ⟨rfl, hm'⟩ := hA8.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
    obtain ⟨hcB, hTop, rfl, hm, hL1, hL2⟩ :=
      eval_sample_eval_sound hw0 hw1 hw2 hw3 hxi hb hw0B hw1B hw2B hw3B hxib hbB hyi hF
    subst m; rw [matchPattern_bind] at hM; cases hM
    exact ⟨hcB, hTop, ⟨hL1, hL2⟩, brest⟩
  obtain ⟨hc0B, hTop0, hL0B, body⟩ := stepSample (rN := "r0") (xN := "x0") (idx := 0) hx0 hx0B (hysB _ (by simp)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨hc1B, hTop1, hL1B, body⟩ := stepSample (rN := "r1") (xN := "x1") (idx := 1) hx1 hx1B (hysB _ (by simp)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨hc2B, hTop2, hL2B, body⟩ := stepSample (rN := "r2") (xN := "x2") (idx := 2) hx2 hx2B (hysB _ (by simp)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  obtain ⟨hc3B, hTop3, hL3B, body⟩ := stepSample (rN := "r3") (xN := "x3") (idx := 3) hx3 hx3B (hysB _ (by simp)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  -- total_loss and total_correct
  have hTupIdx : ∀ (locs : Environment F Nat) (nm : String) (u0 u1 : F) (i : Nat),
      locs.find? (·.1 == nm) = some (nm, .tuple [.field u0, .field u1]) →
      ComputesAt W h locs (.index (.var nm) i) (if i = 0 then u0 else u1) := by
    intro locs nm u0 u1 i hloc
    have hmap : ([Value.field u0, Value.field u1] : List (SourceValue F)) = [u0, u1].map Value.field := rfl
    rw [hmap] at hloc
    match i with
    | 0 => exact computes_idx_field hloc rfl
    | 1 => exact computes_idx_field hloc rfl
    | _ + 2 =>
      intro res hh hev; obtain ⟨inp, hv, hp⟩ := evalExpr_index_inv hev
      obtain ⟨hl, _⟩ := hv.var_inv; rw [hloc] at hl; cases hl; simp [projectValue] at hp
  obtain ⟨vTL, mTL, _, hTL, hMTL, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmTL⟩ := computes_add (computes_add (computes_add
    (hTupIdx _ "r0" _ _ 0 rfl) (hTupIdx _ "r1" _ _ 0 rfl))
    (hTupIdx _ "r2" _ _ 0 rfl)) (hTupIdx _ "r3" _ _ 0 rfl) vTL mTL hTL; subst mTL
  rw [matchPattern_bind] at hMTL; cases hMTL; simp only [List.cons_append, List.nil_append] at body
  obtain ⟨vTC, mTC, _, hTC, hMTC, body⟩ := body.letValue_inv
  obtain ⟨rfl, hmTC⟩ := computes_add (computes_add (computes_add
    (hTupIdx _ "r0" _ _ 1 rfl) (hTupIdx _ "r1" _ _ 1 rfl))
    (hTupIdx _ "r2" _ _ 1 rfl)) (hTupIdx _ "r3" _ _ 1 rfl) vTC mTC hTC; subst mTC
  rw [matchPattern_bind] at hMTC; cases hMTC; simp only [List.cons_append, List.nil_append] at body
  -- (5) check_u40(max_total_loss), check_u40(max_total_loss - total_loss), decode_s8(min_correct), decode_s8(total_correct - min_correct)
  obtain ⟨_, mL1, _, hCL1, hML1, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hCL1.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hma⟩ := computes_var (world := W) (h := h) (n := "max_total_loss") rfl v0 ma hV0; subst ma
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨_, _, _, _, hmL1⟩ := check_u40_eval_sound hF; subst mL1
  rw [matchPattern_wildcard] at hML1; cases hML1; simp only [List.nil_append] at body
  obtain ⟨_, mL2, _, hCL2, hML2, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hCL2.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hma⟩ := computes_sub (world := W) (h := h)
    (computes_var (n := "max_total_loss") rfl) (computes_var (n := "total_loss") rfl) v0 ma hV0; subst ma
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨lossSlack, hlossSlackLt, hlossSlackEq, _, hmL2⟩ := check_u40_eval_sound hF; subst mL2
  rw [matchPattern_wildcard] at hML2; cases hML2; simp only [List.nil_append] at body
  obtain ⟨_, _, _, body⟩ := step_decodeS8_wild (nm := "min_correct") rfl body
  obtain ⟨_, mC2, _, hCC2, hMC2, body⟩ := body.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hCC2.call_inv
  obtain ⟨v0, _, ma, rfl, hV0, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hma⟩ := computes_sub (world := W) (h := h)
    (computes_var (n := "total_correct") rfl) (computes_var (n := "min_correct") rfl) v0 ma hV0; subst ma
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'; simp only [instanceName_plain_some] at hF
  obtain ⟨rowC, hLookC, _, hmC2⟩ := evalFn_map_lookup_inv decodeS8_not_fn hF; subst mC2
  obtain ⟨corrSlack, hcorrSlackLt, hcorrSlackEq, _⟩ := lookup_decodeS8_inv hLookC
  rw [matchPattern_wildcard] at hMC2; cases hMC2; simp only [List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  have hLossLe : sampleSqLoss
        (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x0.map decodeS8)) y0 +
      sampleSqLoss
        (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x1.map decodeS8)) y1 +
      sampleSqLoss
        (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x2.map decodeS8)) y2 +
      sampleSqLoss
        (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x3.map decodeS8)) y3 ≤
      (maxLoss : Int) := by
    have hZ : (maxLoss : Int) -
        (sampleSqLoss (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x0.map decodeS8)) y0 +
         sampleSqLoss (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x1.map decodeS8)) y1 +
         sampleSqLoss (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x2.map decodeS8)) y2 +
         sampleSqLoss (sampleLogits (w0.map decodeS8) (w1.map decodeS8) (w2.map decodeS8) (w3.map decodeS8)
          (decodeS8 (b.getD 0 0)) (decodeS8 (b.getD 1 0)) (decodeS8 (b.getD 2 0)) (decodeS8 (b.getD 3 0)) (x3.map decodeS8)) y3) =
        (lossSlack : Int) := by
      apply intCast_inj (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
        (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
      simpa [Int.cast_add, Int.cast_sub, Int.cast_natCast] using hlossSlackEq
    omega
  have hCorrGe : (if c0 = 1 then 1 else 0) + (if c1 = 1 then 1 else 0) +
      (if c2 = 1 then 1 else 0) + (if c3 = 1 then 1 else 0) ≥ minCorrect := by
    have hBit : ∀ cf : F, (cf = 0 ∨ cf = 1) → cf = ((if cf = 1 then 1 else 0 : Nat) : F) := by
      intro cf hcf; rcases hcf with rfl | rfl
      · have h01 : (0 : F) ≠ 1 := by decide
        simp [h01]
      · simp
    have hEqF := Value.field.inj hcorrSlackEq
    rw [hBit c0 hc0B, hBit c1 hc1B, hBit c2 hc2B, hBit c3 hc3B] at hEqF
    set nC : Nat := (if c0 = 1 then 1 else 0) + (if c1 = 1 then 1 else 0) +
                    (if c2 = 1 then 1 else 0) + (if c3 = 1 then 1 else 0)
    have hnCLe : nC ≤ 4 := by
      have h1 : ∀ cf : F, (if cf = 1 then 1 else 0) ≤ 1 := fun cf => by split <;> omega
      have := h1 c0; have := h1 c1; have := h1 c2; have := h1 c3; omega
    have hZ : (nC : Int) - (minCorrect : Int) = (corrSlack : Int) := by
      apply intCast_inj (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
        (by have := halfModulus_eq; omega) (by have := halfModulus_eq; omega)
      simpa [nC, Int.cast_sub, Int.cast_natCast, Nat.cast_add] using hEqF
    omega
  exact ⟨hCwBind, hHpBind, hEnGe, hLossLe, ⟨hTop0, hTop1, hTop2, hTop3⟩, hCorrGe, rfl, rfl⟩

/-- **Formal `Hollow-LLM` Rejection Theorem (`hollow_llm_zero_weights_rejected`):**
An all-zero "hollow" model (`W = 0, b = 0`) can NEVER produce an accepting `ZkLlmPotEval`
proof whenever EITHER `minCorrect ≥ 1` OR `minEnergy ≥ 1`! -/
theorem hollow_llm_zero_weights_rejected
    {cW chalW hEval chalP : F} {maxLoss minCorrect minEnergy : Nat}
    {x0 x1 x2 x3 : List Nat} {ys : List Nat} {c0 c1 c2 c3 : F}
    (hx0 : x0.length = 8) (hx1 : x1.length = 8) (hx2 : x2.length = 8) (hx3 : x3.length = 8)
    (hys : ys.length = 4)
    (hx0B : ∀ a ∈ x0, a < 256) (hx1B : ∀ a ∈ x1, a < 256)
    (hx2B : ∀ a ∈ x2, a < 256) (hx3B : ∀ a ∈ x3, a < 256) (hysB : ∀ y ∈ ys, y < 4)
    (hMaxLossLt : maxLoss < 1099511627776) (hMinCorrLt : minCorrect < 256) (hMinEnLt : minEnergy < 16777216)
    (hNonTrivial : 1 ≤ minCorrect ∨ 1 ≤ minEnergy)
    {r : SourceValue F} {h h' : Heap F} :
    let z8 := List.replicate 8 (0 : Nat)
    let z4 := List.replicate 4 (0 : Nat)
    ¬ EvalFn W "ZkLlmPotEval::verify_zkllmpot_eval"
      [.field cW, .field chalW, .field hEval, .field chalP,
       .field (maxLoss : F), .field (minCorrect : F), .field (minEnergy : F),
       .tuple (z8.map fun (a : Nat) => .field (a : F)), .tuple (z8.map fun (a : Nat) => .field (a : F)),
       .tuple (z8.map fun (a : Nat) => .field (a : F)), .tuple (z8.map fun (a : Nat) => .field (a : F)),
       .tuple (z4.map fun (a : Nat) => .field (a : F)),
       .tuple (x0.map fun (a : Nat) => .field (a : F)), .tuple (x1.map fun (a : Nat) => .field (a : F)),
       .tuple (x2.map fun (a : Nat) => .field (a : F)), .tuple (x3.map fun (a : Nat) => .field (a : F)),
       .tuple (ys.map fun (a : Nat) => .field (a : F)),
       .tuple [.field c0, .field c1, .field c2, .field c3]] h r h' := by
  intro z8 z4 ev
  have hz8B : ∀ a ∈ z8, a < 256 := fun a ha => by
    simp only [z8, List.mem_replicate] at ha; omega
  have hz4B : ∀ a ∈ z4, a < 256 := fun a ha => by
    simp only [z4, List.mem_replicate] at ha; omega
  obtain ⟨_, _, hEn, _, ⟨hT0, hT1, hT2, hT3⟩, hCorr, _, _⟩ :=
    zkllmpot_accept_implies_bound_eval_threshold
      (w0 := z8) (w1 := z8) (w2 := z8) (w3 := z8) (b := z4)
      rfl rfl rfl rfl hx0 hx1 hx2 hx3 rfl hys
      hz8B hz8B hz8B hz8B hx0B hx1B hx2B hx3B hz4B hysB
      hMaxLossLt hMinCorrLt hMinEnLt ev
  rcases hNonTrivial with hMC | hME
  · have hMap0 : z8.map decodeS8 = List.replicate 8 (0 : Int) := rfl
    have hB0 : decodeS8 (z4.getD 0 0) = 0 := rfl
    have hNo0 : c0 ≠ 1 := fun h => by
      have ht := hT0 h; rw [hMap0, hB0] at ht; exact zero_model_not_strict_top1 _ _ ht
    have hNo1 : c1 ≠ 1 := fun h => by
      have ht := hT1 h; rw [hMap0, hB0] at ht; exact zero_model_not_strict_top1 _ _ ht
    have hNo2 : c2 ≠ 1 := fun h => by
      have ht := hT2 h; rw [hMap0, hB0] at ht; exact zero_model_not_strict_top1 _ _ ht
    have hNo3 : c3 ≠ 1 := fun h => by
      have ht := hT3 h; rw [hMap0, hB0] at ht; exact zero_model_not_strict_top1 _ _ ht
    simp only [hNo0, hNo1, hNo2, hNo3, ↓reduceIte] at hCorr
    omega
  · have hEn0 : sumSqInt (z8.map decodeS8) = 0 := rfl
    simp only [hEn0] at hEn
    omega

/-! ## Section 4: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Eval.ZkLlmPotEval.zkllmpot_accept_implies_bound_eval_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zkllmpot_accept_implies_bound_eval_threshold

/-- info: 'IxCCAiurZkml.Eval.ZkLlmPotEval.hollow_llm_zero_weights_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hollow_llm_zero_weights_rejected

end IxCCAiurZkml.Eval.ZkLlmPotEval
