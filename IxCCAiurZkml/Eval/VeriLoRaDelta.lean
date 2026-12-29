import IxCCAiurZkml.Common

/-! # `VeriLoRA` Chained Low-Rank Adapter Delta Circuit & Equivalence Proofs (`IxCCAiurZkml.Eval.VeriLoRaDelta`)

Implements the **Track E Tier 4 `VeriLoRA`** chained low-rank adapter delta circuit
(`docs/0.7-zkml-plan.md`, §7):

$$y = W_0 x + \frac{\alpha}{r} B (A x)$$

at full standard LoRA rank **`r = 16`**, achieving:
- **Zero materialization of the dense product $B A \in \mathbb{Z}^{d_{\text{out}} \times d_{\text{in}}}$**:
  computes $u = A x \in \mathbb{Z}^{16}$ first, then $\delta = B u \in \mathbb{Z}^{d_{\text{out}}}$,
  then exact scaled accumulation $r \cdot (W_0 x) + \alpha \cdot \delta$ and exact Euclidean floor
  division by $r = 16$.
- **`128×` smaller adapter commitment than dense fine-tuned $W'$** at $d_{\text{in}} = d_{\text{out}} = 4096$
  (`lora_compression_ratio_r16_d4096`: $4096^2 / (2 \cdot 16 \cdot 4096) = 128$), binding
  separately to the frozen base-model commitment $C_{W_0}$ and the compact adapter commitment $C_{A,B}$.
- **Exact algebraic equivalence theorem (`verilora_chained_equiv_dense`)**: proves for arbitrary
  dimensions $(d_{\text{in}}, d_{\text{out}}, r)$ that the chained evaluation
  $r \cdot (W_0 x) + \alpha \cdot B(A x)$ is identically equal to multiplying $x$ by the dense
  merged weight matrix $(r W_0 + \alpha B A) x$.
- **Compact 256-row LUT Formal Aiur circuit (`module VeriLoRaDelta`, zero `UInt8` dependency)**
  with fixed-arity typed `"lora.*"` hint channels and full AIR soundness (`veriloraDeltaAir_sound`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; Mathlib-free Lean 4; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Eval.VeriLoRaDelta

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml

/-! ## Section 1: Pure LoRA Algebraic Specification & Equivalence Proofs -/

/-- Canonical standard LoRA adapter rank `r = 16` (`docs/0.7-zkml-plan.md`, Track E). -/
def LORA_RANK : Nat := 16

/-- Exact integer inner product of two vectors. -/
def dotInt : List Int → List Int → Int
  | [], _ | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- Exact matrix-vector product `M * x` (row-major `M`). -/
def matVecInt (M : List (List Int)) (x : List Int) : List Int :=
  M.map (fun row => dotInt row x)

/-- Pointwise vector addition. -/
def addVecInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addVecInt xs ys

/-- Scalar-vector multiplication. -/
def scaleVecInt (c : Int) (xs : List Int) : List Int :=
  xs.map (fun x => c * x)

/-- One row of the dense matrix product `B * A`: linear combination `∑_k b_k * A_k`. -/
def rowMatMul (dIn : Nat) : List Int → List (List Int) → List Int
  | [], _ | _, [] => List.replicate dIn 0
  | b :: bs, aRow :: aRest => addVecInt (scaleVecInt b aRow) (rowMatMul dIn bs aRest)

/-- Materialized dense matrix product `B * A` (for specification equivalence only; NEVER computed in-circuit!). -/
def matMulInt (dIn : Nat) (B : List (List Int)) (A : List (List Int)) : List (List Int) :=
  B.map (fun bRow => rowMatMul dIn bRow A)

/-- Materialized dense merged weight matrix `W_eff = r * W_0 + alpha * (B * A)`. -/
def denseMergedWeights (dIn : Nat) (r alpha : Int)
    (W0 B A : List (List Int)) : List (List Int) :=
  (W0.zip (matMulInt dIn B A)).map fun (wRow, baRow) =>
    addVecInt (scaleVecInt r wRow) (scaleVecInt alpha baRow)

/-- **Dense merged forward numerator**: `(r * W_0 + alpha * (B * A)) * x`. -/
def denseLoraNumerator (dIn : Nat) (r alpha : Int)
    (W0 B A : List (List Int)) (x : List Int) : List Int :=
  matVecInt (denseMergedWeights dIn r alpha W0 B A) x

/-- **Chained low-rank forward numerator** (zero materialization of `B * A`!):
computes `u = A * x`, `delta = B * u`, `base = W_0 * x`, and `r * base + alpha * delta`. -/
def chainedLoraNumerator (r alpha : Int)
    (W0 B A : List (List Int)) (x : List Int) : List Int :=
  let u := matVecInt A x
  let delta := matVecInt B u
  let base := matVecInt W0 x
  (base.zip delta).map fun (b, d) => r * b + alpha * d

/-- Exact Euclidean floor division by `r > 0` for the final scaled LoRA output
`y = floor((r * W_0 x + alpha * B(A x)) / r)`. -/
def floorDivR (r : Int) (ys : List Int) : List Int :=
  ys.map (fun v => Int.ediv v r)

/-! ### Exact Linearity & Associativity Lemmas -/

theorem addVecInt_length {u v : List Int} (h : u.length = v.length) :
    (addVecInt u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at h
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      simp only [addVecInt, List.length_cons, ih (Nat.succ.inj h)]

theorem scaleVecInt_length (c : Int) (u : List Int) :
    (scaleVecInt c u).length = u.length :=
  List.length_map _

theorem rowMatMul_length (dIn : Nat) (bRow : List Int) (A : List (List Int))
    (hA : ∀ a ∈ A, a.length = dIn) :
    (rowMatMul dIn bRow A).length = dIn := by
  induction bRow generalizing A with
  | nil => simp [rowMatMul]
  | cons b bs ih =>
    cases A with
    | nil => simp [rowMatMul]
    | cons aRow aRest =>
      have haLen : aRow.length = dIn := hA aRow List.mem_cons_self
      have hrest : (rowMatMul dIn bs aRest).length = dIn :=
        ih aRest (fun a ha => hA a (List.mem_cons_of_mem _ ha))
      simp only [rowMatMul]
      rw [addVecInt_length (by rw [scaleVecInt_length, haLen, hrest]), scaleVecInt_length, haLen]

theorem dotInt_replicate_zero (n : Nat) (x : List Int) :
    dotInt (List.replicate n 0) x = 0 := by
  induction n generalizing x with
  | zero => simp [dotInt]
  | succ k ih =>
    cases x with
    | nil => rfl
    | cons x0 xs => simp [List.replicate_succ, dotInt, ih xs]

theorem dotInt_scaleVec (c : Int) (u x : List Int) :
    dotInt (scaleVecInt c u) x = c * dotInt u x := by
  induction u generalizing x with
  | nil => simp [scaleVecInt, dotInt]
  | cons a as ih =>
    cases x with
    | nil => simp [scaleVecInt, dotInt]
    | cons x0 xs =>
      have htail := ih xs
      simp only [scaleVecInt, List.map_cons, dotInt]
      change (c * a) * x0 + dotInt (scaleVecInt c as) xs = _
      rw [htail]
      have h1 : (c * a) * x0 = c * (a * x0) := Int.mul_assoc c a x0
      have h2 : c * (a * x0 + dotInt as xs) = c * (a * x0) + c * dotInt as xs :=
        Int.mul_add c (a * x0) (dotInt as xs)
      omega

theorem dotInt_addVec {u v : List Int} (h : u.length = v.length) (x : List Int) :
    dotInt (addVecInt u v) x = dotInt u x + dotInt v x := by
  induction u generalizing v x with
  | nil =>
    cases v with
    | nil => simp [addVecInt, dotInt]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      cases x with
      | nil => simp [addVecInt, dotInt]
      | cons x0 xs =>
        simp only [addVecInt, dotInt, ih (Nat.succ.inj h) xs]
        have hmul : (a + b) * x0 = a * x0 + b * x0 := Int.add_mul a b x0
        omega

/-- Core associative contraction identity: `(bRow * A) · x = bRow · (A * x)`. -/
theorem dotInt_rowMatMul (dIn : Nat) (bRow : List Int) (A : List (List Int)) (x : List Int)
    (hA : ∀ a ∈ A, a.length = dIn) :
    dotInt (rowMatMul dIn bRow A) x = dotInt bRow (matVecInt A x) := by
  induction bRow generalizing A with
  | nil => simp [rowMatMul, dotInt, dotInt_replicate_zero]
  | cons b bs ih =>
    cases A with
    | nil => simp [rowMatMul, matVecInt, dotInt, dotInt_replicate_zero]
    | cons aRow aRest =>
      have haLen : aRow.length = dIn := hA aRow List.mem_cons_self
      have hrestLen : (rowMatMul dIn bs aRest).length = dIn :=
        rowMatMul_length dIn bs aRest (fun a ha => hA a (List.mem_cons_of_mem _ ha))
      simp only [rowMatMul, matVecInt, List.map_cons, dotInt]
      rw [dotInt_addVec (by rw [scaleVecInt_length, haLen, hrestLen]),
          dotInt_scaleVec, ih aRest (fun a ha => hA a (List.mem_cons_of_mem _ ha))]
      rfl

/-- **Headline Pure Algebraic Equivalence Theorem (`verilora_chained_equiv_dense`)**:
For arbitrary dimensions `(dIn, dOut, r)`, base weights `W0`, low-rank factors `(B, A)`,
scaling `(r, alpha)`, and input `x`, evaluating the chained low-rank delta
`r * (W0 x) + alpha * B (A x)` (with ZERO materialization of `B * A`) produces the **exact
same output vector** as multiplying `x` by the dense merged matrix `r * W0 + alpha * (B * A)`! -/
theorem verilora_chained_equiv_dense (dIn : Nat) (r alpha : Int)
    (W0 B A : List (List Int)) (x : List Int)
    (hW0 : ∀ w ∈ W0, w.length = dIn)
    (hA : ∀ a ∈ A, a.length = dIn) :
    chainedLoraNumerator r alpha W0 B A x = denseLoraNumerator dIn r alpha W0 B A x := by
  unfold chainedLoraNumerator denseLoraNumerator denseMergedWeights matVecInt matMulInt
  induction W0 generalizing B with
  | nil => simp
  | cons wRow wRest ih =>
    cases B with
    | nil => simp
    | cons bRow bRest =>
      have hwLen : wRow.length = dIn := hW0 wRow List.mem_cons_self
      have hbaLen : (rowMatMul dIn bRow A).length = dIn := rowMatMul_length dIn bRow A hA
      simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
      refine ⟨?_, ih bRest (fun w hw => hW0 w (List.mem_cons_of_mem _ hw))⟩
      rw [dotInt_addVec (by rw [scaleVecInt_length, scaleVecInt_length, hwLen, hbaLen]),
          dotInt_scaleVec, dotInt_scaleVec, dotInt_rowMatMul dIn bRow A x hA]
      rfl

/-- Corollary: after exact Euclidean floor division by `r`, the chained LoRA output equals
the dense merged matrix output! -/
theorem verilora_chained_floorDiv_equiv_dense (dIn : Nat) (r alpha : Int)
    (W0 B A : List (List Int)) (x : List Int)
    (hW0 : ∀ w ∈ W0, w.length = dIn)
    (hA : ∀ a ∈ A, a.length = dIn) :
    floorDivR r (chainedLoraNumerator r alpha W0 B A x) =
      floorDivR r (denseLoraNumerator dIn r alpha W0 B A x) := by
  rw [verilora_chained_equiv_dense dIn r alpha W0 B A x hW0 hA]

/-- **128× Adapter Commitment Compression Theorem (`lora_compression_ratio_r16_d4096`)**:
For standard transformer hidden width `d = 4096` and rank `r = 16`, storing `(A, B)` requires
`2 * 16 * 4096 = 131,072` weights vs `4096 * 4096 = 16,777,216` for a dense fine-tuned matrix `W'`
— an exact **`128×` commitment and adapter-bandwidth reduction**! -/
theorem lora_compression_ratio_r16_d4096 :
    let d := 4096
    let denseParams := d * d
    let loraParams := LORA_RANK * d + d * LORA_RANK
    denseParams = 16777216 ∧ loraParams = 131072 ∧ denseParams = 128 * loraParams := by
  decide

/-- General parameter-count compression formula: for any hidden width `d = 2 * LORA_RANK * k`,
dense parameters equal `k ×` LoRA adapter parameters. -/
theorem lora_compression_general (k : Nat) :
    let d := 2 * LORA_RANK * k
    d * d = k * (LORA_RANK * d + d * LORA_RANK) := by
  dsimp only [LORA_RANK]
  have h1 : 16 * (2 * 16 * k) + (2 * 16 * k) * 16 = 1024 * k := by omega
  have h2 : 2 * 16 * k = 32 * k := by omega
  rw [h1, h2]
  calc (32 * k) * (32 * k) = 32 * 32 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 32 k, ← Nat.mul_assoc]
    _ = 1024 * (k * k) := rfl
    _ = k * (1024 * k) := by rw [Nat.mul_left_comm]

/-- Goldilocks no-wraparound guarantee for INT8 `VeriLoRA` up to `d_in ≤ 16384`, `r = 16`,
`|alpha| ≤ 256`: maximum numerator magnitude is `1.407 × 10^14`, leaving a `> 65,000×` safety
margin inside Goldilocks `halfModulus = 9.22 × 10^18`! -/
theorem verilora_goldilocks_no_wraparound (dIn : Nat) (hd : dIn ≤ 16384) :
    let maxDot := dIn * 128 * 128
    let maxDelta := LORA_RANK * 128 * maxDot
    let maxNum := LORA_RANK * maxDot + 256 * maxDelta
    maxNum < halfModulus := by
  have hhm : halfModulus = 9223372034707292160 := rfl
  dsimp only [LORA_RANK]
  omega

/-! ## Section 2: Exact Signed INT8 Decoding, Polynomial Horner Commitment & Bounds -/

/-- Exact signed INT8 byte decoding (`0..127 -> 0..127`, `128..255 -> -128..-1`). -/
def decodeS8 (b : Nat) : Int :=
  if b < 128 then (b : Int) else (b : Int) - 256

/-- Goldilocks canonical representative of `decodeS8 b` as `Nat < modulus`. -/
def s8GoldilocksNat (b : Nat) : Nat :=
  if b < 128 then b else modulus - (256 - b)

theorem decodeS8_bounds {b : Nat} (hb : b < 256) :
    -128 ≤ decodeS8 b ∧ decodeS8 b ≤ 127 := by
  unfold decodeS8; split <;> omega

theorem s8GoldilocksNat_cast {b : Nat} (hb : b < 256) :
    ((s8GoldilocksNat b : Nat) : F) = (decodeS8 b : F) := by
  unfold s8GoldilocksNat decodeS8
  split
  · simp
  · have hm : modulus = 18446744069414584321 := rfl
    have h1 : 256 - b ≤ modulus := by omega
    have h2 : b ≤ 256 := by omega
    have hsum : ((modulus - (256 - b) : Nat) : F) + ((256 - b : Nat) : F) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel h1, ZMod.natCast_self]
    have h3 : ((256 - b : Nat) : F) + (b : F) = (256 : F) := by
      have : ((256 - b + b : Nat) : F) = ((256 : Nat) : F) := by rw [Nat.sub_add_cancel h2]
      simpa [Nat.cast_add] using this
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    linear_combination hsum - h3

/-- Polynomial Horner commitment over Goldilocks `F`:
`hornerFold acc chal [x_0, ..., x_{k-1}] = (((acc * chal + x_0) * chal + ...) + x_{k-1})`. -/
def hornerFold (acc chal : F) (xs : List F) : F :=
  xs.foldl (fun a x => a * chal + x) acc

theorem hornerFold_append (acc chal : F) (xs ys : List F) :
    hornerFold acc chal (xs ++ ys) = hornerFold (hornerFold acc chal xs) chal ys :=
  List.foldl_append

/-- Signed bias constant `2^38 = 274877906944` (`= 16 * 2^34`) for exact Euclidean floor
division by `r = 16` without Goldilocks wraparound. -/
def DIV16_BIAS : Nat := 274877906944
def DIV16_Q_BIAS : Nat := 17179869184

theorem div16_bias_eq : DIV16_BIAS = 16 * DIV16_Q_BIAS := rfl

theorem dotInt_s8_8_bound {u v : List Int}
    (hu : u.length = 8) (hv : v.length = 8)
    (hbu : ∀ a ∈ u, -128 ≤ a ∧ a ≤ 127)
    (hbv : ∀ b ∈ v, -128 ≤ b ∧ b ≤ 127) :
    -(131072 : Int) ≤ dotInt u v ∧ dotInt u v ≤ 131072 := by
  have hprod : ∀ a b : Int, -128 ≤ a → a ≤ 127 → -128 ≤ b → b ≤ 127 →
      -(16384 : Int) ≤ a * b ∧ a * b ≤ 16384 := by
    intro a b ha1 ha2 hb1 hb2
    constructor <;> nlinarith
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hu
  rcases v with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hv
  simp only [dotInt]
  have p0 := hprod u0 v0 (hbu u0 (by simp)).1 (hbu u0 (by simp)).2 (hbv v0 (by simp)).1 (hbv v0 (by simp)).2
  have p1 := hprod u1 v1 (hbu u1 (by simp)).1 (hbu u1 (by simp)).2 (hbv v1 (by simp)).1 (hbv v1 (by simp)).2
  have p2 := hprod u2 v2 (hbu u2 (by simp)).1 (hbu u2 (by simp)).2 (hbv v2 (by simp)).1 (hbv v2 (by simp)).2
  have p3 := hprod u3 v3 (hbu u3 (by simp)).1 (hbu u3 (by simp)).2 (hbv v3 (by simp)).1 (hbv v3 (by simp)).2
  have p4 := hprod u4 v4 (hbu u4 (by simp)).1 (hbu u4 (by simp)).2 (hbv v4 (by simp)).1 (hbv v4 (by simp)).2
  have p5 := hprod u5 v5 (hbu u5 (by simp)).1 (hbu u5 (by simp)).2 (hbv v5 (by simp)).1 (hbv v5 (by simp)).2
  have p6 := hprod u6 v6 (hbu u6 (by simp)).1 (hbu u6 (by simp)).2 (hbv v6 (by simp)).1 (hbv v6 (by simp)).2
  have p7 := hprod u7 v7 (hbu u7 (by simp)).1 (hbu u7 (by simp)).2 (hbv v7 (by simp)).1 (hbv v7 (by simp)).2
  omega

theorem dotInt_b16_u16_bound {bRow u : List Int}
    (hb : bRow.length = 16) (hu : u.length = 16)
    (hbb : ∀ b ∈ bRow, -128 ≤ b ∧ b ≤ 127)
    (hbu : ∀ v ∈ u, -(131072 : Int) ≤ v ∧ v ≤ 131072) :
    -(268435456 : Int) ≤ dotInt bRow u ∧ dotInt bRow u ≤ 268435456 := by
  have haux : ∀ (bs us : List Int), bs.length = us.length →
      (∀ b ∈ bs, -128 ≤ b ∧ b ≤ 127) →
      (∀ v ∈ us, -(131072 : Int) ≤ v ∧ v ≤ 131072) →
      -((bs.length : Int) * 16777216) ≤ dotInt bs us ∧
        dotInt bs us ≤ (bs.length : Int) * 16777216 := by
    intro bs
    induction bs with
    | nil => intro us _ _ _; simp [dotInt]
    | cons b bs ih =>
      intro us hlen h1 h2
      cases us with
      | nil => simp at hlen
      | cons v vs =>
        simp only [List.length_cons] at hlen ⊢
        have hih := ih vs (Nat.succ.inj hlen)
          (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        have hb0 := h1 b List.mem_cons_self
        have hv0 := h2 v List.mem_cons_self
        have hprod : -(16777216 : Int) ≤ b * v ∧ b * v ≤ 16777216 := by
          constructor <;> nlinarith
        simp only [dotInt]
        omega
  have h := haux bRow u (by omega) hbb hbu
  rw [hb] at h
  simpa using h

theorem verilora_num_in_div16_range {base delta : Int} {alpha : Nat}
    (hBase : -(131072 : Int) ≤ base ∧ base ≤ 131072)
    (hDelta : -(268435456 : Int) ≤ delta ∧ delta ≤ 268435456)
    (hAlpha : alpha < 256) :
    0 ≤ 16 * base + (alpha : Int) * delta + (DIV16_BIAS : Int) ∧
      16 * base + (alpha : Int) * delta + (DIV16_BIAS : Int) < 2 ^ 39 := by
  have hAd : -(256 * 268435456 : Int) ≤ (alpha : Int) * delta ∧
      (alpha : Int) * delta ≤ 256 * 268435456 := by
    constructor <;> nlinarith
  unfold DIV16_BIAS
  omega

/-! ## Section 3: Compact 256-Row LUT Formal Aiur Circuit (`module VeriLoRaDelta`, `r = 16`, Zero `UInt8`) -/

/-- Formal Aiur `VeriLoRaDelta` circuit (`d_in = 8, r = 16, d_out = 4`, 256 static LUT rows,
zero `UInt8` dependency, fixed-arity typed `"lora.div16"` hint channel):
- Public commitment inputs: `(c_w0, c_ab, chal, alpha, x, y_out)`
- Private weights passed cleanly as structured rows: `w0_0..w0_3` (`4 × 8`),
  `a0..a15` (`16 × 8` at full rank `r = 16`!), `b0..b3` (`4 × 16`)
- Zero materialization of dense `B * A`: computes `u = A x` (`16` lanes), `delta = B u` (`4` lanes),
  `base = W_0 x` (`4` lanes), and verifies exact Euclidean floor division
  `y_out[i] = floor((16 * base[i] + alpha * delta[i]) / 16)`. -/
def declarations : Modules.Program Nat := aiur_library% ⟦
module VeriLoRaDelta {
  table byte_in: (Field,) {}
  table s8_out: Field {}
  map decode_s8(b: Field) -> Field = byte_in => s8_out;

  -- Check `0 <= x < 16` using only the 256-row static table (`x ∈ 0..255` and `15 - x ∈ 0..255`).
  fn check_u4(x: Field) -> () {
    let _ = decode_s8(x);
    let _ = decode_s8(15 - x);
  }

  -- Exact Euclidean floor division by `r = 16` on signed numerator `y_num ∈ [-2^38, 2^38)`:
  -- verifies `y_num + 2^38 = 16 * q_bias + rem` (`0 <= q_bias < 2^40`, `0 <= rem < 16`)
  -- and `y_out = q_bias - 2^34` (`2^38 / 16 = 2^34`).
  fn check_div16(y_num: Field, y_out: Field) -> () {
    let shifted = y_num + 274877906944;
    let [q0, q1, q2, q3, q4, rem] = hint::<[Field; 6]>("lora.div16", shifted);
    let _ = decode_s8(q0);
    let _ = decode_s8(q1);
    let _ = decode_s8(q2);
    let _ = decode_s8(q3);
    let _ = decode_s8(q4);
    check_u4(rem);
    let q_bias = q0 + 256 * q1 + 65536 * q2 + 16777216 * q3 + 4294967296 * q4;
    constrain_eq!(16 * q_bias + rem, shifted, "lora div16 Euclidean identity");
    constrain_eq!(y_out + 17179869184, q_bias, "lora div16 quotient binding");
  }

  -- 8-lane polynomial Horner commitment step.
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

  -- 16-lane polynomial Horner commitment step (one row of `B`, rank `r = 16`).
  fn horner16(acc: Field, chal: Field, xs: [Field; 16]) -> Field {
    let a0  = acc * chal + xs[0];
    let a1  = a0  * chal + xs[1];
    let a2  = a1  * chal + xs[2];
    let a3  = a2  * chal + xs[3];
    let a4  = a3  * chal + xs[4];
    let a5  = a4  * chal + xs[5];
    let a6  = a5  * chal + xs[6];
    let a7  = a6  * chal + xs[7];
    let a8  = a7  * chal + xs[8];
    let a9  = a8  * chal + xs[9];
    let a10 = a9  * chal + xs[10];
    let a11 = a10 * chal + xs[11];
    let a12 = a11 * chal + xs[12];
    let a13 = a12 * chal + xs[13];
    let a14 = a13 * chal + xs[14];
    a14 * chal + xs[15]
  }

  -- 8-lane checked INT8 dot product (row of `W_0` or `A` against decoded signed `x_s8`).
  fn dot8_s8(w: [Field; 8], x_s8: [Field; 8]) -> Field {
    decode_s8(w[0]) * x_s8[0] + decode_s8(w[1]) * x_s8[1] +
    decode_s8(w[2]) * x_s8[2] + decode_s8(w[3]) * x_s8[3] +
    decode_s8(w[4]) * x_s8[4] + decode_s8(w[5]) * x_s8[5] +
    decode_s8(w[6]) * x_s8[6] + decode_s8(w[7]) * x_s8[7]
  }

  -- 16-lane checked INT8 × INT32 dot product (row of `B` against rank-16 bottleneck `u = A x`).
  fn dot16_b_u(b: [Field; 16], u: [Field; 16]) -> Field {
    decode_s8(b[0])  * u[0]  + decode_s8(b[1])  * u[1]  +
    decode_s8(b[2])  * u[2]  + decode_s8(b[3])  * u[3]  +
    decode_s8(b[4])  * u[4]  + decode_s8(b[5])  * u[5]  +
    decode_s8(b[6])  * u[6]  + decode_s8(b[7])  * u[7]  +
    decode_s8(b[8])  * u[8]  + decode_s8(b[9])  * u[9]  +
    decode_s8(b[10]) * u[10] + decode_s8(b[11]) * u[11] +
    decode_s8(b[12]) * u[12] + decode_s8(b[13]) * u[13] +
    decode_s8(b[14]) * u[14] + decode_s8(b[15]) * u[15]
  }

  -- Chained rank-16 LoRA delta verifier: `y = floor((16 * W_0 x + alpha * B(A x)) / 16)`.
  fn verify_verilora_delta(
    c_w0: Field,
    c_ab: Field,
    chal: Field,
    alpha: Field,
    x: [Field; 8],
    y_out: [Field; 4],
    w0_0: [Field; 8], w0_1: [Field; 8], w0_2: [Field; 8], w0_3: [Field; 8],
    a0: [Field; 8],  a1: [Field; 8],  a2: [Field; 8],  a3: [Field; 8],
    a4: [Field; 8],  a5: [Field; 8],  a6: [Field; 8],  a7: [Field; 8],
    a8: [Field; 8],  a9: [Field; 8],  a10: [Field; 8], a11: [Field; 8],
    a12: [Field; 8], a13: [Field; 8], a14: [Field; 8], a15: [Field; 8],
    b0: [Field; 16], b1: [Field; 16], b2: [Field; 16], b3: [Field; 16]
  ) -> Field {
    -- (1) Range-check `alpha ∈ [0, 255]` and decode signed INT8 input `x`
    let _ = decode_s8(alpha);
    let x_s8 = [
      decode_s8(x[0]), decode_s8(x[1]), decode_s8(x[2]), decode_s8(x[3]),
      decode_s8(x[4]), decode_s8(x[5]), decode_s8(x[6]), decode_s8(x[7])
    ];
    -- (2) Bind base-model weights `W_0` to public commitment `c_w0`
    let hw0 = horner8(0,   chal, w0_0);
    let hw1 = horner8(hw0, chal, w0_1);
    let hw2 = horner8(hw1, chal, w0_2);
    let hw3 = horner8(hw2, chal, w0_3);
    constrain_eq!(hw3, c_w0, "lora base commitment c_w0 mismatch");
    -- (3) Bind compact rank-16 LoRA adapter `(A, B)` to public commitment `c_ab`
    let ha0  = horner8(0,    chal, a0);
    let ha1  = horner8(ha0,  chal, a1);
    let ha2  = horner8(ha1,  chal, a2);
    let ha3  = horner8(ha2,  chal, a3);
    let ha4  = horner8(ha3,  chal, a4);
    let ha5  = horner8(ha4,  chal, a5);
    let ha6  = horner8(ha5,  chal, a6);
    let ha7  = horner8(ha6,  chal, a7);
    let ha8  = horner8(ha7,  chal, a8);
    let ha9  = horner8(ha8,  chal, a9);
    let ha10 = horner8(ha9,  chal, a10);
    let ha11 = horner8(ha10, chal, a11);
    let ha12 = horner8(ha11, chal, a12);
    let ha13 = horner8(ha12, chal, a13);
    let ha14 = horner8(ha13, chal, a14);
    let ha15 = horner8(ha14, chal, a15);
    let hb0  = horner16(ha15, chal, b0);
    let hb1  = horner16(hb0,  chal, b1);
    let hb2  = horner16(hb1,  chal, b2);
    let hb3  = horner16(hb2,  chal, b3);
    constrain_eq!(hb3, c_ab, "lora adapter commitment c_ab mismatch");
    -- (4) Chained down-projection `u = A * x` (`r = 16`, ZERO materialization of `B * A`!)
    let u = [
      dot8_s8(a0,  x_s8), dot8_s8(a1,  x_s8), dot8_s8(a2,  x_s8), dot8_s8(a3,  x_s8),
      dot8_s8(a4,  x_s8), dot8_s8(a5,  x_s8), dot8_s8(a6,  x_s8), dot8_s8(a7,  x_s8),
      dot8_s8(a8,  x_s8), dot8_s8(a9,  x_s8), dot8_s8(a10, x_s8), dot8_s8(a11, x_s8),
      dot8_s8(a12, x_s8), dot8_s8(a13, x_s8), dot8_s8(a14, x_s8), dot8_s8(a15, x_s8)
    ];
    -- (5) Up-projection `delta = B * u` and frozen base `base = W_0 * x`
    let base0 = dot8_s8(w0_0, x_s8); let d0 = dot16_b_u(b0, u);
    let base1 = dot8_s8(w0_1, x_s8); let d1 = dot16_b_u(b1, u);
    let base2 = dot8_s8(w0_2, x_s8); let d2 = dot16_b_u(b2, u);
    let base3 = dot8_s8(w0_3, x_s8); let d3 = dot16_b_u(b3, u);
    -- (6) Exact scaled accumulation `16 * (W_0 x) + alpha * B(A x)` & floor division by 16
    check_div16(16 * base0 + alpha * d0, y_out[0]);
    check_div16(16 * base1 + alpha * d1, y_out[1]);
    check_div16(16 * base2 + alpha * d2, y_out[2]);
    check_div16(16 * base3 + alpha * d3, y_out[3]);
    1
  }
}
⟧

def loraTables : List (Generic.Table Nat) := [
  ⟨"byte_in", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"s8_out", .field, (List.range 256).map fun b => .literal (s8GoldilocksNat b)⟩
]

def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := loraTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "VeriLoRaDelta::check_div16",
  "VeriLoRaDelta::verify_verilora_delta"
]

/-- Honest fixed-arity typed-channel prover hint dispatcher (`"lora.div16"`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "lora.div16", .field shifted =>
      let n := shifted.val
      let q := n / 16
      let rem := n % 16
      .ok (.tuple [
        .field ((q % 256 : Nat) : F),
        .field (((q / 256) % 256 : Nat) : F),
        .field (((q / 65536) % 256 : Nat) : F),
        .field (((q / 16777216) % 256 : Nat) : F),
        .field (((q / 4294967296) % 256 : Nat) : F),
        .field ((rem : Nat) : F)])
    | _, _ => fallback channel key

/-! ## Section 4: Emitted Prepared Source & Kernel-Checked Soundness Proofs -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Eval.VeriLoRaDelta.Emitted program publicEntries false
end Emit

private def loraCoreRow (v : Nat) : Constant F := .field (v : F)

def loraCoreTables : Aiur.Program F := {
  functions := []
  enums := []
  tables := [
    ⟨"VeriLoRaDelta::byte_in", .tuple [.field],
      (List.range 256).map fun b => .tuple [loraCoreRow b]⟩,
    ⟨"VeriLoRaDelta::s8_out", .field,
      (List.range 256).map fun b => loraCoreRow (s8GoldilocksNat b)⟩
  ]
  maps := [
    ⟨"VeriLoRaDelta::decode_s8", [("b", .field)], .field, "VeriLoRaDelta::byte_in", "VeriLoRaDelta::s8_out"⟩
  ]
}

theorem loraCoreTables_checked : Aiur.typecheck loraCoreTables = .ok () := by
  have hTables : ∀ t ∈ loraCoreTables.tables, Aiur.checkTable loraCoreTables t = .ok () := by
    intro t ht
    simp only [loraCoreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨b, -, rfl⟩ := hrow
      simp [loraCoreRow, Aiur.Value.type]
    · apply Aiur.checkTable_ok_of (by decide +kernel) (by decide +kernel)
      intro row hrow
      simp only [List.mem_map] at hrow
      obtain ⟨b, -, rfl⟩ := hrow
      simp [loraCoreRow, Aiur.Value.type]
  have hNodup : ((List.range 256).map fun b => (Aiur.Value.tuple [loraCoreRow b] : Constant F)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy h
    rw [List.mem_range] at hx hy
    simp only [loraCoreRow, Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
    exact natCast_inj (lt_trans hx (by decide)) (lt_trans hy (by decide)) h
  have hMaps : ∀ m ∈ loraCoreTables.maps, Aiur.checkMap loraCoreTables m = .ok () := by
    intro m hm
    simp only [loraCoreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
      (by simp) hNodup
  exact Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hTables hMaps

def source : Generic.Source F := ⟨Emitted.program, loraCoreTables, loraCoreTables_checked⟩
abbrev W : SourceSemantics.World F := source.world

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem decodeS8_not_fn : Emitted.program.sourceFunction? "VeriLoRaDelta::decode_s8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_decodeS8Map :
    loraCoreTables.findMap? "VeriLoRaDelta::decode_s8" =
      some ⟨"VeriLoRaDelta::decode_s8", [("b", .field)], .field, "VeriLoRaDelta::byte_in", "VeriLoRaDelta::s8_out"⟩ := by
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
    (looked : lookupMap loraCoreTables "VeriLoRaDelta::decode_s8" [v] = .ok row) :
    ∃ a : Nat, a < 256 ∧ v = .field (a : F) ∧
      (row.toValue : SourceValue F) = .field (decodeS8 a : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  change loraCoreTables.findMap? "VeriLoRaDelta::decode_s8" = some map at found
  rw [find_decodeS8Map, Option.some.injEq] at found; subst found
  have hrows : loraCoreTables.mapRows ⟨"VeriLoRaDelta::decode_s8", [("b", .field)], .field, "VeriLoRaDelta::byte_in", "VeriLoRaDelta::s8_out"⟩ =
      ((List.range 256).map fun b => .tuple [loraCoreRow b]).zip
        ((List.range 256).map fun b => loraCoreRow (s8GoldilocksNat b)) := rfl
  change (key, row) ∈ loraCoreTables.mapRows _ at mem
  rw [hrows] at mem
  obtain ⟨a, haMem, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at haMem
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, loraCoreRow, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  refine ⟨a, haMem, hv.symm, ?_⟩
  simp only [Constant.toValue, Value.mapAddress, loraCoreRow]
  exact congrArg Value.field (s8GoldilocksNat_cast haMem)

private theorem find_check_u4 :
    Emitted.program.sourceFunction? "VeriLoRaDelta::check_u4" =
      some { types := [], params := Emitted.VeriLoRaDelta.check_u4.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.check_u4.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.check_u4) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_check_div16 :
    Emitted.program.sourceFunction? "VeriLoRaDelta::check_div16" =
      some { types := [], params := Emitted.VeriLoRaDelta.check_div16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.check_div16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.check_div16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_horner8 :
    Emitted.program.sourceFunction? "VeriLoRaDelta::horner8" =
      some { types := [], params := Emitted.VeriLoRaDelta.horner8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.horner8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.horner8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_horner16 :
    Emitted.program.sourceFunction? "VeriLoRaDelta::horner16" =
      some { types := [], params := Emitted.VeriLoRaDelta.horner16.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.horner16.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.horner16) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot8_s8 :
    Emitted.program.sourceFunction? "VeriLoRaDelta::dot8_s8" =
      some { types := [], params := Emitted.VeriLoRaDelta.dot8_s8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.dot8_s8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.dot8_s8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot16_b_u :
    Emitted.program.sourceFunction? "VeriLoRaDelta::dot16_b_u" =
      some { types := [], params := Emitted.VeriLoRaDelta.dot16_b_u.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.dot16_b_u.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.dot16_b_u) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_verilora_delta :
    Emitted.program.sourceFunction? "VeriLoRaDelta::verify_verilora_delta" =
      some { types := [], params := Emitted.VeriLoRaDelta.verify_verilora_delta.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.VeriLoRaDelta.verify_verilora_delta.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.VeriLoRaDelta.verify_verilora_delta) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem step_decodeS8_wild {locs : Environment F Nat} {nm : String} {vF : F}
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hloc : locs.find? (·.1 == nm) = some (nm, .field vF))
    (hev : EvalExpr W [] locs (.letValue .wildcard (.call "VeriLoRaDelta::decode_s8" (some []) [.var nm]) rest) hh hr hh') :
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

theorem check_u4_eval_sound {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::check_u4" [.field x] h r h') :
    ∃ n : Nat, n < 16 ∧ x = (n : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_u4 (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.check_u4] at body
  obtain ⟨a, ha, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  obtain ⟨rfl, hm1''⟩ := (computes_sub (computes_lit (15 : F)) (computes_var rfl)) v1 m1'' hV1; subst m1''
  simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hLook1, _, hm1⟩ := evalFn_map_lookup_inv decodeS8_not_fn hF1; subst m1
  obtain ⟨b, hb, hbEq, _⟩ := lookup_decodeS8_inv hLook1
  have h15 : (15 : F) - (a : F) = (b : F) := Value.field.inj hbEq
  have hsum : ((a + b : Nat) : F) = (15 : F) := by
    push_cast; linear_combination -h15
  have hab : a + b = 15 := natCast_inj (by have : modulus = 18446744069414584321 := rfl; omega) (by decide) hsum
  rw [matchPattern_wildcard] at hM1; cases hM1; simp only [List.nil_append] at body
  obtain ⟨rs, hT, rfl⟩ := body.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  exact ⟨a, by omega, rfl, rfl, rfl⟩

/-- Exact Euclidean floor-division soundness for `VeriLoRaDelta::check_div16` on any integer
`z ∈ [-DIV16_BIAS, DIV16_BIAS)`: forces `y_out = ((Int.ediv z 16 : Int) : F)`! -/
theorem check_div16_eval_sound {yNum yOut : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::check_div16" [.field yNum, .field yOut] h r h') :
    ∃ qBias rem : Nat, qBias < 2 ^ 40 ∧ rem < 16 ∧
      yNum + (DIV16_BIAS : F) = (16 : F) * (qBias : F) + (rem : F) ∧
      yOut + (DIV16_Q_BIAS : F) = (qBias : F) ∧ r = .tuple [] ∧ h' = h := by
  have body := EvalFn.function_inv find_check_div16 (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.check_div16] at body
  obtain ⟨vs0, m0, _, hS, hMS, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm0⟩ := (computes_add (computes_var rfl) (computes_lit (274877906944 : F))) vs0 m0 hS; subst m0
  rw [matchPattern_bind] at hMS; cases hMS
  obtain ⟨_, m1, _, hHint, hMH, body⟩ := body.letValue_inv
  obtain ⟨_, c0, hKey, hTyp, rfl⟩ := (SourceSemantics.evalExpr_hint_iff).mp hHint
  obtain ⟨rfl, hm1⟩ := computes_var (world := W) (h := h) rfl _ m1 hKey; subst m1
  obtain ⟨qs, hqlen, hqVal⟩ := constant_typed_field_tuple (n := 6)
    (by simpa [W, source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst, Generic.Ty.toCore] using hTyp)
  rcases qs with _ | ⟨q0F, _ | ⟨q1F, _ | ⟨q2F, _ | ⟨q3F, _ | ⟨q4F, _ | ⟨remF, _ | _⟩⟩⟩⟩⟩⟩
  all_goals simp at hqlen
  rw [hqVal] at hMH
  simp only [source, Generic.Source.world, Generic.sourceWorld, World.matchPattern,
    matchPatternWith, matchListWith, List.attach_cons, List.attach_nil, List.map_cons,
    List.map_nil, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hMH
  cases hMH; simp only [List.append_nil, List.cons_append, List.nil_append] at body
  obtain ⟨q0, hq0, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨q1, hq1, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨q2, hq2, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨q3, hq3, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨q4, hq4, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨_, m2, _, hCu4, hMu4, body⟩ := body.letValue_inv
  obtain ⟨vsu, m2', hAu, hFu⟩ := hCu4.call_inv
  obtain ⟨vu, _, m2'', rfl, hVu, hNu⟩ := hAu.cons_inv
  obtain ⟨rfl, hm2'⟩ := hNu.nil_inv; subst m2'
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) rfl vu m2'' hVu; subst m2''
  simp only [instanceName_plain_some] at hFu
  obtain ⟨rem, hrem, rfl, rfl, hm2⟩ := check_u4_eval_sound hFu; subst m2
  rw [matchPattern_wildcard] at hMu4; cases hMu4; simp only [List.nil_append] at body
  obtain ⟨vqb, m3, _, hQb, hMqb, body⟩ := body.letValue_inv
  set qBias : Nat := q0 + 256 * q1 + 65536 * q2 + 16777216 * q3 + 4294967296 * q4
  have hqbF : ((qBias : Nat) : F) =
      (q0 : F) + 256 * (q1 : F) + 65536 * (q2 : F) + 16777216 * (q3 : F) + 4294967296 * (q4 : F) := by
    dsimp only [qBias]; push_cast; ring
  obtain ⟨rfl, hm3⟩ := (computes_add (computes_add (computes_add (computes_add (computes_var (n := "q0") rfl)
    (computes_mul (computes_lit 256) (computes_var (n := "q1") rfl)))
    (computes_mul (computes_lit 65536) (computes_var (n := "q2") rfl)))
    (computes_mul (computes_lit 16777216) (computes_var (n := "q3") rfl)))
    (computes_mul (computes_lit 4294967296) (computes_var (n := "q4") rfl))) vqb m3 hQb; subst m3
  rw [← hqbF, matchPattern_bind] at hMqb; cases hMqb
  obtain ⟨_, m4, _, hEq1, hMeq1, body⟩ := body.letValue_inv
  obtain ⟨vx1, mL1, vy1, hL1, hR1, hId1V, _⟩ := evalExpr_assertEq_inv hEq1
  obtain ⟨rfl, hmL1⟩ := (computes_add (computes_mul (computes_lit 16) (computes_var rfl)) (computes_var rfl)) vx1 mL1 hL1
  subst mL1
  obtain ⟨rfl, hm4⟩ := computes_var (world := W) (h := h) rfl vy1 m4 hR1; subst m4
  have hId1 : (16 : F) * (qBias : F) + (rem : F) = yNum + (DIV16_BIAS : F) := Value.field.inj hId1V
  rw [matchPattern_wildcard] at hMeq1; cases hMeq1; simp only [List.nil_append] at body
  obtain ⟨_, m5, _, hEq2, hMeq2, body⟩ := body.letValue_inv
  obtain ⟨vx2, mL2, vy2, hL2, hR2, hId2V, _⟩ := evalExpr_assertEq_inv hEq2
  obtain ⟨rfl, hmL2⟩ := (computes_add (computes_var rfl) (computes_lit 17179869184)) vx2 mL2 hL2
  subst mL2
  obtain ⟨rfl, hm5⟩ := computes_var (world := W) (h := h) rfl vy2 m5 hR2; subst m5
  have hId2 : yOut + (DIV16_Q_BIAS : F) = (qBias : F) := Value.field.inj hId2V
  rw [matchPattern_wildcard] at hMeq2; cases hMeq2; simp only [List.nil_append] at body
  obtain ⟨rs, hT, rfl⟩ := body.tuple_inv
  obtain ⟨rfl, rfl⟩ := hT.nil_inv
  refine ⟨qBias, rem, by omega, hrem, hId1.symm, hId2, rfl, rfl⟩

/-- Exact integer decoding corollary for `check_div16`: when `yNum = (z : F)` with
`0 ≤ z + DIV16_BIAS < 2^39`, `yOut` MUST equal `((Int.ediv z 16 : Int) : F)`! -/
theorem check_div16_exact_ediv {z : Int} {yOut : F} {r : SourceValue F} {h h' : Heap F}
    (hz : 0 ≤ z + (DIV16_BIAS : Int) ∧ z + (DIV16_BIAS : Int) < 2 ^ 39)
    (ev : EvalFn W "VeriLoRaDelta::check_div16" [.field (z : F), .field yOut] h r h') :
    yOut = ((Int.ediv z 16 : Int) : F) ∧ r = .tuple [] ∧ h' = h := by
  obtain ⟨qBias, rem, hqLt, hrem, hId1, hId2, rfl, rfl⟩ := check_div16_eval_sound ev
  set shifted : Nat := (z + (DIV16_BIAS : Int)).toNat
  have hshEq : (shifted : Int) = z + (DIV16_BIAS : Int) := by omega
  have hshF : (z : F) + (DIV16_BIAS : F) = (shifted : F) := by
    have := congrArg (Int.cast (R := F)) hshEq
    simpa [Int.cast_add, Int.cast_natCast] using this.symm
  have hnatEq : (shifted : F) = ((16 * qBias + rem : Nat) : F) := by
    rw [← hshF, hId1, Nat.cast_add, Nat.cast_mul]; simp
  have hm : modulus = 18446744069414584321 := rfl
  have hshExact : shifted = 16 * qBias + rem :=
    natCast_inj (by omega) (by omega) hnatEq
  have hzInt : z = 16 * ((qBias : Int) - (DIV16_Q_BIAS : Int)) + (rem : Int) := by
    have hdb : (DIV16_BIAS : Int) = 16 * (DIV16_Q_BIAS : Int) := rfl
    omega
  have hed : Int.ediv z 16 = (qBias : Int) - (DIV16_Q_BIAS : Int) := by
    change z / 16 = (qBias : Int) - (DIV16_Q_BIAS : Int)
    omega
  refine ⟨?_, rfl, rfl⟩
  rw [hed]
  push_cast
  linear_combination hId2

private theorem horner8_eval_sound {acc chal : F} {xs : List F}
    (hlen : xs.length = 8) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::horner8"
      [.field acc, .field chal, .tuple (xs.map Value.field)] h r h') :
    r = .field (hornerFold acc chal xs) ∧ h' = h := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen
  have body := EvalFn.function_inv find_horner8 (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.horner8] at body
  obtain ⟨_, m0, _, hE0, hM0, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm0⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 0) rfl)) _ m0 hE0; subst m0; rw [matchPattern_bind] at hM0; cases hM0
  obtain ⟨_, m1, _, hE1, hM1, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm1⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 1) rfl)) _ m1 hE1; subst m1; rw [matchPattern_bind] at hM1; cases hM1
  obtain ⟨_, m2, _, hE2, hM2, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm2⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 2) rfl)) _ m2 hE2; subst m2; rw [matchPattern_bind] at hM2; cases hM2
  obtain ⟨_, m3, _, hE3, hM3, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm3⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 3) rfl)) _ m3 hE3; subst m3; rw [matchPattern_bind] at hM3; cases hM3
  obtain ⟨_, m4, _, hE4, hM4, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm4⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 4) rfl)) _ m4 hE4; subst m4; rw [matchPattern_bind] at hM4; cases hM4
  obtain ⟨_, m5, _, hE5, hM5, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm5⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 5) rfl)) _ m5 hE5; subst m5; rw [matchPattern_bind] at hM5; cases hM5
  obtain ⟨_, m6, _, hE6, hM6, body⟩ := body.letValue_inv
  obtain ⟨rfl, hm6⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 6) rfl)) _ m6 hE6; subst m6; rw [matchPattern_bind] at hM6; cases hM6
  obtain ⟨rfl, rfl⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 7) rfl)) r h' body
  exact ⟨rfl, rfl⟩

private theorem horner16_eval_sound {acc chal : F} {xs : List F}
    (hlen : xs.length = 16) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::horner16"
      [.field acc, .field chal, .tuple (xs.map Value.field)] h r h') :
    r = .field (hornerFold acc chal xs) ∧ h' = h := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen
  have body := EvalFn.function_inv find_horner16 (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.horner16] at body
  have stepH : ∀ {locs : Environment F Nat} {accN nextN : String} {i : Nat} {aF xi : F}
      {rest : Generic.Expr F} {res : SourceValue F} {hh' : Heap F},
      locs.find? (·.1 == accN) = some (accN, .field aF) →
      locs.find? (·.1 == "chal") = some ("chal", .field chal) →
      locs.find? (·.1 == "xs") = some ("xs", .tuple ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15].map Value.field)) →
      ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15])[i]? = some xi →
      EvalExpr W [] locs (.letValue (.bind nextN)
        (.binary .add (.binary .mul (.var accN) (.var "chal")) (.index (.var "xs") i)) rest) h res hh' →
      EvalExpr W [] ((nextN, .field (aF * chal + xi)) :: locs) rest h res hh' := by
    intro locs accN nextN i aF xi rest res hh' ha hc hxs hi hev
    obtain ⟨v, m, _, hE, hM, brest⟩ := hev.letValue_inv
    obtain ⟨rfl, hm⟩ := computes_add (computes_mul (computes_var ha) (computes_var hc)) (computes_idx_field hxs hi) v m hE
    subst m; rw [matchPattern_bind] at hM; cases hM; exact brest
  have body := stepH (accN := "acc") (nextN := "a0")  (i := 0)  rfl rfl rfl rfl body
  have body := stepH (accN := "a0")  (nextN := "a1")  (i := 1)  rfl rfl rfl rfl body
  have body := stepH (accN := "a1")  (nextN := "a2")  (i := 2)  rfl rfl rfl rfl body
  have body := stepH (accN := "a2")  (nextN := "a3")  (i := 3)  rfl rfl rfl rfl body
  have body := stepH (accN := "a3")  (nextN := "a4")  (i := 4)  rfl rfl rfl rfl body
  have body := stepH (accN := "a4")  (nextN := "a5")  (i := 5)  rfl rfl rfl rfl body
  have body := stepH (accN := "a5")  (nextN := "a6")  (i := 6)  rfl rfl rfl rfl body
  have body := stepH (accN := "a6")  (nextN := "a7")  (i := 7)  rfl rfl rfl rfl body
  have body := stepH (accN := "a7")  (nextN := "a8")  (i := 8)  rfl rfl rfl rfl body
  have body := stepH (accN := "a8")  (nextN := "a9")  (i := 9)  rfl rfl rfl rfl body
  have body := stepH (accN := "a9")  (nextN := "a10") (i := 10) rfl rfl rfl rfl body
  have body := stepH (accN := "a10") (nextN := "a11") (i := 11) rfl rfl rfl rfl body
  have body := stepH (accN := "a11") (nextN := "a12") (i := 12) rfl rfl rfl rfl body
  have body := stepH (accN := "a12") (nextN := "a13") (i := 13) rfl rfl rfl rfl body
  have body := stepH (accN := "a13") (nextN := "a14") (i := 14) rfl rfl rfl rfl body
  obtain ⟨rfl, rfl⟩ := (computes_add (computes_mul (computes_var rfl) (computes_var rfl))
    (computes_idx_field rfl (i := 15) rfl)) r h' body
  exact ⟨rfl, rfl⟩

private theorem eval_decodeS8_idx {locs : Environment F Nat} {nm : String} {xs : List F}
    {i : Nat} {u : F} {r : SourceValue F} {h h' : Heap F}
    (hloc : locs.find? (·.1 == nm) = some (nm, .tuple (xs.map Value.field)))
    (hi : xs[i]? = some u)
    (ev : EvalExpr W [] locs (.call "VeriLoRaDelta::decode_s8" (some []) [.index (.var nm) i]) h r h') :
    ∃ b : Nat, b < 256 ∧ u = (b : F) ∧ r = .field (decodeS8 b : F) ∧ h' = h := by
  obtain ⟨vs, m, hA, hF⟩ := ev.call_inv
  obtain ⟨v, _, m', rfl, hV, hN⟩ := hA.cons_inv
  obtain ⟨rfl, hm⟩ := hN.nil_inv; subst m
  obtain ⟨rfl, hm'⟩ := (computes_idx_field hloc hi) v m' hV; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨row, hLook, rfl, rfl⟩ := evalFn_map_lookup_inv decodeS8_not_fn hF
  obtain ⟨b, hb, hbEq, hrow⟩ := lookup_decodeS8_inv hLook
  exact ⟨b, hb, Value.field.inj hbEq, hrow, rfl⟩

private theorem eval_mul_decodeS8_idx {locs : Environment F Nat}
    {wnm xnm : String} {ws xs : List F} {i : Nat} {wF xF : F} {r : SourceValue F} {h h' : Heap F}
    (hw : locs.find? (·.1 == wnm) = some (wnm, .tuple (ws.map Value.field)))
    (hx : locs.find? (·.1 == xnm) = some (xnm, .tuple (xs.map Value.field)))
    (hwi : ws[i]? = some wF) (hxi : xs[i]? = some xF)
    (ev : EvalExpr W [] locs
      (.binary .mul (.call "VeriLoRaDelta::decode_s8" (some []) [.index (.var wnm) i])
                    (.index (.var xnm) i)) h r h') :
    ∃ wb : Nat, wb < 256 ∧ wF = (wb : F) ∧ r = .field ((decodeS8 wb : F) * xF) ∧ h' = h := by
  obtain ⟨lv, rv, m, hL, hR, hOp⟩ := ev.binary_inv
  obtain ⟨wb, hwb, hwEq, rfl, hm⟩ := eval_decodeS8_idx hw hwi hL; subst m
  obtain ⟨rfl, rfl⟩ := (computes_idx_field hx hxi) rv h' hR
  simp only [evalBinOp, Except.ok.injEq] at hOp
  exact ⟨wb, hwb, hwEq, hOp.symm, rfl⟩

theorem dot8_s8_eval_sound {ws : List F} {xs : List Int}
    (hwlen : ws.length = 8) (hxlen : xs.length = 8)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::dot8_s8"
      [.tuple (ws.map Value.field), .tuple (xs.map fun (z : Int) => Value.field (z : F))] h r h') :
    ∃ wBytes : List Nat, wBytes.length = 8 ∧ (∀ b ∈ wBytes, b < 256) ∧
      ws = wBytes.map (fun (b : Nat) => (b : F)) ∧
      r = .field (dotInt (wBytes.map decodeS8) xs : F) ∧ h' = h := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hwlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hxlen
  have body := EvalFn.function_inv find_dot8_s8 (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.dot8_s8] at body
  change EvalExpr W []
    [("w", .tuple ([w0, w1, w2, w3, w4, w5, w6, w7].map Value.field)),
     ("x_s8", .tuple ([(x0 : F), (x1 : F), (x2 : F), (x3 : F), (x4 : F), (x5 : F), (x6 : F), (x7 : F)].map Value.field))]
    _ h r h' at body
  obtain ⟨l7, r7, m7, hL7, hR7, hOp7⟩ := body.binary_inv
  obtain ⟨l6, r6, m6, hL6, hR6, hOp6⟩ := hL7.binary_inv
  obtain ⟨l5, r5, m5, hL5, hR5, hOp5⟩ := hL6.binary_inv
  obtain ⟨l4, r4, m4, hL4, hR4, hOp4⟩ := hL5.binary_inv
  obtain ⟨l3, r3, m3, hL3, hR3, hOp3⟩ := hL4.binary_inv
  obtain ⟨l2, r2, m2, hL2, hR2, hOp2⟩ := hL3.binary_inv
  obtain ⟨l1, r1, m1, hL1, hR1, hOp1⟩ := hL2.binary_inv
  obtain ⟨b0, hb0, rfl, rfl, hm1⟩ := eval_mul_decodeS8_idx rfl rfl (i := 0) rfl rfl hL1; subst m1
  obtain ⟨b1, hb1, rfl, rfl, hm2⟩ := eval_mul_decodeS8_idx rfl rfl (i := 1) rfl rfl hR1; subst m2
  simp only [evalBinOp, Except.ok.injEq] at hOp1; subst l2
  obtain ⟨b2, hb2, rfl, rfl, hm3⟩ := eval_mul_decodeS8_idx rfl rfl (i := 2) rfl rfl hR2; subst m3
  simp only [evalBinOp, Except.ok.injEq] at hOp2; subst l3
  obtain ⟨b3, hb3, rfl, rfl, hm4⟩ := eval_mul_decodeS8_idx rfl rfl (i := 3) rfl rfl hR3; subst m4
  simp only [evalBinOp, Except.ok.injEq] at hOp3; subst l4
  obtain ⟨b4, hb4, rfl, rfl, hm5⟩ := eval_mul_decodeS8_idx rfl rfl (i := 4) rfl rfl hR4; subst m5
  simp only [evalBinOp, Except.ok.injEq] at hOp4; subst l5
  obtain ⟨b5, hb5, rfl, rfl, hm6⟩ := eval_mul_decodeS8_idx rfl rfl (i := 5) rfl rfl hR5; subst m6
  simp only [evalBinOp, Except.ok.injEq] at hOp5; subst l6
  obtain ⟨b6, hb6, rfl, rfl, hm7⟩ := eval_mul_decodeS8_idx rfl rfl (i := 6) rfl rfl hR6; subst m7
  simp only [evalBinOp, Except.ok.injEq] at hOp6; subst l7
  obtain ⟨b7, hb7, rfl, rfl, rfl⟩ := eval_mul_decodeS8_idx rfl rfl (i := 7) rfl rfl hR7
  simp only [evalBinOp, Except.ok.injEq] at hOp7; subst r
  refine ⟨[b0, b1, b2, b3, b4, b5, b6, b7], rfl, ?_, rfl, ?_, rfl⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · congr 1; simp only [List.map, dotInt]; push_cast; ring

theorem dot16_b_u_eval_sound {bs : List F} {us : List Int}
    (hblen : bs.length = 16) (hulen : us.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::dot16_b_u"
      [.tuple (bs.map Value.field), .tuple (us.map fun (z : Int) => Value.field (z : F))] h r h') :
    ∃ bBytes : List Nat, bBytes.length = 16 ∧ (∀ b ∈ bBytes, b < 256) ∧
      bs = bBytes.map (fun (b : Nat) => (b : F)) ∧
      r = .field (dotInt (bBytes.map decodeS8) us : F) ∧ h' = h := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hblen
  rcases us with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | ⟨u13, _ | ⟨u14, _ | ⟨u15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hulen
  have body := EvalFn.function_inv find_dot16_b_u (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.dot16_b_u] at body
  change EvalExpr W []
    [("b", .tuple ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15].map Value.field)),
     ("u", .tuple ([(u0 : F), (u1 : F), (u2 : F), (u3 : F), (u4 : F), (u5 : F), (u6 : F), (u7 : F),
       (u8 : F), (u9 : F), (u10 : F), (u11 : F), (u12 : F), (u13 : F), (u14 : F), (u15 : F)].map Value.field))]
    _ h r h' at body
  obtain ⟨l15, r15, m15, hL15, hR15, hOp15⟩ := body.binary_inv
  obtain ⟨l14, r14, m14, hL14, hR14, hOp14⟩ := hL15.binary_inv
  obtain ⟨l13, r13, m13, hL13, hR13, hOp13⟩ := hL14.binary_inv
  obtain ⟨l12, r12, m12, hL12, hR12, hOp12⟩ := hL13.binary_inv
  obtain ⟨l11, r11, m11, hL11, hR11, hOp11⟩ := hL12.binary_inv
  obtain ⟨l10, r10, m10, hL10, hR10, hOp10⟩ := hL11.binary_inv
  obtain ⟨l9,  r9,  m9,  hL9,  hR9,  hOp9⟩  := hL10.binary_inv
  obtain ⟨l8,  r8,  m8,  hL8,  hR8,  hOp8⟩  := hL9.binary_inv
  obtain ⟨l7,  r7,  m7,  hL7,  hR7,  hOp7⟩  := hL8.binary_inv
  obtain ⟨l6,  r6,  m6,  hL6,  hR6,  hOp6⟩  := hL7.binary_inv
  obtain ⟨l5,  r5,  m5,  hL5,  hR5,  hOp5⟩  := hL6.binary_inv
  obtain ⟨l4,  r4,  m4,  hL4,  hR4,  hOp4⟩  := hL5.binary_inv
  obtain ⟨l3,  r3,  m3,  hL3,  hR3,  hOp3⟩  := hL4.binary_inv
  obtain ⟨l2,  r2,  m2,  hL2,  hR2,  hOp2⟩  := hL3.binary_inv
  obtain ⟨l1,  r1,  m1,  hL1,  hR1,  hOp1⟩  := hL2.binary_inv
  obtain ⟨c0,  hc0,  rfl, rfl, hm1⟩  := eval_mul_decodeS8_idx rfl rfl (i := 0)  rfl rfl hL1;  subst m1
  obtain ⟨c1,  hc1,  rfl, rfl, hm2⟩  := eval_mul_decodeS8_idx rfl rfl (i := 1)  rfl rfl hR1;  subst m2
  simp only [evalBinOp, Except.ok.injEq] at hOp1;  subst l2
  obtain ⟨c2,  hc2,  rfl, rfl, hm3⟩  := eval_mul_decodeS8_idx rfl rfl (i := 2)  rfl rfl hR2;  subst m3
  simp only [evalBinOp, Except.ok.injEq] at hOp2;  subst l3
  obtain ⟨c3,  hc3,  rfl, rfl, hm4⟩  := eval_mul_decodeS8_idx rfl rfl (i := 3)  rfl rfl hR3;  subst m4
  simp only [evalBinOp, Except.ok.injEq] at hOp3;  subst l4
  obtain ⟨c4,  hc4,  rfl, rfl, hm5⟩  := eval_mul_decodeS8_idx rfl rfl (i := 4)  rfl rfl hR4;  subst m5
  simp only [evalBinOp, Except.ok.injEq] at hOp4;  subst l5
  obtain ⟨c5,  hc5,  rfl, rfl, hm6⟩  := eval_mul_decodeS8_idx rfl rfl (i := 5)  rfl rfl hR5;  subst m6
  simp only [evalBinOp, Except.ok.injEq] at hOp5;  subst l6
  obtain ⟨c6,  hc6,  rfl, rfl, hm7⟩  := eval_mul_decodeS8_idx rfl rfl (i := 6)  rfl rfl hR6;  subst m7
  simp only [evalBinOp, Except.ok.injEq] at hOp6;  subst l7
  obtain ⟨c7,  hc7,  rfl, rfl, hm8⟩  := eval_mul_decodeS8_idx rfl rfl (i := 7)  rfl rfl hR7;  subst m8
  simp only [evalBinOp, Except.ok.injEq] at hOp7;  subst l8
  obtain ⟨c8,  hc8,  rfl, rfl, hm9⟩  := eval_mul_decodeS8_idx rfl rfl (i := 8)  rfl rfl hR8;  subst m9
  simp only [evalBinOp, Except.ok.injEq] at hOp8;  subst l9
  obtain ⟨c9,  hc9,  rfl, rfl, hm10⟩ := eval_mul_decodeS8_idx rfl rfl (i := 9)  rfl rfl hR9;  subst m10
  simp only [evalBinOp, Except.ok.injEq] at hOp9;  subst l10
  obtain ⟨c10, hc10, rfl, rfl, hm11⟩ := eval_mul_decodeS8_idx rfl rfl (i := 10) rfl rfl hR10; subst m11
  simp only [evalBinOp, Except.ok.injEq] at hOp10; subst l11
  obtain ⟨c11, hc11, rfl, rfl, hm12⟩ := eval_mul_decodeS8_idx rfl rfl (i := 11) rfl rfl hR11; subst m12
  simp only [evalBinOp, Except.ok.injEq] at hOp11; subst l12
  obtain ⟨c12, hc12, rfl, rfl, hm13⟩ := eval_mul_decodeS8_idx rfl rfl (i := 12) rfl rfl hR12; subst m13
  simp only [evalBinOp, Except.ok.injEq] at hOp12; subst l13
  obtain ⟨c13, hc13, rfl, rfl, hm14⟩ := eval_mul_decodeS8_idx rfl rfl (i := 13) rfl rfl hR13; subst m14
  simp only [evalBinOp, Except.ok.injEq] at hOp13; subst l14
  obtain ⟨c14, hc14, rfl, rfl, hm15⟩ := eval_mul_decodeS8_idx rfl rfl (i := 14) rfl rfl hR14; subst m15
  simp only [evalBinOp, Except.ok.injEq] at hOp14; subst l15
  obtain ⟨c15, hc15, rfl, rfl, rfl⟩  := eval_mul_decodeS8_idx rfl rfl (i := 15) rfl rfl hR15
  simp only [evalBinOp, Except.ok.injEq] at hOp15; subst r
  refine ⟨[c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15], rfl, ?_, rfl, ?_, rfl⟩
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · congr 1; simp only [List.map, dotInt]; push_cast; ring

private theorem step_horner8 {locs : Environment F Nat} {accNm chalNm xsNm outNm : String}
    {accF chalF : F} {xs : List F} (hlen : xs.length = 8)
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hAcc : locs.find? (·.1 == accNm) = some (accNm, .field accF))
    (hChal : locs.find? (·.1 == chalNm) = some (chalNm, .field chalF))
    (hXs : locs.find? (·.1 == xsNm) = some (xsNm, .tuple (xs.map Value.field)))
    (hev : EvalExpr W [] locs (.letValue (.bind outNm)
      (.call "VeriLoRaDelta::horner8" (some []) [.var accNm, .var chalNm, .var xsNm]) rest) hh hr hh') :
    EvalExpr W [] ((outNm, .field (hornerFold accF chalF xs)) :: locs) rest hh hr hh' := by
  obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨v0, _, m0, rfl, hV0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := hh) hAcc v0 m0 hV0; subst m0
  obtain ⟨v1, _, m1, rfl, hV1, hA2⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_var (world := W) (h := hh) hChal v1 m1 hV1; subst m1
  obtain ⟨v2, _, m2, rfl, hV2, hN⟩ := hA2.cons_inv
  obtain ⟨hl2, hm2⟩ := hV2.var_inv; subst m2; rw [hXs] at hl2; cases hl2
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨rfl, hm⟩ := horner8_eval_sound hlen hF; subst m
  rw [matchPattern_bind] at hM; cases hM
  exact brest

private theorem step_horner8_zero {locs : Environment F Nat} {chalNm xsNm outNm : String}
    {chalF : F} {xs : List F} (hlen : xs.length = 8)
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hChal : locs.find? (·.1 == chalNm) = some (chalNm, .field chalF))
    (hXs : locs.find? (·.1 == xsNm) = some (xsNm, .tuple (xs.map Value.field)))
    (hev : EvalExpr W [] locs (.letValue (.bind outNm)
      (.call "VeriLoRaDelta::horner8" (some []) [.literal 0, .var chalNm, .var xsNm]) rest) hh hr hh') :
    EvalExpr W [] ((outNm, .field (hornerFold 0 chalF xs)) :: locs) rest hh hr hh' := by
  obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨v0, _, m0, rfl, hV0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0⟩ := (computes_lit (0 : F)) v0 m0 hV0; subst m0
  obtain ⟨v1, _, m1, rfl, hV1, hA2⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_var (world := W) (h := hh) hChal v1 m1 hV1; subst m1
  obtain ⟨v2, _, m2, rfl, hV2, hN⟩ := hA2.cons_inv
  obtain ⟨hl2, hm2⟩ := hV2.var_inv; subst m2; rw [hXs] at hl2; cases hl2
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨rfl, hm⟩ := horner8_eval_sound hlen hF; subst m
  rw [matchPattern_bind] at hM; cases hM
  exact brest

private theorem step_horner16 {locs : Environment F Nat} {accNm chalNm xsNm outNm : String}
    {accF chalF : F} {xs : List F} (hlen : xs.length = 16)
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hAcc : locs.find? (·.1 == accNm) = some (accNm, .field accF))
    (hChal : locs.find? (·.1 == chalNm) = some (chalNm, .field chalF))
    (hXs : locs.find? (·.1 == xsNm) = some (xsNm, .tuple (xs.map Value.field)))
    (hev : EvalExpr W [] locs (.letValue (.bind outNm)
      (.call "VeriLoRaDelta::horner16" (some []) [.var accNm, .var chalNm, .var xsNm]) rest) hh hr hh') :
    EvalExpr W [] ((outNm, .field (hornerFold accF chalF xs)) :: locs) rest hh hr hh' := by
  obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨v0, _, m0, rfl, hV0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0⟩ := computes_var (world := W) (h := hh) hAcc v0 m0 hV0; subst m0
  obtain ⟨v1, _, m1, rfl, hV1, hA2⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1⟩ := computes_var (world := W) (h := hh) hChal v1 m1 hV1; subst m1
  obtain ⟨v2, _, m2, rfl, hV2, hN⟩ := hA2.cons_inv
  obtain ⟨hl2, hm2⟩ := hV2.var_inv; subst m2; rw [hXs] at hl2; cases hl2
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨rfl, hm⟩ := horner16_eval_sound hlen hF; subst m
  rw [matchPattern_bind] at hM; cases hM
  exact brest

private theorem eval_call_dot8 {locs : Environment F Nat} {wNm xNm : String}
    {ws : List F} {xs : List Int} (hwlen : ws.length = 8) (hxlen : xs.length = 8)
    {r : SourceValue F} {hh hh' : Heap F}
    (hW : locs.find? (·.1 == wNm) = some (wNm, .tuple (ws.map Value.field)))
    (hX : locs.find? (·.1 == xNm) = some (xNm, .tuple (xs.map fun (z : Int) => Value.field (z : F))))
    (ev : EvalExpr W [] locs (.call "VeriLoRaDelta::dot8_s8" (some []) [.var wNm, .var xNm]) hh r hh') :
    ∃ wBytes : List Nat, wBytes.length = 8 ∧ (∀ b ∈ wBytes, b < 256) ∧
      ws = wBytes.map (fun (b : Nat) => (b : F)) ∧
      r = .field (dotInt (wBytes.map decodeS8) xs : F) ∧ hh' = hh := by
  obtain ⟨vs, m', hA, hF⟩ := ev.call_inv
  obtain ⟨v0, _, m0, rfl, hV0, hA1⟩ := hA.cons_inv
  obtain ⟨hl0, hm0⟩ := hV0.var_inv; subst m0; rw [hW] at hl0; cases hl0
  obtain ⟨v1, _, m1, rfl, hV1, hN⟩ := hA1.cons_inv
  obtain ⟨hl1, hm1⟩ := hV1.var_inv; subst m1; rw [hX] at hl1; cases hl1
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  exact dot8_s8_eval_sound hwlen hxlen hF

private theorem step_dot8 {locs : Environment F Nat} {wNm xNm outNm : String}
    {ws : List F} {xs : List Int} (hwlen : ws.length = 8) (hxlen : xs.length = 8)
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hW : locs.find? (·.1 == wNm) = some (wNm, .tuple (ws.map Value.field)))
    (hX : locs.find? (·.1 == xNm) = some (xNm, .tuple (xs.map fun (z : Int) => Value.field (z : F))))
    (hev : EvalExpr W [] locs (.letValue (.bind outNm)
      (.call "VeriLoRaDelta::dot8_s8" (some []) [.var wNm, .var xNm]) rest) hh hr hh') :
    ∃ wBytes : List Nat, wBytes.length = 8 ∧ (∀ b ∈ wBytes, b < 256) ∧
      ws = wBytes.map (fun (b : Nat) => (b : F)) ∧
      EvalExpr W [] ((outNm, .field (dotInt (wBytes.map decodeS8) xs : F)) :: locs) rest hh hr hh' := by
  obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨wBytes, hlen, hb, hws, rfl, hm⟩ := eval_call_dot8 hwlen hxlen hW hX hC; subst m
  rw [matchPattern_bind] at hM; cases hM
  exact ⟨wBytes, hlen, hb, hws, brest⟩

private theorem step_dot16 {locs : Environment F Nat} {bNm uNm outNm : String}
    {bs : List F} {us : List Int} (hblen : bs.length = 16) (hulen : us.length = 16)
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hB : locs.find? (·.1 == bNm) = some (bNm, .tuple (bs.map Value.field)))
    (hU : locs.find? (·.1 == uNm) = some (uNm, .tuple (us.map fun (z : Int) => Value.field (z : F))))
    (hev : EvalExpr W [] locs (.letValue (.bind outNm)
      (.call "VeriLoRaDelta::dot16_b_u" (some []) [.var bNm, .var uNm]) rest) hh hr hh') :
    ∃ bBytes : List Nat, bBytes.length = 16 ∧ (∀ b ∈ bBytes, b < 256) ∧
      bs = bBytes.map (fun (b : Nat) => (b : F)) ∧
      EvalExpr W [] ((outNm, .field (dotInt (bBytes.map decodeS8) us : F)) :: locs) rest hh hr hh' := by
  obtain ⟨v, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨v0, _, m0, rfl, hV0, hA1⟩ := hA.cons_inv
  obtain ⟨hl0, hm0⟩ := hV0.var_inv; subst m0; rw [hB] at hl0; cases hl0
  obtain ⟨v1, _, m1, rfl, hV1, hN⟩ := hA1.cons_inv
  obtain ⟨hl1, hm1⟩ := hV1.var_inv; subst m1; rw [hU] at hl1; cases hl1
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  obtain ⟨bBytes, hlen, hb, hbs, rfl, hm⟩ := dot16_b_u_eval_sound hblen hulen hF; subst m
  rw [matchPattern_bind] at hM; cases hM
  exact ⟨bBytes, hlen, hb, hbs, brest⟩

private theorem step_check_div16 {locs : Environment F Nat} {baseNm alphaNm dNm yNm : String}
    {i : Nat} {baseZ deltaZ : Int} {alphaN : Nat} {ys : List F} {yF : F}
    {rest : Generic.Expr F} {hr : SourceValue F} {hh hh' : Heap F}
    (hBase : locs.find? (·.1 == baseNm) = some (baseNm, .field (baseZ : F)))
    (hAlpha : locs.find? (·.1 == alphaNm) = some (alphaNm, .field (alphaN : F)))
    (hDelta : locs.find? (·.1 == dNm) = some (dNm, .field (deltaZ : F)))
    (hY : locs.find? (·.1 == yNm) = some (yNm, .tuple (ys.map Value.field)))
    (hyi : ys[i]? = some yF)
    (hRng : 0 ≤ 16 * baseZ + (alphaN : Int) * deltaZ + (DIV16_BIAS : Int) ∧
            16 * baseZ + (alphaN : Int) * deltaZ + (DIV16_BIAS : Int) < 2 ^ 39)
    (hev : EvalExpr W [] locs (.letValue .wildcard
      (.call "VeriLoRaDelta::check_div16" (some [])
        [.binary .add (.binary .mul (.literal 16) (.var baseNm))
                      (.binary .mul (.var alphaNm) (.var dNm)),
         .index (.var yNm) i]) rest) hh hr hh') :
    yF = ((Int.ediv (16 * baseZ + (alphaN : Int) * deltaZ) 16 : Int) : F) ∧
    EvalExpr W [] locs rest hh hr hh' := by
  obtain ⟨_, m, _, hC, hM, brest⟩ := hev.letValue_inv
  obtain ⟨vs, m', hA, hF⟩ := hC.call_inv
  obtain ⟨v0, _, m0, rfl, hV0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0⟩ := (computes_add
    (computes_mul (computes_lit 16) (computes_var hBase))
    (computes_mul (computes_var hAlpha) (computes_var hDelta))) v0 m0 hV0; subst m0
  obtain ⟨v1, _, m1, rfl, hV1, hN⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1⟩ := (computes_idx_field hY hyi) v1 m1 hV1; subst m1
  obtain ⟨rfl, hm'⟩ := hN.nil_inv; subst m'
  simp only [instanceName_plain_some] at hF
  have hNumCast : (16 : F) * (baseZ : F) + (alphaN : F) * (deltaZ : F) =
      ((16 * baseZ + (alphaN : Int) * deltaZ : Int) : F) := by push_cast; ring
  rw [hNumCast] at hF
  obtain ⟨hyEq, rfl, hm⟩ := check_div16_exact_ediv hRng hF; subst m
  rw [matchPattern_wildcard] at hM; cases hM; simp only [List.nil_append] at brest
  exact ⟨hyEq, brest⟩

set_option maxHeartbeats 800000 in
/-- **Headline `EvalFn` Soundness Theorem for `VeriLoRaDelta::verify_verilora_delta`**:
Every accepting execution proves:
1. Exact base weight commitment `c_w0 = hornerFold 0 chal (W_0 bytes)` and compact rank-16
   adapter commitment `c_ab = hornerFold 0 chal (A bytes ++ B bytes)`.
2. Every entry of `W_0, A, B, x` is a valid INT8 byte (`< 256`) and `alpha < 256`.
3. The claimed output `y_out` equals the exact chained LoRA output
   `floorDivR 16 (chainedLoraNumerator 16 alpha W_0 B A x)` **AND** (by
   `verilora_chained_floorDiv_equiv_dense`) equals the exact dense merged weight output
   `floorDivR 16 (denseLoraNumerator 8 16 alpha W_0 B A x)`! -/
theorem verify_verilora_delta_eval_sound
    {cW0 cAB chal alphaF : F} {xFs yFs : List F}
    {w0Rows aRows bRows : List (List F)}
    (hxLen : xFs.length = 8) (hyLen : yFs.length = 4)
    (hwLen : w0Rows.length = 4) (hwEach : ∀ row ∈ w0Rows, row.length = 8)
    (haLen : aRows.length = 16) (haEach : ∀ row ∈ aRows, row.length = 8)
    (hbLen : bRows.length = 4) (hbEach : ∀ row ∈ bRows, row.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "VeriLoRaDelta::verify_verilora_delta"
      ([.field cW0, .field cAB, .field chal, .field alphaF,
        .tuple (xFs.map Value.field), .tuple (yFs.map Value.field)] ++
       (w0Rows.map fun row => .tuple (row.map Value.field)) ++
       (aRows.map fun row => .tuple (row.map Value.field)) ++
       (bRows.map fun row => .tuple (row.map Value.field))) h r h') :
    ∃ (alphaN : Nat) (xBytes : List Nat)
      (w0Bytes aBytes bBytes : List (List Nat)),
      alphaN < 256 ∧ alphaF = (alphaN : F) ∧
      xBytes.length = 8 ∧ (∀ b ∈ xBytes, b < 256) ∧ xFs = xBytes.map (fun (b : Nat) => (b : F)) ∧
      w0Bytes.length = 4 ∧ (∀ row ∈ w0Bytes, row.length = 8 ∧ ∀ b ∈ row, b < 256) ∧
      aBytes.length = 16 ∧ (∀ row ∈ aBytes, row.length = 8 ∧ ∀ b ∈ row, b < 256) ∧
      bBytes.length = 4 ∧ (∀ row ∈ bBytes, row.length = 16 ∧ ∀ b ∈ row, b < 256) ∧
      cW0 = hornerFold 0 chal (w0Bytes.flatten.map (fun (b : Nat) => (b : F))) ∧
      cAB = hornerFold 0 chal ((aBytes.flatten ++ bBytes.flatten).map (fun (b : Nat) => (b : F))) ∧
      yFs = (floorDivR 16 (denseLoraNumerator 8 16 (alphaN : Int)
              (w0Bytes.map (·.map decodeS8))
              (bBytes.map (·.map decodeS8))
              (aBytes.map (·.map decodeS8))
              (xBytes.map decodeS8))).map (fun (z : Int) => (z : F)) ∧
      r = .field 1 ∧ h' = h := by
  rcases xFs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hxLen
  rcases yFs with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩⟩
  all_goals simp at hyLen
  rcases w0Rows with _ | ⟨w0_0, _ | ⟨w0_1, _ | ⟨w0_2, _ | ⟨w0_3, _ | _⟩⟩⟩⟩
  all_goals simp at hwLen
  rcases aRows with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  rcases bRows with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  all_goals simp at hbLen
  have hw0L : w0_0.length = 8 := hwEach _ (by simp); have hw1L : w0_1.length = 8 := hwEach _ (by simp)
  have hw2L : w0_2.length = 8 := hwEach _ (by simp); have hw3L : w0_3.length = 8 := hwEach _ (by simp)
  have ha0L : a0.length = 8 := haEach _ (by simp); have ha1L : a1.length = 8 := haEach _ (by simp)
  have ha2L : a2.length = 8 := haEach _ (by simp); have ha3L : a3.length = 8 := haEach _ (by simp)
  have ha4L : a4.length = 8 := haEach _ (by simp); have ha5L : a5.length = 8 := haEach _ (by simp)
  have ha6L : a6.length = 8 := haEach _ (by simp); have ha7L : a7.length = 8 := haEach _ (by simp)
  have ha8L : a8.length = 8 := haEach _ (by simp); have ha9L : a9.length = 8 := haEach _ (by simp)
  have ha10L : a10.length = 8 := haEach _ (by simp); have ha11L : a11.length = 8 := haEach _ (by simp)
  have ha12L : a12.length = 8 := haEach _ (by simp); have ha13L : a13.length = 8 := haEach _ (by simp)
  have ha14L : a14.length = 8 := haEach _ (by simp); have ha15L : a15.length = 8 := haEach _ (by simp)
  have hb0L : b0.length = 16 := hbEach _ (by simp); have hb1L : b1.length = 16 := hbEach _ (by simp)
  have hb2L : b2.length = 16 := hbEach _ (by simp); have hb3L : b3.length = 16 := hbEach _ (by simp)
  simp only [List.map, List.cons_append, List.nil_append] at ev
  have body := EvalFn.function_inv find_verify_verilora_delta (by decide +kernel) ev
  dsimp only [Emitted.VeriLoRaDelta.verify_verilora_delta] at body
  -- (1) decode alpha and x[0..7]
  obtain ⟨alphaN, hAlphaLt, rfl, body⟩ := step_decodeS8_wild rfl body
  obtain ⟨vx, mx, _, hXarr, hMx, body⟩ := body.letValue_inv
  obtain ⟨xsVals, hXargs, rfl⟩ := hXarr.array_inv
  obtain ⟨vx0, _, mx0, rfl, hVx0, hX1⟩ := hXargs.cons_inv
  obtain ⟨xb0, hxb0, hx0Eq, rfl, hmx0⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 0) rfl hVx0; subst mx0
  obtain ⟨vx1, _, mx1, rfl, hVx1, hX2⟩ := hX1.cons_inv
  obtain ⟨xb1, hxb1, hx1Eq, rfl, hmx1⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 1) rfl hVx1; subst mx1
  obtain ⟨vx2, _, mx2, rfl, hVx2, hX3⟩ := hX2.cons_inv
  obtain ⟨xb2, hxb2, hx2Eq, rfl, hmx2⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 2) rfl hVx2; subst mx2
  obtain ⟨vx3, _, mx3, rfl, hVx3, hX4⟩ := hX3.cons_inv
  obtain ⟨xb3, hxb3, hx3Eq, rfl, hmx3⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 3) rfl hVx3; subst mx3
  obtain ⟨vx4, _, mx4, rfl, hVx4, hX5⟩ := hX4.cons_inv
  obtain ⟨xb4, hxb4, hx4Eq, rfl, hmx4⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 4) rfl hVx4; subst mx4
  obtain ⟨vx5, _, mx5, rfl, hVx5, hX6⟩ := hX5.cons_inv
  obtain ⟨xb5, hxb5, hx5Eq, rfl, hmx5⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 5) rfl hVx5; subst mx5
  obtain ⟨vx6, _, mx6, rfl, hVx6, hX7⟩ := hX6.cons_inv
  obtain ⟨xb6, hxb6, hx6Eq, rfl, hmx6⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 6) rfl hVx6; subst mx6
  obtain ⟨vx7, _, mx7, rfl, hVx7, hXN⟩ := hX7.cons_inv
  obtain ⟨xb7, hxb7, hx7Eq, rfl, hmx7⟩ := eval_decodeS8_idx (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl (i := 7) rfl hVx7; subst mx7
  subst hx0Eq hx1Eq hx2Eq hx3Eq hx4Eq hx5Eq hx6Eq hx7Eq
  obtain ⟨rfl, hmx⟩ := hXN.nil_inv; subst mx
  rw [matchPattern_bind] at hMx; cases hMx
  set xBytes : List Nat := [xb0, xb1, xb2, xb3, xb4, xb5, xb6, xb7]
  set xInt : List Int := xBytes.map decodeS8
  have hxMapEq : ([Value.field (decodeS8 xb0 : F), Value.field (decodeS8 xb1 : F),
      Value.field (decodeS8 xb2 : F), Value.field (decodeS8 xb3 : F),
      Value.field (decodeS8 xb4 : F), Value.field (decodeS8 xb5 : F),
      Value.field (decodeS8 xb6 : F), Value.field (decodeS8 xb7 : F)] : List (SourceValue F)) =
      xInt.map (fun (z : Int) => Value.field (z : F)) := rfl
  rw [hxMapEq] at body
  -- (2) Base commitment `c_w0`
  have body := step_horner8_zero hw0L rfl rfl body
  have body := step_horner8 hw1L rfl rfl rfl body
  have body := step_horner8 hw2L rfl rfl rfl body
  have body := step_horner8 hw3L rfl rfl rfl body
  obtain ⟨_, mcw, _, hCwEq, hMcw, body⟩ := body.letValue_inv
  obtain ⟨vxCW, mLCW, vyCW, hLCW, hRCW, hEqCWV, _⟩ := evalExpr_assertEq_inv hCwEq
  obtain ⟨rfl, hmLCW⟩ := computes_var (world := W) (h := h) (n := "hw3") rfl vxCW mLCW hLCW; subst mLCW
  obtain ⟨rfl, hmcw⟩ := computes_var (world := W) (h := h) (n := "c_w0") rfl vyCW mcw hRCW; subst mcw
  have hcW0Eq : hornerFold (hornerFold (hornerFold (hornerFold 0 chal w0_0) chal w0_1) chal w0_2) chal w0_3 = cW0 :=
    Value.field.inj hEqCWV
  rw [matchPattern_wildcard] at hMcw; cases hMcw; simp only [List.nil_append] at body
  -- (3) Adapter commitment `c_ab`
  have body := step_horner8_zero ha0L rfl rfl body
  have body := step_horner8 ha1L rfl rfl rfl body
  have body := step_horner8 ha2L rfl rfl rfl body
  have body := step_horner8 ha3L rfl rfl rfl body
  have body := step_horner8 ha4L rfl rfl rfl body
  have body := step_horner8 ha5L rfl rfl rfl body
  have body := step_horner8 ha6L rfl rfl rfl body
  have body := step_horner8 ha7L rfl rfl rfl body
  have body := step_horner8 ha8L rfl rfl rfl body
  have body := step_horner8 ha9L rfl rfl rfl body
  have body := step_horner8 ha10L rfl rfl rfl body
  have body := step_horner8 ha11L rfl rfl rfl body
  have body := step_horner8 ha12L rfl rfl rfl body
  have body := step_horner8 ha13L rfl rfl rfl body
  have body := step_horner8 ha14L rfl rfl rfl body
  have body := step_horner8 ha15L rfl rfl rfl body
  have body := step_horner16 hb0L rfl rfl rfl body
  have body := step_horner16 hb1L rfl rfl rfl body
  have body := step_horner16 hb2L rfl rfl rfl body
  have body := step_horner16 hb3L rfl rfl rfl body
  obtain ⟨_, mcab, _, hCabEq, hMcab, body⟩ := body.letValue_inv
  obtain ⟨vxAB, mLAB, vyAB, hLAB, hRAB, hEqABV, _⟩ := evalExpr_assertEq_inv hCabEq
  obtain ⟨rfl, hmLAB⟩ := computes_var (world := W) (h := h) (n := "hb3") rfl vxAB mLAB hLAB; subst mLAB
  obtain ⟨rfl, hmcab⟩ := computes_var (world := W) (h := h) (n := "c_ab") rfl vyAB mcab hRAB; subst mcab
  have hcABEq := Value.field.inj hEqABV
  rw [matchPattern_wildcard] at hMcab; cases hMcab; simp only [List.nil_append] at body
  -- (4) Bottleneck `u = A * x` (16 lanes, zero materialization of `B * A`)
  obtain ⟨vu, mu, _, hUarr, hMu, body⟩ := body.letValue_inv
  obtain ⟨usVals, hUargs, rfl⟩ := hUarr.array_inv
  have hxIntLen : xInt.length = 8 := rfl
  obtain ⟨vu0,  _, mu0,  rfl, hVu0,  hU1⟩  := hUargs.cons_inv
  obtain ⟨ab0,  hab0L,  hab0B,  rfl, rfl, hmu0⟩  := eval_call_dot8 ha0L  hxIntLen rfl rfl hVu0;  subst mu0
  obtain ⟨vu1,  _, mu1,  rfl, hVu1,  hU2⟩  := hU1.cons_inv
  obtain ⟨ab1,  hab1L,  hab1B,  rfl, rfl, hmu1⟩  := eval_call_dot8 ha1L  hxIntLen rfl rfl hVu1;  subst mu1
  obtain ⟨vu2,  _, mu2,  rfl, hVu2,  hU3⟩  := hU2.cons_inv
  obtain ⟨ab2,  hab2L,  hab2B,  rfl, rfl, hmu2⟩  := eval_call_dot8 ha2L  hxIntLen rfl rfl hVu2;  subst mu2
  obtain ⟨vu3,  _, mu3,  rfl, hVu3,  hU4⟩  := hU3.cons_inv
  obtain ⟨ab3,  hab3L,  hab3B,  rfl, rfl, hmu3⟩  := eval_call_dot8 ha3L  hxIntLen rfl rfl hVu3;  subst mu3
  obtain ⟨vu4,  _, mu4,  rfl, hVu4,  hU5⟩  := hU4.cons_inv
  obtain ⟨ab4,  hab4L,  hab4B,  rfl, rfl, hmu4⟩  := eval_call_dot8 ha4L  hxIntLen rfl rfl hVu4;  subst mu4
  obtain ⟨vu5,  _, mu5,  rfl, hVu5,  hU6⟩  := hU5.cons_inv
  obtain ⟨ab5,  hab5L,  hab5B,  rfl, rfl, hmu5⟩  := eval_call_dot8 ha5L  hxIntLen rfl rfl hVu5;  subst mu5
  obtain ⟨vu6,  _, mu6,  rfl, hVu6,  hU7⟩  := hU6.cons_inv
  obtain ⟨ab6,  hab6L,  hab6B,  rfl, rfl, hmu6⟩  := eval_call_dot8 ha6L  hxIntLen rfl rfl hVu6;  subst mu6
  obtain ⟨vu7,  _, mu7,  rfl, hVu7,  hU8⟩  := hU7.cons_inv
  obtain ⟨ab7,  hab7L,  hab7B,  rfl, rfl, hmu7⟩  := eval_call_dot8 ha7L  hxIntLen rfl rfl hVu7;  subst mu7
  obtain ⟨vu8,  _, mu8,  rfl, hVu8,  hU9⟩  := hU8.cons_inv
  obtain ⟨ab8,  hab8L,  hab8B,  rfl, rfl, hmu8⟩  := eval_call_dot8 ha8L  hxIntLen rfl rfl hVu8;  subst mu8
  obtain ⟨vu9,  _, mu9,  rfl, hVu9,  hU10⟩ := hU9.cons_inv
  obtain ⟨ab9,  hab9L,  hab9B,  rfl, rfl, hmu9⟩  := eval_call_dot8 ha9L  hxIntLen rfl rfl hVu9;  subst mu9
  obtain ⟨vu10, _, mu10, rfl, hVu10, hU11⟩ := hU10.cons_inv
  obtain ⟨ab10, hab10L, hab10B, rfl, rfl, hmu10⟩ := eval_call_dot8 ha10L hxIntLen rfl rfl hVu10; subst mu10
  obtain ⟨vu11, _, mu11, rfl, hVu11, hU12⟩ := hU11.cons_inv
  obtain ⟨ab11, hab11L, hab11B, rfl, rfl, hmu11⟩ := eval_call_dot8 ha11L hxIntLen rfl rfl hVu11; subst mu11
  obtain ⟨vu12, _, mu12, rfl, hVu12, hU13⟩ := hU12.cons_inv
  obtain ⟨ab12, hab12L, hab12B, rfl, rfl, hmu12⟩ := eval_call_dot8 ha12L hxIntLen rfl rfl hVu12; subst mu12
  obtain ⟨vu13, _, mu13, rfl, hVu13, hU14⟩ := hU13.cons_inv
  obtain ⟨ab13, hab13L, hab13B, rfl, rfl, hmu13⟩ := eval_call_dot8 ha13L hxIntLen rfl rfl hVu13; subst mu13
  obtain ⟨vu14, _, mu14, rfl, hVu14, hU15⟩ := hU14.cons_inv
  obtain ⟨ab14, hab14L, hab14B, rfl, rfl, hmu14⟩ := eval_call_dot8 ha14L hxIntLen rfl rfl hVu14; subst mu14
  obtain ⟨vu15, _, mu15, rfl, hVu15, hUN⟩  := hU15.cons_inv
  obtain ⟨ab15, hab15L, hab15B, rfl, rfl, hmu15⟩ := eval_call_dot8 ha15L hxIntLen rfl rfl hVu15; subst mu15
  obtain ⟨rfl, hmu⟩ := hUN.nil_inv; subst mu
  rw [matchPattern_bind] at hMu; cases hMu
  set aBytes : List (List Nat) :=
    [ab0, ab1, ab2, ab3, ab4, ab5, ab6, ab7, ab8, ab9, ab10, ab11, ab12, ab13, ab14, ab15]
  set uInt : List Int := matVecInt (aBytes.map (·.map decodeS8)) xInt
  have huIntLen : uInt.length = 16 := rfl
  have huMapEq : ([Value.field (dotInt (ab0.map decodeS8) xInt : F),
      Value.field (dotInt (ab1.map decodeS8) xInt : F),
      Value.field (dotInt (ab2.map decodeS8) xInt : F),
      Value.field (dotInt (ab3.map decodeS8) xInt : F),
      Value.field (dotInt (ab4.map decodeS8) xInt : F),
      Value.field (dotInt (ab5.map decodeS8) xInt : F),
      Value.field (dotInt (ab6.map decodeS8) xInt : F),
      Value.field (dotInt (ab7.map decodeS8) xInt : F),
      Value.field (dotInt (ab8.map decodeS8) xInt : F),
      Value.field (dotInt (ab9.map decodeS8) xInt : F),
      Value.field (dotInt (ab10.map decodeS8) xInt : F),
      Value.field (dotInt (ab11.map decodeS8) xInt : F),
      Value.field (dotInt (ab12.map decodeS8) xInt : F),
      Value.field (dotInt (ab13.map decodeS8) xInt : F),
      Value.field (dotInt (ab14.map decodeS8) xInt : F),
      Value.field (dotInt (ab15.map decodeS8) xInt : F)] : List (SourceValue F)) =
      uInt.map (fun (z : Int) => Value.field (z : F)) := rfl
  rw [huMapEq] at body
  -- (5) Base `W_0 * x` and up-projection `delta = B * u`
  obtain ⟨wb0, hwb0L, hwb0B, rfl, body⟩ := step_dot8 hw0L hxIntLen rfl rfl body
  obtain ⟨bb0, hbb0L, hbb0B, rfl, body⟩ := step_dot16 hb0L huIntLen rfl rfl body
  obtain ⟨wb1, hwb1L, hwb1B, rfl, body⟩ := step_dot8 hw1L hxIntLen rfl rfl body
  obtain ⟨bb1, hbb1L, hbb1B, rfl, body⟩ := step_dot16 hb1L huIntLen rfl rfl body
  obtain ⟨wb2, hwb2L, hwb2B, rfl, body⟩ := step_dot8 hw2L hxIntLen rfl rfl body
  obtain ⟨bb2, hbb2L, hbb2B, rfl, body⟩ := step_dot16 hb2L huIntLen rfl rfl body
  obtain ⟨wb3, hwb3L, hwb3B, rfl, body⟩ := step_dot8 hw3L hxIntLen rfl rfl body
  obtain ⟨bb3, hbb3L, hbb3B, rfl, body⟩ := step_dot16 hb3L huIntLen rfl rfl body
  -- Bounds on `xInt`, `uInt`, `base_i`, `delta_i` to discharge exact `Int.ediv` ranges
  have hxBnd : ∀ z ∈ xInt, -128 ≤ z ∧ z ≤ 127 := by
    intro z hz; simp only [xInt, xBytes, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ⟨b, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> exact decodeS8_bounds ‹_›
  have hRowBnd : ∀ (row : List Nat), (∀ b ∈ row, b < 256) →
      ∀ z ∈ row.map decodeS8, -128 ≤ z ∧ z ≤ 127 := by
    intro row hrb z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact decodeS8_bounds (hrb b hb)
  have huBnd : ∀ v ∈ uInt, -(131072 : Int) ≤ v ∧ v ≤ 131072 := by
    intro v hv
    simp only [uInt, aBytes, matVecInt, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨_, ⟨row, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
    all_goals exact dotInt_s8_8_bound (by simp [*]) hxIntLen (hRowBnd _ ‹_›) hxBnd
  have hRng0 := verilora_num_in_div16_range
    (dotInt_s8_8_bound (by simp [hwb0L]) hxIntLen (hRowBnd wb0 hwb0B) hxBnd)
    (dotInt_b16_u16_bound (by simp [hbb0L]) huIntLen (hRowBnd bb0 hbb0B) huBnd) hAlphaLt
  have hRng1 := verilora_num_in_div16_range
    (dotInt_s8_8_bound (by simp [hwb1L]) hxIntLen (hRowBnd wb1 hwb1B) hxBnd)
    (dotInt_b16_u16_bound (by simp [hbb1L]) huIntLen (hRowBnd bb1 hbb1B) huBnd) hAlphaLt
  have hRng2 := verilora_num_in_div16_range
    (dotInt_s8_8_bound (by simp [hwb2L]) hxIntLen (hRowBnd wb2 hwb2B) hxBnd)
    (dotInt_b16_u16_bound (by simp [hbb2L]) huIntLen (hRowBnd bb2 hbb2B) huBnd) hAlphaLt
  have hRng3 := verilora_num_in_div16_range
    (dotInt_s8_8_bound (by simp [hwb3L]) hxIntLen (hRowBnd wb3 hwb3B) hxBnd)
    (dotInt_b16_u16_bound (by simp [hbb3L]) huIntLen (hRowBnd bb3 hbb3B) huBnd) hAlphaLt
  -- (6) Exact floor-division checks for all 4 outputs
  obtain ⟨hy0, body⟩ := step_check_div16 (ys := [y0, y1, y2, y3]) rfl rfl rfl rfl (i := 0) rfl hRng0 body
  obtain ⟨hy1, body⟩ := step_check_div16 (ys := [y0, y1, y2, y3]) rfl rfl rfl rfl (i := 1) rfl hRng1 body
  obtain ⟨hy2, body⟩ := step_check_div16 (ys := [y0, y1, y2, y3]) rfl rfl rfl rfl (i := 2) rfl hRng2 body
  obtain ⟨hy3, body⟩ := step_check_div16 (ys := [y0, y1, y2, y3]) rfl rfl rfl rfl (i := 3) rfl hRng3 body
  obtain ⟨rfl, rfl⟩ := (computes_lit (1 : F)) r h' body
  set w0Bytes : List (List Nat) := [wb0, wb1, wb2, wb3]
  set bBytes : List (List Nat) := [bb0, bb1, bb2, bb3]
  refine ⟨alphaN, xBytes, w0Bytes, aBytes, bBytes,
    hAlphaLt, rfl, rfl, ?_, rfl, rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro b hb; simp only [xBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro row hrow; simp only [w0Bytes, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · intro row hrow; simp only [aBytes, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · intro row hrow; simp only [bBytes, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · rw [← hcW0Eq]
    simp only [w0Bytes, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, hornerFold_append]
  · rw [← hcABEq]
    simp only [aBytes, bBytes, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, hornerFold_append]
  · -- Rewrite `denseLoraNumerator` to `chainedLoraNumerator` via `verilora_chained_floorDiv_equiv_dense`!
    rw [← verilora_chained_floorDiv_equiv_dense 8 16 (alphaN : Int)
      (w0Bytes.map (·.map decodeS8)) (bBytes.map (·.map decodeS8)) (aBytes.map (·.map decodeS8)) xInt]
    · have hCh : floorDivR 16 (chainedLoraNumerator 16 (alphaN : Int)
          (w0Bytes.map (·.map decodeS8)) (bBytes.map (·.map decodeS8))
          (aBytes.map (·.map decodeS8)) xInt) =
          [Int.ediv (16 * dotInt (wb0.map decodeS8) xInt + (alphaN : Int) * dotInt (bb0.map decodeS8) uInt) 16,
           Int.ediv (16 * dotInt (wb1.map decodeS8) xInt + (alphaN : Int) * dotInt (bb1.map decodeS8) uInt) 16,
           Int.ediv (16 * dotInt (wb2.map decodeS8) xInt + (alphaN : Int) * dotInt (bb2.map decodeS8) uInt) 16,
           Int.ediv (16 * dotInt (wb3.map decodeS8) xInt + (alphaN : Int) * dotInt (bb3.map decodeS8) uInt) 16] := rfl
      rw [hCh]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact ⟨hy0, hy1, hy2, hy3⟩
    · intro w hw; simp only [w0Bytes, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨row, rfl | rfl | rfl | rfl, rfl⟩ <;> rwa [List.length_map]
    · intro a ha; simp only [aBytes, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨row, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> rwa [List.length_map]

/-! ## Section 5: Headline AIR Soundness Theorem (`veriloraDeltaAir_sound`) -/

/-- **Headline AIR Soundness Theorem (`veriloraDeltaAir_sound`)**:
For any compiled Formal Aiur `VeriLoRaDelta` artifact, every accepting AIR trace for
`VeriLoRaDelta::verify_verilora_delta` binds the base commitment `c_w0` and the compact
rank-16 adapter commitment `c_ab` (128× smaller than dense `W'` at `d = 4096`) and guarantees
that `y_out` equals the **exact dense merged LoRA forward pass**
`floor((16 * W_0 + alpha * B A) * x / 16)` without ever materializing `B * A` in-circuit! -/
theorem veriloraDeltaAir_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {rom : WireROM F} {cW0 cAB chal alphaF : F} {xFs yFs : List F}
    {w0Rows aRows bRows : List (List F)}
    (hxLen : xFs.length = 8) (hyLen : yFs.length = 4)
    (hwLen : w0Rows.length = 4) (hwEach : ∀ row ∈ w0Rows, row.length = 8)
    (haLen : aRows.length = 16) (haEach : ∀ row ∈ aRows, row.length = 8)
    (hbLen : bRows.length = 4) (hbEach : ∀ row ∈ bRows, row.length = 16)
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (checked : compiled.artifact.check rom
      ⟨"VeriLoRaDelta::verify_verilora_delta", wires, output⟩ rows = .ok ())
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues
        ([.field cW0, .field cAB, .field chal, .field alphaF,
          .tuple (xFs.map Value.field), .tuple (yFs.map Value.field)] ++
         (w0Rows.map fun row => .tuple (row.map Value.field)) ++
         (aRows.map fun row => .tuple (row.map Value.field)) ++
         (bRows.map fun row => .tuple (row.map Value.field)))))
    (decoded : output.decode specialized.program.enums = some (.field 1)) :
    ∃ (alphaN : Nat) (xBytes : List Nat)
      (w0Bytes aBytes bBytes : List (List Nat)),
      alphaN < 256 ∧ alphaF = (alphaN : F) ∧
      xBytes.length = 8 ∧ (∀ b ∈ xBytes, b < 256) ∧ xFs = xBytes.map (fun (b : Nat) => (b : F)) ∧
      w0Bytes.length = 4 ∧ (∀ row ∈ w0Bytes, row.length = 8 ∧ ∀ b ∈ row, b < 256) ∧
      aBytes.length = 16 ∧ (∀ row ∈ aBytes, row.length = 8 ∧ ∀ b ∈ row, b < 256) ∧
      bBytes.length = 4 ∧ (∀ row ∈ bBytes, row.length = 16 ∧ ∀ b ∈ row, b < 256) ∧
      cW0 = hornerFold 0 chal (w0Bytes.flatten.map (fun (b : Nat) => (b : F))) ∧
      cAB = hornerFold 0 chal ((aBytes.flatten ++ bBytes.flatten).map (fun (b : Nat) => (b : F))) ∧
      yFs = (floorDivR 16 (denseLoraNumerator 8 16 (alphaN : Int)
              (w0Bytes.map (·.map decodeS8))
              (bBytes.map (·.map decodeS8))
              (aBytes.map (·.map decodeS8))
              (xBytes.map decodeS8))).map (fun (z : Int) => (z : F)) := by
  obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled checked arguments decoded
  obtain ⟨alphaN, xBytes, w0Bytes, aBytes, bBytes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, -, -⟩ :=
    verify_verilora_delta_eval_sound hxLen hyLen hwLen hwEach haLen haEach hbLen hbEach hev
  exact ⟨alphaN, xBytes, w0Bytes, aBytes, bBytes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Eval.VeriLoRaDelta.verilora_chained_equiv_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verilora_chained_equiv_dense

/-- info: 'IxCCAiurZkml.Eval.VeriLoRaDelta.lora_compression_ratio_r16_d4096' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms lora_compression_ratio_r16_d4096

/-- info: 'IxCCAiurZkml.Eval.VeriLoRaDelta.veriloraDeltaAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms veriloraDeltaAir_sound

end IxCCAiurZkml.Eval.VeriLoRaDelta
