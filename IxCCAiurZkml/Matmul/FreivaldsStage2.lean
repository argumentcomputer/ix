import IxCCAiurZkml.Common
import IxCCAiurZkml.Float.Fp8Quire
import IxCCAiurZkml.Matmul.FreivaldsProof
import IxCCAiurZkml.Matmul.Freivalds

/-! # Stage-2 PCS-Pinned `Fp^5` Freivalds Matmul (`IxCCAiurZkml.Matmul.FreivaldsStage2`)

Machine-checked **pure-`Init`** Goldilocks quintic extension field `Fp^5 = Fp[X] / (X^5 - 3)`
soundness proofs + zero-hash executable Formal Aiur circuits for **Stage-2 PCS-Pinned `Fp^5`
Freivalds** matrix multiplication (`INT8 × INT8 → Int32` and `FP8 E4M3FN` quire):

1. **Pure-`Init` `Fp^5` Field & Irreducibility (`x5_sub_3_irreducible`, `Fp5.mul_eq_zero`):**
   - Proves Fermat's little theorem in Goldilocks `Fp` (`fp_pow_pm1`) via finite pigeonhole,
     verifies `3^{(p-1)/5} ≠ 1` and `9^{(p-1)/5} ≠ 1` in the Lean kernel (`decide +kernel`),
     proves `X^5 - 3` has no linear factor (`r^5 ≠ 3`) and no quadratic factor (via the exact
     polynomial identity `v^5 - (u^3 v - 2 u v^2)^2 = (v^2 - 3 u^2 v + u^4)(v^3 - u^2 v^2)`
     forcing `v^5 = 9`), and proves `Fp5 = Fp[X] / (X^5 - 3)` is a field (`Fp5.exists_inv`,
     `Fp5.mul_eq_zero`) via polynomial Euclidean division / Bézout in `Fp[X]`.
2. **Stage-2 `Fp^5` Freivalds Soundness (`stage2_fp5_freivalds_sound`):**
   - Proves over all `p^5` challenges `α ∈ Fp^5` that if `A * B ≠ C`, then at most `N - 1`
     challenges satisfy `A (B r(α)) = C r(α)` where `r(α) = (1, α, ..., α^{N-1})^T ∈ (Fp^5)^N`.
   - For `N ≤ 8192`: `count * 2^306 ≤ p^5` (error `≤ (N - 1) / p^5 < 2^{-306}` in `Fp^5`,
     exceeding 128-bit PQ QROM soundness by `+178` bits!).
   - Combines with `FreivaldsProof.int_matmul_eq_of_mod_p_eq` (`int_stage2_fp5_freivalds_sound`)
     for exact `ℤ` matmul soundness on checked `INT8` (`K ≤ 2^{17}`) and `FP8 E4M3FN` (`K ≤ 2^{27}`).
   - Proves Stage-1 PCS column pinning soundness (`stage1_pin_binding_sound`): any committed
     column polynomial differing from Stage-1 `stage1_matrix_commit` agrees at `z_0 ∈ Fp^5` on
     at most `H - 1` points (`< 2^{-294}` for `H ≤ 2^{25}`).
   - Explicit `#print axioms` fence: EVERY theorem depends strictly on
     `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom `axiom`,
     zero `native_decide`, zero `bv_decide`).
3. **Executable Zero-Hash `FreivaldsStage2` Aiur Circuits (510 Static Table Rows Total):**
   - ZERO online `Blake2bPacked` / `B2M16` hashing of `(A, B, C)` and ZERO 526k `UInt8` tables!
   - Dedicated Stage-1 PCS-bound 8-lane matrix stream chips (`load8_a_int8`, `load8_b_int8`,
     `load8_c_i32`, `load8_a_fp8`, `load8_b_fp8`, `load8_c_i63`) with exact canonical offset
     `off = 8 * t`, `act = 1`, zero `Nil` rows, and exact power-of-two trace heights.
   - Zero-`Nil`-terminator `row_ext5_*` / `row_ay_*` inner loops (`2×` smaller padded height at
     every power-of-two matrix dimension!).
   - Compatible with **unmodified** `Cryptix` `multi-stark` Protocol `v7` (`F9 00`) AND
     **unmodified** Pure-Lean zero-FFI `stark-export verify-v7 --tamper-test`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace IxCCAiurZkml.Matmul.FreivaldsStage2

open IxCCAiurZkml.Matmul.FreivaldsProof

/-! ## Section 1: Pure-`Init` Fermat's Little Theorem in Goldilocks `Fp` -/

private theorem fin_pigeonhole_local :
    ∀ {n m : Nat} (f : Fin n → Fin m), (∀ x y, f x = f y → x = y) → n ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | n + 1, m + 1, f, hinj => by
    let last := f ⟨n, Nat.lt_succ_self n⟩
    let g : Fin n → Fin m := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if hlt : y.val < last.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ last := fun heq => by
          have hidx := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ heq
          have hval : i.val = n := congrArg Fin.val hidx
          omega
        have hvne : y.val ≠ last.val := fun hv => hne (Fin.ext hv)
        omega⟩
    have hginj : ∀ a b : Fin n, g a = g b → a = b := by
      intro a b hab
      have hneA : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val ≠ last.val := fun hv => by
        have hidx := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ (Fin.ext hv)
        have hval : a.val = n := congrArg Fin.val hidx
        omega
      have hneB : (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val ≠ last.val := fun hv => by
        have hidx := hinj ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ (Fin.ext hv)
        have hval : b.val = n := congrArg Fin.val hidx
        omega
      have hv : (g a).val = (g b).val := congrArg Fin.val hab
      dsimp only [g] at hv
      have hfeq : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
          (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val := by
        split at hv <;> split at hv <;> simp at hv <;> omega
      have hidx := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (Fin.ext hfeq)
      exact Fin.ext (congrArg (Fin.val (n := n + 1)) hidx)
    exact Nat.succ_le_succ (fin_pigeonhole_local g hginj)

private theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y, f x = f y → x = y) : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  apply Classical.byContradiction
  intro hnot
  cases n with
  | zero => exact Fin.elim0 y
  | succ m =>
    let g : Fin (m + 1) → Fin m := fun i =>
      let fi := f i
      if hlt : fi.val < y.val then ⟨fi.val, by omega⟩
      else ⟨fi.val - 1, by
        have hne : fi ≠ y := fun heq => hnot ⟨i, heq⟩
        have hvne : fi.val ≠ y.val := fun hv => hne (Fin.ext hv)
        omega⟩
    have hginj : ∀ a b : Fin (m + 1), g a = g b → a = b := by
      intro a b hab
      have hneA : (f a).val ≠ y.val := fun hv => hnot ⟨a, Fin.ext hv⟩
      have hneB : (f b).val ≠ y.val := fun hv => hnot ⟨b, Fin.ext hv⟩
      have hv : (g a).val = (g b).val := congrArg Fin.val hab
      dsimp only [g] at hv
      have hfeq : (f a).val = (f b).val := by
        split at hv <;> split at hv <;> simp at hv <;> omega
      exact hinj a b (Fin.ext hfeq)
    have hle := fin_pigeonhole_local g hginj
    omega

private def prodFinFp : (n : Nat) → (Fin n → Fp) → Fp
  | 0, _ => 1
  | n + 1, f => prodFinFp n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
                f ⟨n, Nat.lt_succ_self n⟩

private theorem prodFinFp_congr : ∀ {n : Nat} {f g : Fin n → Fp},
    (∀ i, f i = g i) → prodFinFp n f = prodFinFp n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [prodFinFp]
    rw [prodFinFp_congr (fun i => h _), h ⟨n, Nat.lt_succ_self n⟩]

private theorem prodFinFp_ne_zero : ∀ (n : Nat) (f : Fin n → Fp),
    (∀ i, f i ≠ 0) → prodFinFp n f ≠ 0
  | 0, _, _ => by
    intro h
    have hv := congrArg Fp.val h
    rw [prodFinFp, Fp.one_val, Fp.zero_val] at hv
    omega
  | n + 1, f, h => by
    simp only [prodFinFp]
    intro h0
    rcases Fp.mul_eq_zero h0 with h1 | h2
    · exact prodFinFp_ne_zero n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _) h1
    · exact h ⟨n, Nat.lt_succ_self n⟩ h2

private theorem prodFinFp_scale (c : Fp) : ∀ (n : Nat) (f : Fin n → Fp),
    prodFinFp n (fun i => c * f i) = c.pow n * prodFinFp n f
  | 0, _ => by simp [prodFinFp, Fp.pow_zero, Fp.one_mul]
  | n + 1, f => by
    simp only [prodFinFp, prodFinFp_scale c n, Fp.pow_succ]
    calc (c.pow n * prodFinFp n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) *
          (c * f ⟨n, Nat.lt_succ_self n⟩)
        = (c.pow n * c) * (prodFinFp n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
            f ⟨n, Nat.lt_succ_self n⟩) := by
          rw [Fp.mul_assoc, ← Fp.mul_assoc (prodFinFp _ _) c, Fp.mul_comm (prodFinFp _ _) c,
              Fp.mul_assoc c, ← Fp.mul_assoc]

private theorem prodFinFp_swap_last : ∀ (n : Nat) (f : Fin (n + 1) → Fp) (k : Fin (n + 1)),
    prodFinFp (n + 1) f =
      f k * prodFinFp n (fun i =>
        f (if i.val = k.val then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
  | 0, f, k => by
    have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hk; simp [prodFinFp, Fp.one_mul, Fp.mul_one]
  | n + 1, f, k => by
    by_cases hkn : k.val = n + 1
    · have hk : k = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hkn
      subst hk
      change prodFinFp (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
          f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = _
      rw [Fp.mul_comm]
      congr 1
      apply prodFinFp_congr
      intro i
      have hne : i.val ≠ n + 1 := by omega
      simp [hne]
    · have hklt : k.val < n + 1 := by omega
      let k' : Fin (n + 1) := ⟨k.val, hklt⟩
      let f' : Fin (n + 1) → Fp := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have ih := prodFinFp_swap_last n f' k'
      have hfk : f' k' = f k := rfl
      rw [hfk] at ih
      simp only [prodFinFp]
      change prodFinFp (n + 1) f' * f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = _
      rw [ih, Fp.mul_assoc]
      congr 1
      let g : Fin (n + 1) → Fp := fun i =>
        f (if i.val = k.val then ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
           else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      change _ = prodFinFp n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * g ⟨n, Nat.lt_succ_self n⟩
      by_cases hkn0 : k.val = n
      · have hgn : g ⟨n, Nat.lt_succ_self n⟩ = f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
          dsimp [g]; simp [hkn0]
        rw [hgn]
        congr 1
        apply prodFinFp_congr
        intro i
        have hne : i.val ≠ k.val := by omega
        dsimp [g, f', k']
        simp [hne]
      · have hgn : g ⟨n, Nat.lt_succ_self n⟩ = f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := by
          dsimp [g]; simp [Ne.symm hkn0]
        rw [hgn]
        have hkltn : k.val < n := by omega
        let g' : Fin n → Fp := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hswap_gen : ∀ (m : Nat) (h1 h2 : Fin m → Fp) (idx : Fin m) (x y : Fp),
            h1 idx = x → h2 idx = y → (∀ i, i ≠ idx → h1 i = h2 i) →
            prodFinFp m h1 * y = prodFinFp m h2 * x := by
          intro m
          induction m with
          | zero => intro _ _ idx; exact Fin.elim0 idx
          | succ m' ihm =>
            intro h1 h2 idx x y h1i h2i hrest
            simp only [prodFinFp]
            by_cases hlast : idx.val = m'
            · have heq : idx = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext hlast
              subst heq
              have hpref : prodFinFp m' (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                  prodFinFp m' (fun i => h2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
                apply prodFinFp_congr; intro i
                exact hrest _ (fun h => by
                  have hv : i.val = m' := congrArg (Fin.val (n := m' + 1)) h
                  omega)
              rw [h1i, h2i, hpref, Fp.mul_assoc, Fp.mul_comm x y, ← Fp.mul_assoc]
            · have hlt : idx.val < m' := by omega
              have hlastEq : h1 ⟨m', Nat.lt_succ_self m'⟩ = h2 ⟨m', Nat.lt_succ_self m'⟩ :=
                hrest _ (fun h => hlast (congrArg (Fin.val (n := m' + 1)) h).symm)
              have hih := ihm
                (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                (fun i => h2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                ⟨idx.val, hlt⟩ x y h1i h2i (fun i hne =>
                  hrest _ (fun h => hne (Fin.ext (congrArg (Fin.val (n := m' + 1)) h))))
              rw [hlastEq]
              calc (prodFinFp m' (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * h2 ⟨m', Nat.lt_succ_self m'⟩) * y
                  = (prodFinFp m' (fun i => h1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * y) * h2 ⟨m', Nat.lt_succ_self m'⟩ := by
                    rw [Fp.mul_assoc, Fp.mul_comm (h2 _) y, ← Fp.mul_assoc]
                _ = (prodFinFp m' (fun i => h2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * x) * h2 ⟨m', Nat.lt_succ_self m'⟩ := by
                    rw [hih]
                _ = (prodFinFp m' (fun i => h2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * h2 ⟨m', Nat.lt_succ_self m'⟩) * x := by
                    rw [Fp.mul_assoc, Fp.mul_comm x (h2 _), ← Fp.mul_assoc]
        exact hswap_gen n
          (fun i => f' (if i.val = k'.val then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          g' ⟨k.val, hkltn⟩ (f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
          (by dsimp [f', k']; simp)
          (by dsimp [g', g]; simp)
          (fun i hne => by
            have hvne : i.val ≠ k.val := fun hv => hne (Fin.ext hv)
            dsimp [f', k', g', g]; simp [hvne])

private theorem prodFinFp_perm : ∀ (n : Nat) (f : Fin n → Fp) (σ : Fin n → Fin n),
    (∀ x y, σ x = σ y → x = y) → prodFinFp n (fun i => f (σ i)) = prodFinFp n f
  | 0, _, _, _ => rfl
  | n + 1, f, σ, hinj => by
    obtain ⟨k, hk⟩ := fin_surj_of_inj σ hinj ⟨n, Nat.lt_succ_self n⟩
    rw [prodFinFp_swap_last n (fun i => f (σ i)) k, hk]
    simp only [prodFinFp]
    rw [Fp.mul_comm (f ⟨n, Nat.lt_succ_self n⟩)]
    congr 1
    let τ : Fin n → Fin n := fun i =>
      let j : Fin (n + 1) := if i.val = k.val then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : j ≠ k := by
        dsimp [j]
        by_cases hik : i.val = k.val
        · simp only [hik, ↓reduceIte]
          intro heq
          have : n = k.val := congrArg Fin.val heq
          omega
        · simp only [hik, ↓reduceIte]
          intro heq
          exact hik (congrArg Fin.val heq)
      have hσne : (σ j).val ≠ n := fun hv => hne (hinj j k (by rw [hk]; exact Fin.ext hv))
      ⟨(σ j).val, by have := (σ j).isLt; omega⟩
    have hτinj : ∀ a b : Fin n, τ a = τ b → a = b := by
      intro a b hab
      have hv : (τ a).val = (τ b).val := congrArg Fin.val hab
      dsimp only [τ] at hv
      have hjeq := hinj _ _ (Fin.ext hv)
      have hjv := congrArg Fin.val hjeq
      by_cases ha : a.val = k.val <;> by_cases hb : b.val = k.val
      · exact Fin.ext (by omega)
      · simp [ha, hb] at hjv; omega
      · simp [ha, hb] at hjv; omega
      · simp [ha, hb] at hjv; exact Fin.ext hjv
    have heq : prodFinFp n (fun i => f (σ (if i.val = k.val then ⟨n, Nat.lt_succ_self n⟩ else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) =
        prodFinFp n (fun i => f ⟨(τ i).val, Nat.lt_succ_of_lt (τ i).isLt⟩) := by
      apply prodFinFp_congr; intro _; rfl
    rw [heq]
    exact prodFinFp_perm n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) τ hτinj

/-- Every nonzero element of Goldilocks `Fp` has a multiplicative inverse (pure-`Init`). -/
theorem fp_exists_inv {a : Fp} (ha : a ≠ 0) : ∃ b : Fp, a * b = 1 := by
  let f : Fin goldilocksP → Fin goldilocksP := fun x =>
    let p := a * ⟨x.val, x.isLt⟩
    ⟨p.val, p.isLt⟩
  have hinj : ∀ x y : Fin goldilocksP, f x = f y → x = y := by
    intro x y hxy
    have hfp : a * (⟨x.val, x.isLt⟩ : Fp) = a * (⟨y.val, y.isLt⟩ : Fp) :=
      Fp.ext (congrArg Fin.val hxy)
    have hsub : a * ((⟨x.val, x.isLt⟩ : Fp) - ⟨y.val, y.isLt⟩) = 0 := by
      rw [Fp.mul_sub, hfp, Fp.sub_self]
    rcases Fp.mul_eq_zero hsub with ha0 | hxy0
    · exact absurd ha0 ha
    · exact Fin.ext (congrArg Fp.val (Fp.sub_eq_zero.mp hxy0))
  obtain ⟨x, hx⟩ := fin_surj_of_inj f hinj ⟨1, by decide⟩
  exact ⟨⟨x.val, x.isLt⟩, Fp.ext (congrArg Fin.val hx)⟩

noncomputable def fpInv (a : Fp) : Fp :=
  if h : a = 0 then 0 else Classical.choose (fp_exists_inv h)

theorem fp_mul_inv {a : Fp} (ha : a ≠ 0) : a * fpInv a = 1 := by
  unfold fpInv; simp only [ha, ↓reduceDIte]; exact Classical.choose_spec (fp_exists_inv ha)

theorem fp_inv_mul {a : Fp} (ha : a ≠ 0) : fpInv a * a = 1 := by
  rw [Fp.mul_comm]; exact fp_mul_inv ha

/-- **Fermat's Little Theorem in Goldilocks `Fp` (pure-`Init`):** `a^{p-1} = 1` for all `a ≠ 0`. -/
theorem fp_pow_pm1 {a : Fp} (ha : a ≠ 0) : a.pow (goldilocksP - 1) = 1 := by
  let nz : Fin (goldilocksP - 1) → Fp := fun i => ⟨i.val + 1, by omega⟩
  have hnz : ∀ i, nz i ≠ 0 := fun i h0 => by
    have hv := congrArg Fp.val h0
    simp [nz] at hv
  let σ : Fin (goldilocksP - 1) → Fin (goldilocksP - 1) := fun i =>
    let p := a * nz i
    have hp0 : p ≠ 0 := fun h0 => by
      rcases Fp.mul_eq_zero h0 with h1 | h2
      · exact ha h1
      · exact hnz i h2
    have hpPos : 0 < p.val := by
      apply Classical.byContradiction
      intro hle
      exact hp0 (Fp.ext (by rw [Fp.zero_val]; omega))
    ⟨p.val - 1, by have := p.isLt; omega⟩
  have hσ_eq : ∀ i, nz (σ i) = a * nz i := by
    intro i
    apply Fp.ext
    have hp0 : a * nz i ≠ 0 := fun h0 => by
      rcases Fp.mul_eq_zero h0 with h1 | h2
      · exact ha h1
      · exact hnz i h2
    have hpPos : 0 < (a * nz i).val := by
      apply Classical.byContradiction; intro hle; exact hp0 (Fp.ext (by rw [Fp.zero_val]; omega))
    change ((a * nz i).val - 1) + 1 = (a * nz i).val
    omega
  have hσ_inj : ∀ x y, σ x = σ y → x = y := by
    intro x y hxy
    have hmul : a * nz x = a * nz y := by rw [← hσ_eq x, ← hσ_eq y, hxy]
    have hsub : a * (nz x - nz y) = 0 := by rw [Fp.mul_sub, hmul, Fp.sub_self]
    rcases Fp.mul_eq_zero hsub with h1 | h2
    · exact absurd h1 ha
    · have hv : (nz x).val = (nz y).val := congrArg Fp.val (Fp.sub_eq_zero.mp h2)
      dsimp [nz] at hv
      exact Fin.ext (by omega)
  have hperm := prodFinFp_perm (goldilocksP - 1) nz σ hσ_inj
  have hrew : prodFinFp (goldilocksP - 1) (fun i => nz (σ i)) =
      prodFinFp (goldilocksP - 1) (fun i => a * nz i) := prodFinFp_congr hσ_eq
  rw [hrew, prodFinFp_scale] at hperm
  have hPnz : prodFinFp (goldilocksP - 1) nz ≠ 0 := prodFinFp_ne_zero _ nz hnz
  have hsub : (a.pow (goldilocksP - 1) - 1) * prodFinFp (goldilocksP - 1) nz = 0 := by
    rw [Fp.sub_mul, Fp.one_mul, hperm, Fp.sub_self]
  rcases Fp.mul_eq_zero hsub with h1 | h2
  · exact Fp.sub_eq_zero.mp h1
  · exact absurd h2 hPnz

private theorem fp_pow_add (a : Fp) (m : Nat) : ∀ n : Nat, a.pow (m + n) = a.pow m * a.pow n
  | 0 => by simp [Fp.pow_zero, Fp.mul_one]
  | n + 1 => by
    rw [Nat.add_succ, Fp.pow_succ, Fp.pow_succ, fp_pow_add a m n, Fp.mul_assoc]

private theorem fp_pow_mul (a : Fp) (m : Nat) : ∀ n : Nat, a.pow (m * n) = (a.pow m).pow n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, fp_pow_add, Fp.pow_succ, fp_pow_mul a m n]

private theorem fp_pow_eq_powModAux : ∀ (fuel : Nat) (a : Fp) (n : Nat), n < 2 ^ fuel →
    (a.pow n).val = powModAux fuel a.val n goldilocksP
  | 0, a, n, h => by
    have hn : n = 0 := by omega
    subst hn
    simp [Fp.pow_zero, powModAux, Fp.one_val, Nat.mod_eq_of_lt (by decide : 1 < goldilocksP)]
  | fuel + 1, a, n, h => by
    unfold powModAux
    by_cases hn : n = 0
    · subst hn
      simp [Fp.pow_zero, Fp.one_val, Nat.mod_eq_of_lt (by decide : 1 < goldilocksP)]
    · simp only [hn, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
      have ih := fp_pow_eq_powModAux fuel a (n / 2) hdiv
      have hsq : (a.pow (2 * (n / 2))).val =
          (powModAux fuel a.val (n / 2) goldilocksP * powModAux fuel a.val (n / 2) goldilocksP) % goldilocksP := by
        rw [show 2 * (n / 2) = n / 2 + n / 2 by omega, fp_pow_add, Fp.mul_val, ih]
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hnEq : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [hnEq]
        rw [Fp.pow_succ, Fp.mul_val, hsq, Nat.mod_eq_of_lt a.isLt]
      · simp only [hodd, ↓reduceIte]
        have hnEq : n = 2 * (n / 2) := by omega
        conv_lhs => rw [hnEq]
        rw [hsq]

private theorem fp_pow_eq_powMod (a : Fp) (n : Nat) (h : n < 2 ^ 65) :
    (a.pow n).val = powMod a.val n goldilocksP :=
  fp_pow_eq_powModAux 65 a n h

private theorem non_res_3_fifth : powMod 3 ((goldilocksP - 1) / 5) goldilocksP ≠ 1 := by
  decide +kernel

private theorem non_res_9_fifth : powMod 9 ((goldilocksP - 1) / 5) goldilocksP ≠ 1 := by
  decide +kernel

private theorem five_mul_div5 : 5 * ((goldilocksP - 1) / 5) = goldilocksP - 1 := by decide

/-- `3` has no 5th root in Goldilocks `Fp`. -/
theorem no_fifth_root_3 : ∀ r : Fp, r.pow 5 ≠ 3 := by
  intro r hr
  have hrnz : r ≠ 0 := by
    intro h0; subst h0
    have hv := congrArg Fp.val hr
    have h05 : ((0 : Fp).pow 5).val = 0 := by decide
    have h3 : (3 : Fp).val = 3 := by decide
    omega
  have h1 : (3 : Fp).pow ((goldilocksP - 1) / 5) = 1 := by
    rw [← hr, ← fp_pow_mul, five_mul_div5, fp_pow_pm1 hrnz]
  have hv := congrArg Fp.val h1
  rw [fp_pow_eq_powMod (3 : Fp) ((goldilocksP - 1) / 5) (by decide)] at hv
  have h3v : (3 : Fp).val = 3 := by decide
  rw [h3v, Fp.one_val] at hv
  exact non_res_3_fifth hv

/-- `9` has no 5th root in Goldilocks `Fp`. -/
theorem no_fifth_root_9 : ∀ v : Fp, v.pow 5 ≠ 9 := by
  intro v hv5
  have hvnz : v ≠ 0 := by
    intro h0; subst h0
    have hv := congrArg Fp.val hv5
    have h05 : ((0 : Fp).pow 5).val = 0 := by decide
    have h9 : (9 : Fp).val = 9 := by decide
    omega
  have h1 : (9 : Fp).pow ((goldilocksP - 1) / 5) = 1 := by
    rw [← hv5, ← fp_pow_mul, five_mul_div5, fp_pow_pm1 hvnz]
  have hv := congrArg Fp.val h1
  rw [fp_pow_eq_powMod (9 : Fp) ((goldilocksP - 1) / 5) (by decide)] at hv
  have h9v : (9 : Fp).val = 9 := by decide
  rw [h9v, Fp.one_val] at hv
  exact non_res_9_fifth hv

/-! ## Section 2: Pure-`Init` Quintic Extension Field `Fp5 = Fp[X] / (X^5 - 3)` -/

/-- Goldilocks quintic extension field `Fp^5 = Fp[X] / (X^5 - 3)` (`|Fp^5| = p^5 ≈ 2^320`),
matching `multi-stark`'s `ExtVal5` and `Cryptix.CertiFRI.P3.GoldilocksExt5` bit-for-bit. -/
structure Fp5 where
  c0 : Fp
  c1 : Fp
  c2 : Fp
  c3 : Fp
  c4 : Fp
  deriving DecidableEq, Repr

namespace Fp5

def zero : Fp5 := ⟨0, 0, 0, 0, 0⟩
def one : Fp5 := ⟨1, 0, 0, 0, 0⟩

/-- Embed a base-field scalar `x ∈ Fp` into `Fp^5`. -/
def embed (x : Fp) : Fp5 := ⟨x, 0, 0, 0, 0⟩

def add (a b : Fp5) : Fp5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def neg (a : Fp5) : Fp5 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩

def sub (a b : Fp5) : Fp5 := add a (neg b)

/-- Multiplication modulo `X^5 - 3` (identical to `FreivaldsCore::ext5_mul` and `multi-stark` `ExtVal5`). -/
def mul (a b : Fp5) : Fp5 :=
  let w : Fp := 3
  ⟨a.c0 * b.c0 + w * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + w * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + w * (a.c3 * b.c4 + a.c4 * b.c3),
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + w * (a.c4 * b.c4),
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

/-- Scalar-times-`Fp5` multiplication (`5` base multiplications). -/
def scale (s : Fp) (a : Fp5) : Fp5 :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4⟩

def pow (a : Fp5) : Nat → Fp5
  | 0 => one
  | n + 1 => mul (pow a n) a

instance : Zero Fp5 := ⟨zero⟩
instance : One Fp5 := ⟨one⟩
instance : Add Fp5 := ⟨add⟩
instance : Neg Fp5 := ⟨neg⟩
instance : Sub Fp5 := ⟨sub⟩
instance : Mul Fp5 := ⟨mul⟩
instance : Inhabited Fp5 := ⟨zero⟩

def toPoly (a : Fp5) : List Fp := [a.c0, a.c1, a.c2, a.c3, a.c4]

def mulX (a : Fp5) : Fp5 := ⟨(3 : Fp) * a.c4, a.c0, a.c1, a.c2, a.c3⟩

def ofPoly : List Fp → Fp5
  | [] => zero
  | c :: rest => add (embed c) (mulX (ofPoly rest))

theorem ext {a b : Fp5} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

theorem add_comm (a b : Fp5) : a + b = b + a :=
  ext (Fp.add_comm _ _) (Fp.add_comm _ _) (Fp.add_comm _ _) (Fp.add_comm _ _) (Fp.add_comm _ _)

theorem add_assoc (a b c : Fp5) : (a + b) + c = a + (b + c) :=
  ext (Fp.add_assoc _ _ _) (Fp.add_assoc _ _ _) (Fp.add_assoc _ _ _) (Fp.add_assoc _ _ _) (Fp.add_assoc _ _ _)

theorem zero_add (a : Fp5) : 0 + a = a :=
  ext (Fp.zero_add _) (Fp.zero_add _) (Fp.zero_add _) (Fp.zero_add _) (Fp.zero_add _)

theorem add_zero (a : Fp5) : a + 0 = a :=
  ext (Fp.add_zero _) (Fp.add_zero _) (Fp.add_zero _) (Fp.add_zero _) (Fp.add_zero _)

theorem add_neg_cancel (a : Fp5) : a + (-a) = 0 :=
  ext (Fp.add_neg_cancel _) (Fp.add_neg_cancel _) (Fp.add_neg_cancel _) (Fp.add_neg_cancel _) (Fp.add_neg_cancel _)

theorem neg_add_cancel (a : Fp5) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Fp5) : a - b = a + (-b) := rfl
theorem sub_self (a : Fp5) : a - a = 0 := add_neg_cancel a

theorem sub_eq_zero {a b : Fp5} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + ((-b) + b) := by rw [neg_add_cancel]
      _ = (a + (-b)) + b := (add_assoc a (-b) b).symm
      _ = 0 + b := by rw [← sub_eq_add_neg, h]
      _ = b := zero_add b
  · rintro rfl; exact sub_self a

theorem neg_add (a b : Fp5) : -(a + b) = (-a) + (-b) :=
  ext (Fp.neg_add _ _) (Fp.neg_add _ _) (Fp.neg_add _ _) (Fp.neg_add _ _) (Fp.neg_add _ _)

theorem embed_zero : embed 0 = 0 := rfl
theorem embed_one : embed 1 = 1 := rfl
theorem embed_add (x y : Fp) : embed (x + y) = embed x + embed y :=
  ext rfl (Fp.add_zero 0).symm (Fp.add_zero 0).symm (Fp.add_zero 0).symm (Fp.add_zero 0).symm
theorem embed_sub (x y : Fp) : embed (x - y) = embed x - embed y :=
  ext rfl (Fp.sub_self 0).symm (Fp.sub_self 0).symm (Fp.sub_self 0).symm (Fp.sub_self 0).symm

private theorem zero_eq : zero = (0 : Fp5) := rfl
private theorem one_eq : one = (1 : Fp5) := rfl
private theorem add_eq (a b : Fp5) : a + b = add a b := rfl
private theorem mul_eq (a b : Fp5) : a * b = mul a b := rfl
private theorem zero_c0 : (0 : Fp5).c0 = 0 := rfl
private theorem zero_c1 : (0 : Fp5).c1 = 0 := rfl
private theorem zero_c2 : (0 : Fp5).c2 = 0 := rfl
private theorem zero_c3 : (0 : Fp5).c3 = 0 := rfl
private theorem zero_c4 : (0 : Fp5).c4 = 0 := rfl

theorem embed_mul (x y : Fp) : embed (x * y) = embed x * embed y := by
  rw [mul_eq]; apply ext <;> simp [embed, mul, Fp.zero_mul, Fp.mul_zero, Fp.add_zero]

theorem embed_mul_eq_scale (s : Fp) (a : Fp5) : embed s * a = scale s a := by
  rw [mul_eq]; apply ext <;> simp [embed, scale, mul, Fp.zero_mul, Fp.mul_zero, Fp.add_zero]

theorem mul_zero (a : Fp5) : a * 0 = 0 := by
  rw [mul_eq]; apply ext <;> simp [mul, zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, Fp.mul_zero, Fp.add_zero]

theorem zero_mul (a : Fp5) : 0 * a = 0 := by
  rw [mul_eq]; apply ext <;> simp [mul, zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, Fp.zero_mul, Fp.mul_zero, Fp.add_zero]

theorem one_mul (a : Fp5) : 1 * a = a := by
  rw [mul_eq, ← one_eq]; apply ext <;> simp [mul, one, Fp.one_mul, Fp.zero_mul, Fp.mul_zero, Fp.add_zero]

theorem mul_one (a : Fp5) : a * 1 = a := by
  rw [mul_eq, ← one_eq]; apply ext <;> simp [mul, one, Fp.mul_one, Fp.mul_zero, Fp.add_zero, Fp.zero_add]

private theorem fp_add4_perm (x1 x2 x3 x4 : Fp) :
    ((x1 + x2) + x3) + x4 = ((x4 + x3) + x2) + x1 := by
  calc ((x1 + x2) + x3) + x4 = x4 + ((x1 + x2) + x3) := Fp.add_comm _ _
    _ = x4 + (x3 + (x1 + x2)) := by rw [Fp.add_comm (x1 + x2) x3]
    _ = (x4 + x3) + (x1 + x2) := (Fp.add_assoc _ _ _).symm
    _ = (x4 + x3) + (x2 + x1) := by rw [Fp.add_comm x1 x2]
    _ = ((x4 + x3) + x2) + x1 := (Fp.add_assoc _ _ _).symm

private theorem fp_add3_perm (x1 x2 x3 : Fp) :
    (x1 + x2) + x3 = (x3 + x2) + x1 := by
  calc (x1 + x2) + x3 = x3 + (x1 + x2) := Fp.add_comm _ _
    _ = x3 + (x2 + x1) := by rw [Fp.add_comm x1 x2]
    _ = (x3 + x2) + x1 := (Fp.add_assoc _ _ _).symm

private theorem fp_add5_perm (x1 x2 x3 x4 x5 : Fp) :
    (((x1 + x2) + x3) + x4) + x5 = (((x5 + x4) + x3) + x2) + x1 := by
  calc (((x1 + x2) + x3) + x4) + x5
      = x5 + (((x1 + x2) + x3) + x4) := Fp.add_comm _ _
    _ = x5 + (((x4 + x3) + x2) + x1) := by rw [fp_add4_perm]
    _ = (x5 + ((x4 + x3) + x2)) + x1 := (Fp.add_assoc _ _ _).symm
    _ = ((x5 + (x4 + x3)) + x2) + x1 := by rw [← Fp.add_assoc x5]
    _ = (((x5 + x4) + x3) + x2) + x1 := by rw [← Fp.add_assoc x5]

theorem mul_comm (a b : Fp5) : a * b = b * a := by
  apply ext
  · show a.c0 * b.c0 + 3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1) =
         b.c0 * a.c0 + 3 * (b.c1 * a.c4 + b.c2 * a.c3 + b.c3 * a.c2 + b.c4 * a.c1)
    rw [Fp.mul_comm a.c0 b.c0, Fp.mul_comm a.c1 b.c4, Fp.mul_comm a.c2 b.c3,
        Fp.mul_comm a.c3 b.c2, Fp.mul_comm a.c4 b.c1, fp_add4_perm]
  · show a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2) =
         b.c0 * a.c1 + b.c1 * a.c0 + 3 * (b.c2 * a.c4 + b.c3 * a.c3 + b.c4 * a.c2)
    rw [Fp.mul_comm a.c0 b.c1, Fp.mul_comm a.c1 b.c0, Fp.mul_comm a.c2 b.c4,
        Fp.mul_comm a.c3 b.c3, Fp.mul_comm a.c4 b.c2,
        Fp.add_comm (b.c1 * a.c0) (b.c0 * a.c1),
        fp_add3_perm (b.c4 * a.c2) (b.c3 * a.c3) (b.c2 * a.c4)]
  · show a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 3 * (a.c3 * b.c4 + a.c4 * b.c3) =
         b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 + 3 * (b.c3 * a.c4 + b.c4 * a.c3)
    rw [Fp.mul_comm a.c0 b.c2, Fp.mul_comm a.c1 b.c1, Fp.mul_comm a.c2 b.c0,
        Fp.mul_comm a.c3 b.c4, Fp.mul_comm a.c4 b.c3,
        fp_add3_perm (b.c2 * a.c0) (b.c1 * a.c1) (b.c0 * a.c2),
        Fp.add_comm (b.c4 * a.c3) (b.c3 * a.c4)]
  · show a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + 3 * (a.c4 * b.c4) =
         b.c0 * a.c3 + b.c1 * a.c2 + b.c2 * a.c1 + b.c3 * a.c0 + 3 * (b.c4 * a.c4)
    rw [Fp.mul_comm a.c0 b.c3, Fp.mul_comm a.c1 b.c2, Fp.mul_comm a.c2 b.c1, Fp.mul_comm a.c3 b.c0,
        Fp.mul_comm a.c4 b.c4,
        fp_add4_perm (b.c3 * a.c0) (b.c2 * a.c1) (b.c1 * a.c2) (b.c0 * a.c3)]
  · show a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 =
         b.c0 * a.c4 + b.c1 * a.c3 + b.c2 * a.c2 + b.c3 * a.c1 + b.c4 * a.c0
    rw [Fp.mul_comm a.c0 b.c4, Fp.mul_comm a.c1 b.c3, Fp.mul_comm a.c2 b.c2,
        Fp.mul_comm a.c3 b.c1, Fp.mul_comm a.c4 b.c0, fp_add5_perm]

private theorem fp_add_swap (a b c d : Fp) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := Fp.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [Fp.add_assoc]
    _ = a + ((c + b) + d) := by rw [Fp.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Fp.add_assoc]
    _ = (a + c) + (b + d) := (Fp.add_assoc _ _ _).symm

private theorem fp_add2_dist (x1 y1 x2 y2 : Fp) :
    (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := fp_add_swap x1 y1 x2 y2

private theorem fp_add3_dist (x1 y1 x2 y2 x3 y3 : Fp) :
    ((x1 + y1) + (x2 + y2)) + (x3 + y3) = ((x1 + x2) + x3) + ((y1 + y2) + y3) := by
  rw [fp_add_swap x1 y1 x2 y2, fp_add_swap (x1 + x2) (y1 + y2) x3 y3]

private theorem fp_add4_dist (x1 y1 x2 y2 x3 y3 x4 y4 : Fp) :
    (((x1 + y1) + (x2 + y2)) + (x3 + y3)) + (x4 + y4) =
      (((x1 + x2) + x3) + x4) + (((y1 + y2) + y3) + y4) := by
  rw [fp_add3_dist x1 y1 x2 y2 x3 y3, fp_add_swap ((x1 + x2) + x3) ((y1 + y2) + y3) x4 y4]

private theorem fp_add5_dist (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Fp) :
    ((((x1 + y1) + (x2 + y2)) + (x3 + y3)) + (x4 + y4)) + (x5 + y5) =
      ((((x1 + x2) + x3) + x4) + x5) + ((((y1 + y2) + y3) + y4) + y5) := by
  rw [fp_add4_dist x1 y1 x2 y2 x3 y3 x4 y4, fp_add_swap (((x1 + x2) + x3) + x4) (((y1 + y2) + y3) + y4) x5 y5]

theorem left_distrib (a b c : Fp5) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.c0 * (b.c0 + c.c0) + 3 * (a.c1 * (b.c4 + c.c4) + a.c2 * (b.c3 + c.c3) +
         a.c3 * (b.c2 + c.c2) + a.c4 * (b.c1 + c.c1)) =
         (a.c0 * b.c0 + 3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1)) +
         (a.c0 * c.c0 + 3 * (a.c1 * c.c4 + a.c2 * c.c3 + a.c3 * c.c2 + a.c4 * c.c1))
    rw [Fp.left_distrib a.c0, Fp.left_distrib a.c1, Fp.left_distrib a.c2,
        Fp.left_distrib a.c3, Fp.left_distrib a.c4,
        fp_add4_dist (a.c1 * b.c4) (a.c1 * c.c4) (a.c2 * b.c3) (a.c2 * c.c3)
                     (a.c3 * b.c2) (a.c3 * c.c2) (a.c4 * b.c1) (a.c4 * c.c1),
        Fp.left_distrib (3 : Fp), fp_add_swap]
  · show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) + 3 * (a.c2 * (b.c4 + c.c4) +
         a.c3 * (b.c3 + c.c3) + a.c4 * (b.c2 + c.c2)) =
         (a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2)) +
         (a.c0 * c.c1 + a.c1 * c.c0 + 3 * (a.c2 * c.c4 + a.c3 * c.c3 + a.c4 * c.c2))
    rw [Fp.left_distrib a.c0, Fp.left_distrib a.c1, Fp.left_distrib a.c2,
        Fp.left_distrib a.c3, Fp.left_distrib a.c4,
        fp_add2_dist (a.c0 * b.c1) (a.c0 * c.c1) (a.c1 * b.c0) (a.c1 * c.c0),
        fp_add3_dist (a.c2 * b.c4) (a.c2 * c.c4) (a.c3 * b.c3) (a.c3 * c.c3)
                     (a.c4 * b.c2) (a.c4 * c.c2),
        Fp.left_distrib (3 : Fp), fp_add_swap]
  · show a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0) +
         3 * (a.c3 * (b.c4 + c.c4) + a.c4 * (b.c3 + c.c3)) =
         (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 3 * (a.c3 * b.c4 + a.c4 * b.c3)) +
         (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0 + 3 * (a.c3 * c.c4 + a.c4 * c.c3))
    rw [Fp.left_distrib a.c0, Fp.left_distrib a.c1, Fp.left_distrib a.c2,
        Fp.left_distrib a.c3, Fp.left_distrib a.c4,
        fp_add3_dist (a.c0 * b.c2) (a.c0 * c.c2) (a.c1 * b.c1) (a.c1 * c.c1)
                     (a.c2 * b.c0) (a.c2 * c.c0),
        fp_add2_dist (a.c3 * b.c4) (a.c3 * c.c4) (a.c4 * b.c3) (a.c4 * c.c3),
        Fp.left_distrib (3 : Fp), fp_add_swap]
  · show a.c0 * (b.c3 + c.c3) + a.c1 * (b.c2 + c.c2) + a.c2 * (b.c1 + c.c1) +
         a.c3 * (b.c0 + c.c0) + 3 * (a.c4 * (b.c4 + c.c4)) =
         (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + 3 * (a.c4 * b.c4)) +
         (a.c0 * c.c3 + a.c1 * c.c2 + a.c2 * c.c1 + a.c3 * c.c0 + 3 * (a.c4 * c.c4))
    rw [Fp.left_distrib a.c0, Fp.left_distrib a.c1, Fp.left_distrib a.c2,
        Fp.left_distrib a.c3, Fp.left_distrib a.c4,
        fp_add4_dist (a.c0 * b.c3) (a.c0 * c.c3) (a.c1 * b.c2) (a.c1 * c.c2)
                     (a.c2 * b.c1) (a.c2 * c.c1) (a.c3 * b.c0) (a.c3 * c.c0),
        Fp.left_distrib (3 : Fp), fp_add_swap]
  · show a.c0 * (b.c4 + c.c4) + a.c1 * (b.c3 + c.c3) + a.c2 * (b.c2 + c.c2) +
         a.c3 * (b.c1 + c.c1) + a.c4 * (b.c0 + c.c0) =
         (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0) +
         (a.c0 * c.c4 + a.c1 * c.c3 + a.c2 * c.c2 + a.c3 * c.c1 + a.c4 * c.c0)
    rw [Fp.left_distrib a.c0, Fp.left_distrib a.c1, Fp.left_distrib a.c2,
        Fp.left_distrib a.c3, Fp.left_distrib a.c4, fp_add5_dist]

theorem right_distrib (a b c : Fp5) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : Fp5) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem neg_mul (a b : Fp5) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Fp5) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Fp5) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mulX_add (a b : Fp5) : mulX (a + b) = mulX a + mulX b := by
  rw [add_eq, add_eq]; apply ext <;> simp [mulX, add, Fp.left_distrib]

theorem mul_mulX_left (a b : Fp5) : mulX a * b = mulX (a * b) := by
  apply ext
  · show (3 * a.c4) * b.c0 + 3 * (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) =
         3 * (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0)
    rw [Fp.mul_assoc, Fp.add_comm, ← Fp.left_distrib]
  · show (3 * a.c4) * b.c1 + a.c0 * b.c0 + 3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2) =
         a.c0 * b.c0 + 3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1)
    rw [Fp.add_comm ((3 * a.c4) * b.c1), Fp.add_assoc, Fp.mul_assoc (3 : Fp),
        Fp.add_comm (3 * (a.c4 * b.c1)), ← Fp.left_distrib]
  · show (3 * a.c4) * b.c2 + a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3) =
         a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2)
    rw [Fp.add_assoc ((3 * a.c4) * b.c2), Fp.add_comm ((3 * a.c4) * b.c2), Fp.add_assoc,
        Fp.mul_assoc (3 : Fp), Fp.add_comm (3 * (a.c4 * b.c2)), ← Fp.left_distrib]
  · show (3 * a.c4) * b.c3 + a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 3 * (a.c3 * b.c4) =
         a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + 3 * (a.c3 * b.c4 + a.c4 * b.c3)
    rw [Fp.add_assoc ((3 * a.c4) * b.c3), Fp.add_assoc ((3 * a.c4) * b.c3),
        Fp.add_comm ((3 * a.c4) * b.c3), Fp.add_assoc, Fp.mul_assoc (3 : Fp),
        Fp.add_comm (3 * (a.c4 * b.c3)), ← Fp.left_distrib]
  · show (3 * a.c4) * b.c4 + a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 =
         a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + 3 * (a.c4 * b.c4)
    rw [Fp.add_assoc ((3 * a.c4) * b.c4), Fp.add_assoc ((3 * a.c4) * b.c4),
        Fp.add_assoc ((3 * a.c4) * b.c4), Fp.add_comm ((3 * a.c4) * b.c4), Fp.mul_assoc]

theorem mul_mulX_right (a b : Fp5) : a * mulX b = mulX (a * b) := by
  rw [mul_comm, mul_mulX_left, mul_comm]

theorem embed_mul_assoc (s : Fp) (b c : Fp5) : (embed s * b) * c = embed s * (b * c) := by
  rw [embed_mul_eq_scale, embed_mul_eq_scale]
  apply ext
  · show (s * b.c0) * c.c0 + 3 * ((s * b.c1) * c.c4 + (s * b.c2) * c.c3 + (s * b.c3) * c.c2 + (s * b.c4) * c.c1) =
         s * (b.c0 * c.c0 + 3 * (b.c1 * c.c4 + b.c2 * c.c3 + b.c3 * c.c2 + b.c4 * c.c1))
    rw [Fp.left_distrib s, Fp.mul_assoc s b.c0, Fp.mul_assoc s b.c1, Fp.mul_assoc s b.c2,
        Fp.mul_assoc s b.c3, Fp.mul_assoc s b.c4,
        ← Fp.left_distrib s (b.c1 * c.c4), ← Fp.left_distrib s (b.c1 * c.c4 + b.c2 * c.c3),
        ← Fp.left_distrib s (b.c1 * c.c4 + b.c2 * c.c3 + b.c3 * c.c2),
        ← Fp.mul_assoc 3 s, Fp.mul_comm 3 s, Fp.mul_assoc s 3]
  · show (s * b.c0) * c.c1 + (s * b.c1) * c.c0 + 3 * ((s * b.c2) * c.c4 + (s * b.c3) * c.c3 + (s * b.c4) * c.c2) =
         s * (b.c0 * c.c1 + b.c1 * c.c0 + 3 * (b.c2 * c.c4 + b.c3 * c.c3 + b.c4 * c.c2))
    rw [Fp.left_distrib s, Fp.left_distrib s, Fp.mul_assoc s b.c0, Fp.mul_assoc s b.c1,
        Fp.mul_assoc s b.c2, Fp.mul_assoc s b.c3, Fp.mul_assoc s b.c4,
        ← Fp.left_distrib s (b.c2 * c.c4), ← Fp.left_distrib s (b.c2 * c.c4 + b.c3 * c.c3),
        ← Fp.mul_assoc 3 s, Fp.mul_comm 3 s, Fp.mul_assoc s 3]
  · show (s * b.c0) * c.c2 + (s * b.c1) * c.c1 + (s * b.c2) * c.c0 + 3 * ((s * b.c3) * c.c4 + (s * b.c4) * c.c3) =
         s * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0 + 3 * (b.c3 * c.c4 + b.c4 * c.c3))
    rw [Fp.left_distrib s, Fp.left_distrib s, Fp.left_distrib s, Fp.mul_assoc s b.c0,
        Fp.mul_assoc s b.c1, Fp.mul_assoc s b.c2, Fp.mul_assoc s b.c3, Fp.mul_assoc s b.c4,
        ← Fp.left_distrib s (b.c3 * c.c4),
        ← Fp.mul_assoc 3 s, Fp.mul_comm 3 s, Fp.mul_assoc s 3]
  · show (s * b.c0) * c.c3 + (s * b.c1) * c.c2 + (s * b.c2) * c.c1 + (s * b.c3) * c.c0 + 3 * ((s * b.c4) * c.c4) =
         s * (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0 + 3 * (b.c4 * c.c4))
    simp only [Fp.mul_assoc, Fp.left_distrib]
    congr 1; rw [← Fp.mul_assoc 3 s, Fp.mul_comm 3 s, Fp.mul_assoc s 3]
  · show (s * b.c0) * c.c4 + (s * b.c1) * c.c3 + (s * b.c2) * c.c2 + (s * b.c3) * c.c1 + (s * b.c4) * c.c0 =
         s * (b.c0 * c.c4 + b.c1 * c.c3 + b.c2 * c.c2 + b.c3 * c.c1 + b.c4 * c.c0)
    simp only [Fp.mul_assoc, Fp.left_distrib]

theorem ofPoly_toPoly (a : Fp5) : ofPoly a.toPoly = a := by
  cases a; apply ext <;>
    simp [toPoly, ofPoly, embed, mulX, add, zero, Fp.mul_zero, Fp.add_zero, Fp.zero_add]

theorem mul_assoc_ofPoly : ∀ (p : List Fp) (b c : Fp5), (ofPoly p * b) * c = ofPoly p * (b * c)
  | [], b, c => by simp [ofPoly, zero_eq, zero_mul]
  | s :: rest, b, c => by
    simp only [ofPoly]
    change ((embed s + mulX (ofPoly rest)) * b) * c = (embed s + mulX (ofPoly rest)) * (b * c)
    rw [right_distrib, right_distrib, right_distrib, embed_mul_assoc,
        mul_mulX_left, mul_mulX_left, mul_mulX_left, mul_assoc_ofPoly rest b c]

theorem mul_assoc (a b c : Fp5) : (a * b) * c = a * (b * c) := by
  rw [← ofPoly_toPoly a]; exact mul_assoc_ofPoly a.toPoly b c

theorem pow_zero (a : Fp5) : a.pow 0 = 1 := rfl
theorem pow_succ (a : Fp5) (n : Nat) : a.pow (n + 1) = a.pow n * a := rfl
theorem pow_succ' (a : Fp5) (n : Nat) : a.pow (n + 1) = a * a.pow n := by
  rw [pow_succ, mul_comm]

/-! ### Polynomial Ring `Fp[X]`, Euclidean Division, Irreducibility of `X^5 - 3`, and `Fp5` Fieldhood -/

private def coeffAt : List Fp → Nat → Fp
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: rest, i + 1 => coeffAt rest i

private theorem coeffAt_of_ge : ∀ (p : List Fp) (i : Nat), p.length ≤ i → coeffAt p i = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: rest, i + 1, h => coeffAt_of_ge rest i (by simp at h; omega)

private theorem coeffAt_getLast : ∀ (p : List Fp) (hne : p ≠ []),
    coeffAt p (p.length - 1) = p.getLast hne
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: b :: rest, _ => by
    simp only [List.length_cons, Nat.add_sub_cancel, coeffAt, List.getLast_cons (List.cons_ne_nil b rest)]
    exact coeffAt_getLast (b :: rest) (List.cons_ne_nil b rest)

private theorem coeffAt_polyAdd : ∀ (p q : List Fp) (i : Nat),
    coeffAt (polyAdd p q) i = coeffAt p i + coeffAt q i
  | [], q, i => by simp [polyAdd, coeffAt, Fp.zero_add]
  | p, [], i => by cases p <;> simp [polyAdd, coeffAt, Fp.add_zero]
  | a :: p, b :: q, 0 => rfl
  | _ :: p, _ :: q, i + 1 => coeffAt_polyAdd p q i

private theorem coeffAt_polyScale (s : Fp) : ∀ (p : List Fp) (i : Nat),
    coeffAt (polyScale s p) i = s * coeffAt p i
  | [], _ => by simp [polyScale, coeffAt, Fp.mul_zero]
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => coeffAt_polyScale s rest i

private theorem coeffAt_trimZeros : ∀ (p : List Fp) (i : Nat),
    coeffAt (trimZeros p) i = coeffAt p i
  | [], _ => rfl
  | c :: rest, i => by
    have ih := coeffAt_trimZeros rest
    simp only [trimZeros]
    cases heq : trimZeros rest with
    | nil =>
      have hrest0 : ∀ k, coeffAt rest k = 0 := fun k => by rw [← ih k, heq]; rfl
      cases i with
      | zero => by_cases hc : c = 0 <;> simp [hc, coeffAt]
      | succ k => by_cases hc : c = 0 <;> simp [hc, coeffAt, hrest0 k]
    | cons t ts =>
      cases i with
      | zero => rfl
      | succ k =>
        have hk := ih k; rw [heq] at hk; exact hk

private theorem trimZeros_eq_of_coeffAt_eq : ∀ (p q : List Fp),
    (∀ i, coeffAt p i = coeffAt q i) → trimZeros p = trimZeros q
  | [], q, h => by
    have hq : trimZeros q = [] := by
      apply Classical.byContradiction
      intro hne
      have hlast := trimZeros_getLast_ne_zero q hne
      have hc := coeffAt_getLast (trimZeros q) hne
      rw [coeffAt_trimZeros, ← h] at hc
      exact hlast hc.symm
    exact hq.symm
  | c :: p, [], h => by
    have hp : trimZeros (c :: p) = [] := by
      apply Classical.byContradiction
      intro hne
      have hlast := trimZeros_getLast_ne_zero (c :: p) hne
      have hc := coeffAt_getLast (trimZeros (c :: p)) hne
      rw [coeffAt_trimZeros, h] at hc
      exact hlast hc.symm
    exact hp
  | a :: p, b :: q, h => by
    have hab : a = b := h 0
    subst hab
    have htail : trimZeros p = trimZeros q :=
      trimZeros_eq_of_coeffAt_eq p q (fun i => h (i + 1))
    simp only [trimZeros, htail]

private def polyMulFp : List Fp → List Fp → List Fp
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMulFp p q)

private def polySubFp (p q : List Fp) : List Fp := polyAdd p (polyScale (-(1 : Fp)) q)

private def polyShift : Nat → List Fp → List Fp
  | 0, p => p
  | k + 1, p => 0 :: polyShift k p

private theorem coeffAt_polySubFp (p q : List Fp) (i : Nat) :
    coeffAt (polySubFp p q) i = coeffAt p i - coeffAt q i := by
  simp only [polySubFp, coeffAt_polyAdd, coeffAt_polyScale, Fp.neg_mul, Fp.one_mul, Fp.sub_eq_add_neg]

private theorem coeffAt_polyShift (p : List Fp) : ∀ (k i : Nat),
    coeffAt (polyShift k p) i = if i < k then 0 else coeffAt p (i - k)
  | 0, i => by simp [polyShift]
  | k + 1, 0 => by simp [polyShift, coeffAt]
  | k + 1, i + 1 => by
    simp only [polyShift, coeffAt, coeffAt_polyShift p k i]
    by_cases h : i < k
    · have h' : i + 1 < k + 1 := by omega
      simp [h, h']
    · have h' : ¬ (i + 1 < k + 1) := by omega
      have hsub : i + 1 - (k + 1) = i - k := by omega
      simp [h, h', hsub]

private theorem coeffAt_polyMulFp_shift_single (c : Fp) (q : List Fp) : ∀ (k i : Nat),
    coeffAt (polyMulFp (polyShift k [c]) q) i = coeffAt (polyShift k (polyScale c q)) i
  | 0, i => by
    simp only [polyShift, polyMulFp, coeffAt_polyAdd]
    cases i with
    | zero => simp [coeffAt, Fp.add_zero]
    | succ j => simp [coeffAt, Fp.add_zero]
  | k + 1, i => by
    simp only [polyShift, polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, Fp.zero_mul, Fp.zero_add]
    cases i with
    | zero => rfl
    | succ j => exact coeffAt_polyMulFp_shift_single c q k j

private theorem coeffAt_polyMulFp_zero_of_ge : ∀ (p q : List Fp) (i : Nat),
    p.length + q.length ≤ i + 1 → coeffAt (polyMulFp p q) i = 0
  | [], _, _, _ => rfl
  | _ :: p, q, 0, h => by
    cases q with
    | nil => simp [polyMulFp, polyScale, polyAdd, coeffAt]
    | cons _ _ => simp at h; omega
  | a :: p, q, i + 1, h => by
    simp only [polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, coeffAt]
    have hq : q.length ≤ i + 1 := by simp at h; omega
    have hp : p.length + q.length ≤ i + 1 := by simp at h; omega
    rw [coeffAt_of_ge q (i + 1) hq, Fp.mul_zero, Fp.zero_add]
    exact coeffAt_polyMulFp_zero_of_ge p q i hp

private theorem coeffAt_polyMulFp_top : ∀ (p q : List Fp) (hp : p ≠ []) (hq : q ≠ []),
    coeffAt (polyMulFp p q) (p.length + q.length - 2) = p.getLast hp * q.getLast hq
  | [], _, hp, _ => absurd rfl hp
  | [a], q, _, hq => by
    have hpos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hq | cons _ _ => simp
    have hidx : [a].length + q.length - 2 = q.length - 1 := by simp; omega
    rw [hidx]
    simp only [polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, List.getLast_singleton]
    have h0 : coeffAt [0] (q.length - 1) = 0 := by
      cases q.length - 1 <;> rfl
    rw [h0, Fp.add_zero, coeffAt_getLast q hq]
  | a :: b :: p, q, _, hq => by
    have hp' : b :: p ≠ [] := List.cons_ne_nil b p
    have hpos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hq | cons _ _ => simp
    have hlen : (a :: b :: p).length + q.length - 2 = ((b :: p).length + q.length - 2) + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen]
    change coeffAt (polyAdd (polyScale a q) (0 :: polyMulFp (b :: p) q)) _ = _
    rw [coeffAt_polyAdd, coeffAt_polyScale, coeffAt, List.getLast_cons hp']
    have hqge : q.length ≤ ((b :: p).length + q.length - 2) + 1 := by simp; omega
    rw [coeffAt_of_ge q _ hqge, Fp.mul_zero, Fp.zero_add]
    exact coeffAt_polyMulFp_top (b :: p) q hp' hq

private theorem trimZeros_polyMulFp_length {p q : List Fp}
    (hp : p ≠ []) (hq : q ≠ []) (hpl : p.getLast hp ≠ 0) (hql : q.getLast hq ≠ 0) :
    (trimZeros (polyMulFp p q)).length = p.length + q.length - 1 := by
  have hposP : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hp | cons _ _ => simp
  have hposQ : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hq | cons _ _ => simp
  have htop_nz : coeffAt (trimZeros (polyMulFp p q)) (p.length + q.length - 2) ≠ 0 := by
    rw [coeffAt_trimZeros, coeffAt_polyMulFp_top p q hp hq]
    intro h0; rcases Fp.mul_eq_zero h0 with h1 | h2
    · exact hpl h1
    · exact hql h2
  have hge : p.length + q.length - 1 ≤ (trimZeros (polyMulFp p q)).length := by
    apply Classical.byContradiction
    intro hlt
    exact htop_nz (coeffAt_of_ge _ _ (by omega))
  have hle : (trimZeros (polyMulFp p q)).length ≤ p.length + q.length - 1 := by
    apply Classical.byContradiction
    intro hgt
    have hne : trimZeros (polyMulFp p q) ≠ [] := by
      intro h0; rw [h0] at hgt; simp at hgt
    have hlast := trimZeros_getLast_ne_zero (polyMulFp p q) hne
    have hc := coeffAt_getLast (trimZeros (polyMulFp p q)) hne
    rw [coeffAt_trimZeros] at hc
    have h0 := coeffAt_polyMulFp_zero_of_ge p q ((trimZeros (polyMulFp p q)).length - 1) (by omega)
    rw [h0] at hc
    exact hlast hc.symm
  omega

private theorem ofPoly_polyAdd : ∀ (p q : List Fp), ofPoly (polyAdd p q) = ofPoly p + ofPoly q
  | [], q => by simp [polyAdd, ofPoly, zero_eq, zero_add]
  | p, [] => by cases p <;> simp [polyAdd, ofPoly, zero_eq, add_zero]
  | a :: p, b :: q => by
    simp only [polyAdd, ofPoly, ofPoly_polyAdd p q, embed_add, mulX_add]
    change (embed a + embed b) + (mulX (ofPoly p) + mulX (ofPoly q)) =
           (embed a + mulX (ofPoly p)) + (embed b + mulX (ofPoly q))
    calc (embed a + embed b) + (mulX (ofPoly p) + mulX (ofPoly q))
        = embed a + (embed b + (mulX (ofPoly p) + mulX (ofPoly q))) := add_assoc _ _ _
      _ = embed a + ((embed b + mulX (ofPoly p)) + mulX (ofPoly q)) := by rw [add_assoc]
      _ = embed a + ((mulX (ofPoly p) + embed b) + mulX (ofPoly q)) := by rw [add_comm (embed b)]
      _ = embed a + (mulX (ofPoly p) + (embed b + mulX (ofPoly q))) := by rw [add_assoc]
      _ = (embed a + mulX (ofPoly p)) + (embed b + mulX (ofPoly q)) := (add_assoc _ _ _).symm

private theorem ofPoly_polyScale (s : Fp) : ∀ p : List Fp,
    ofPoly (polyScale s p) = embed s * ofPoly p
  | [] => by simp [polyScale, ofPoly, zero_eq, mul_zero]
  | c :: rest => by
    simp only [polyScale, ofPoly, ofPoly_polyScale s rest]
    change embed (s * c) + mulX (embed s * ofPoly rest) =
           embed s * (embed c + mulX (ofPoly rest))
    rw [left_distrib, embed_mul, mul_mulX_right]

private theorem ofPoly_polyMulFp : ∀ (p q : List Fp), ofPoly (polyMulFp p q) = ofPoly p * ofPoly q
  | [], q => by simp [polyMulFp, ofPoly, zero_eq, zero_mul]
  | a :: p, q => by
    simp only [polyMulFp, ofPoly_polyAdd, ofPoly_polyScale, ofPoly, ofPoly_polyMulFp p q]
    change embed a * ofPoly q + (0 + mulX (ofPoly p * ofPoly q)) =
           (embed a + mulX (ofPoly p)) * ofPoly q
    rw [zero_add, right_distrib, mul_mulX_left]

private theorem ofPoly_trimZeros : ∀ p : List Fp, ofPoly (trimZeros p) = ofPoly p
  | [] => rfl
  | c :: rest => by
    have ih := ofPoly_trimZeros rest
    simp only [trimZeros]
    cases heq : trimZeros rest with
    | nil =>
      have h0 : ofPoly rest = 0 := by rw [← ih, heq]; rfl
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, ofPoly, h0]
        apply ext <;> simp [embed, mulX, add, zero, zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, Fp.mul_zero, Fp.add_zero]
      · simp only [hc, ↓reduceIte, ofPoly, h0]; rfl
    | cons t ts =>
      simp only [ofPoly, ← ih, heq]

private def modPolyX5Sub3 : List Fp := [-(3 : Fp), 0, 0, 0, 0, 1]

private theorem ofPoly_modPolyX5Sub3 : ofPoly modPolyX5Sub3 = 0 := by
  apply ext
  · simp [modPolyX5Sub3, ofPoly, embed, mulX, add, zero, zero_c0,
          Fp.mul_zero, Fp.mul_one, Fp.add_zero, Fp.zero_add, Fp.neg_add_cancel]
  · simp [modPolyX5Sub3, ofPoly, embed, mulX, add, zero, zero_c1,
          Fp.mul_zero, Fp.add_zero, Fp.zero_add]
  · simp [modPolyX5Sub3, ofPoly, embed, mulX, add, zero, zero_c2,
          Fp.mul_zero, Fp.add_zero, Fp.zero_add]
  · simp [modPolyX5Sub3, ofPoly, embed, mulX, add, zero, zero_c3,
          Fp.mul_zero, Fp.add_zero, Fp.zero_add]
  · simp [modPolyX5Sub3, ofPoly, embed, mulX, add, zero, zero_c4,
          Fp.mul_zero, Fp.add_zero, Fp.zero_add]

private theorem evalPoly_polyMulFp : ∀ (p q : List Fp) (x : Fp),
    evalPoly (polyMulFp p q) x = evalPoly p x * evalPoly q x
  | [], _, _ => by simp [polyMulFp, evalPoly, Fp.zero_mul]
  | a :: p, q, x => by
    simp only [polyMulFp, evalPoly_polyAdd, evalPoly_polyScale, evalPoly,
               evalPoly_polyMulFp p q x, Fp.zero_add, Fp.right_distrib]
    congr 1; rw [Fp.mul_assoc]

/-- Polynomial equality up to trailing zeros (`coeffAt` equivalence). -/
private def polyEq (p q : List Fp) : Prop := ∀ i, coeffAt p i = coeffAt q i

private theorem polyEq_symm {p q : List Fp} (h : polyEq p q) : polyEq q p := fun i => (h i).symm
private theorem polyEq_trans {p q r : List Fp} (h1 : polyEq p q) (h2 : polyEq q r) : polyEq p r :=
  fun i => (h1 i).trans (h2 i)

private theorem polyEq_add_congr {p1 p2 q1 q2 : List Fp}
    (hp : polyEq p1 p2) (hq : polyEq q1 q2) : polyEq (polyAdd p1 q1) (polyAdd p2 q2) := fun i => by
  rw [coeffAt_polyAdd, coeffAt_polyAdd, hp i, hq i]

private theorem polyEq_scale_congr (s : Fp) {p q : List Fp} (h : polyEq p q) :
    polyEq (polyScale s p) (polyScale s q) := fun i => by
  rw [coeffAt_polyScale, coeffAt_polyScale, h i]

private theorem polyEq_mul_left_congr : ∀ (p : List Fp) {q1 q2 : List Fp},
    polyEq q1 q2 → polyEq (polyMulFp p q1) (polyMulFp p q2)
  | [], _, _, _ => fun _ => rfl
  | a :: p, q1, q2, hq => fun i => by
    simp only [polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, hq i]
    congr 1
    cases i with
    | zero => rfl
    | succ j => exact polyEq_mul_left_congr p hq j

private theorem polyAdd_nil_right : ∀ p : List Fp, polyAdd p [] = p
  | [] => rfl
  | _ :: _ => rfl

private theorem polyEq_mul_comm_aux : ∀ (p q : List Fp),
    polyEq (polyMulFp p q) (polyMulFp q p) := by
  have hcons_r : ∀ (p : List Fp) (b : Fp) (q : List Fp),
      polyEq (polyMulFp p (b :: q)) (polyAdd (polyScale b p) (0 :: polyMulFp p q)) := by
    intro p b q
    induction p with
    | nil => intro i; cases i <;> simp [polyMulFp, polyScale, polyAdd, coeffAt]
    | cons a ps ih =>
      intro i
      simp only [polyMulFp, polyScale, coeffAt_polyAdd]
      cases i with
      | zero => simp [coeffAt, Fp.add_zero, Fp.mul_comm]
      | succ j =>
        simp only [coeffAt, ih j, coeffAt_polyAdd, coeffAt_polyScale]
        cases j with
        | zero =>
          simp only [coeffAt, Fp.add_zero]
          rw [Fp.add_comm]
        | succ k =>
          simp only [coeffAt]
          rw [← Fp.add_assoc, Fp.add_comm (a * coeffAt q (k + 1)), Fp.add_assoc]
  intro p q
  induction p with
  | nil =>
    induction q with
    | nil => intro _; rfl
    | cons b qs ihq =>
      intro i; simp only [polyMulFp, polyScale, coeffAt_polyAdd, coeffAt]
      cases i with
      | zero => simp [coeffAt, Fp.add_zero]
      | succ j =>
        have hj := ihq j
        simp only [polyMulFp, coeffAt] at hj
        simp only [coeffAt, ← hj, Fp.zero_add]
  | cons a ps ihp =>
    intro i
    rw [hcons_r q a ps i]
    simp only [polyMulFp, coeffAt_polyAdd, coeffAt_polyScale]
    congr 1
    cases i with
    | zero => rfl
    | succ j => exact ihp j

private theorem polyEq_mul_right_congr {p1 p2 : List Fp} (q : List Fp) (hp : polyEq p1 p2) :
    polyEq (polyMulFp p1 q) (polyMulFp p2 q) :=
  polyEq_trans (polyEq_mul_comm_aux p1 q)
    (polyEq_trans (polyEq_mul_left_congr q hp) (polyEq_mul_comm_aux q p2))

private theorem polyEq_mul_add_right (a b c : List Fp) :
    polyEq (polyMulFp (polyAdd a b) c) (polyAdd (polyMulFp a c) (polyMulFp b c)) := by
  induction a generalizing b with
  | nil => intro i; simp [polyAdd, polyMulFp]
  | cons x xs ih =>
    cases b with
    | nil => intro i; simp [polyAdd_nil_right, polyMulFp]
    | cons y ys =>
      intro i
      simp only [polyAdd, polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, Fp.right_distrib]
      cases i with
      | zero => simp [coeffAt, Fp.add_zero]
      | succ j =>
        simp only [coeffAt, ih ys j, coeffAt_polyAdd]
        exact fp_add_swap _ _ _ _

private theorem polyEq_mul_add_left (a b c : List Fp) :
    polyEq (polyMulFp a (polyAdd b c)) (polyAdd (polyMulFp a b) (polyMulFp a c)) :=
  polyEq_trans (polyEq_mul_comm_aux a (polyAdd b c))
    (polyEq_trans (polyEq_mul_add_right b c a)
      (polyEq_add_congr (polyEq_mul_comm_aux b a) (polyEq_mul_comm_aux c a)))

private theorem polyEq_mul_scale_left (s : Fp) : ∀ (p q : List Fp),
    polyEq (polyMulFp (polyScale s p) q) (polyScale s (polyMulFp p q))
  | [], _ => fun _ => by simp [polyScale, polyMulFp, coeffAt]
  | a :: p, q => fun i => by
    simp only [polyScale, polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, Fp.left_distrib, Fp.mul_assoc]
    congr 1
    cases i with
    | zero => simp [coeffAt, Fp.mul_zero]
    | succ j =>
      simp only [coeffAt]
      rw [← coeffAt_polyScale s (polyMulFp p q) j]
      exact polyEq_mul_scale_left s p q j

private theorem polyEq_mul_assoc : ∀ (a b c : List Fp),
    polyEq (polyMulFp (polyMulFp a b) c) (polyMulFp a (polyMulFp b c))
  | [], _, _ => fun _ => rfl
  | x :: xs, b, c => fun i => by
    simp only [polyMulFp]
    rw [polyEq_mul_add_right (polyScale x b) (0 :: polyMulFp xs b) c i, coeffAt_polyAdd,
        coeffAt_polyAdd, polyEq_mul_scale_left x b c i, coeffAt_polyScale]
    congr 1
    simp only [polyMulFp, coeffAt_polyAdd, coeffAt_polyScale, Fp.zero_mul, Fp.zero_add]
    cases i with
    | zero => rfl
    | succ j => exact polyEq_mul_assoc xs b c j

private theorem ofPoly_eq_of_polyEq {p q : List Fp} (h : polyEq p q) : ofPoly p = ofPoly q := by
  rw [← ofPoly_trimZeros p, ← ofPoly_trimZeros q, trimZeros_eq_of_coeffAt_eq p q h]

private theorem evalPoly_eq_of_polyEq {p q : List Fp} (h : polyEq p q) (x : Fp) :
    evalPoly p x = evalPoly q x := by
  rw [← evalPoly_trimZeros p x, ← evalPoly_trimZeros q x, trimZeros_eq_of_coeffAt_eq p q h]

/-- One Euclidean division step for trimmed `a`, `b` (`b ≠ []`, `b.length ≤ a.length`). -/
private noncomputable def polyDivModAux : Nat → List Fp → List Fp → List Fp × List Fp
  | 0, a, _ => ([], trimZeros a)
  | fuel + 1, a, b =>
    let a' := trimZeros a
    if b.length ≤ a'.length then
      match a', b with
      | a0 :: as, b0 :: bs =>
        let k := (a0 :: as).length - (b0 :: bs).length
        let lcA := (a0 :: as).getLast (List.cons_ne_nil a0 as)
        let lcB := (b0 :: bs).getLast (List.cons_ne_nil b0 bs)
        let c := lcA * fpInv lcB
        let term := polyShift k [c]
        let rem := trimZeros (polySubFp (a0 :: as) (polyShift k (polyScale c (b0 :: bs))))
        let (qRest, rFinal) := polyDivModAux fuel rem (b0 :: bs)
        (polyAdd term qRest, rFinal)
      | _, _ => ([], a')
    else
      ([], a')

private theorem polyDivModAux_spec :
    ∀ (fuel : Nat) (a b : List Fp) (hb : b ≠ []),
      b.getLast hb ≠ 0 →
      (trimZeros a).length ≤ fuel →
      let res := polyDivModAux fuel a b
      trimZeros res.2 = res.2 ∧
      res.2.length < b.length ∧
      polyEq a (polyAdd (polyMulFp b res.1) res.2)
  | 0, a, b, hb, _, hfuel => by
    have ha0 : trimZeros a = [] := by
      cases h : trimZeros a with
      | nil => rfl
      | cons _ _ => rw [h] at hfuel; simp at hfuel
    have hbpos : 0 < b.length := by cases b with | nil => exact absurd rfl hb | cons _ _ => simp
    refine ⟨by simp [polyDivModAux, ha0, trimZeros], by simp [polyDivModAux, ha0, hbpos], ?_⟩
    intro i
    simp only [polyDivModAux, ha0, coeffAt_polyAdd, coeffAt]
    have hmul0 : coeffAt (polyMulFp b []) i = 0 := by
      rw [polyEq_mul_comm_aux b [] i]; rfl
    rw [hmul0, Fp.zero_add, ← coeffAt_trimZeros a i, ha0]; rfl
  | fuel + 1, a, b, hb, hbl, hfuel => by
    simp only [polyDivModAux]
    by_cases hle : b.length ≤ (trimZeros a).length
    · simp only [hle, ↓reduceIte]
      have hbpos : 0 < b.length := by cases b with | nil => exact absurd rfl hb | cons _ _ => simp
      cases hae : trimZeros a with
      | nil =>
        have hlen0 : (trimZeros a).length = 0 := by rw [hae]; rfl
        omega
      | cons a0 as =>
        cases hbe : b with
        | nil => exact absurd hbe hb
        | cons b0 bs =>
          subst hbe
          simp only
          let a' := a0 :: as
          let b' := b0 :: bs
          have hlenEq : a'.length = (trimZeros a).length := (congrArg List.length hae).symm
          have hle' : b'.length ≤ a'.length := by rw [hlenEq]; exact hle
          have hfuel' : a'.length ≤ fuel + 1 := by rw [hlenEq]; exact hfuel
          have hposA' : 0 < a'.length := by dsimp [a']; simp
          have hposB' : 0 < b'.length := hbpos
          let k := a'.length - b'.length
          let lcA := a'.getLast (List.cons_ne_nil a0 as)
          let lcB := b'.getLast hb
          let c := lcA * fpInv lcB
          let sub := polySubFp a' (polyShift k (polyScale c b'))
          let rem := trimZeros sub
          -- Show `rem.length < a'.length`, hence `rem.length ≤ fuel`!
          have hsub_zero : ∀ i, a'.length - 1 ≤ i → coeffAt sub i = 0 := by
            intro i hi
            rw [coeffAt_polySubFp, coeffAt_polyShift]
            by_cases heq : i = a'.length - 1
            · subst heq
              have hnotlt : ¬ (a'.length - 1 < k) := by dsimp [k]; omega
              simp only [hnotlt, ↓reduceIte, coeffAt_polyScale]
              have hidx : a'.length - 1 - k = b'.length - 1 := by dsimp [k]; omega
              rw [hidx, coeffAt_getLast a' (List.cons_ne_nil a0 as), coeffAt_getLast b' hb]
              show lcA - c * lcB = 0
              dsimp [c]
              rw [Fp.mul_assoc, fp_inv_mul hbl, Fp.mul_one, Fp.sub_self]
            · have hgt : a'.length ≤ i := by omega
              rw [coeffAt_of_ge a' i hgt]
              by_cases hlt : i < k
              · simp [hlt, Fp.sub_self]
              · simp only [hlt, ↓reduceIte, coeffAt_polyScale]
                have hgb : b'.length ≤ i - k := by dsimp [k]; omega
                rw [coeffAt_of_ge b' (i - k) hgb, Fp.mul_zero, Fp.sub_self]
          have hrem_lt : rem.length < a'.length := by
            apply Classical.byContradiction
            intro hge
            have hne : rem ≠ [] := by intro h0; rw [h0] at hge; simp [a'] at hge
            have hlast := trimZeros_getLast_ne_zero sub hne
            have hc := coeffAt_getLast rem hne
            rw [coeffAt_trimZeros] at hc
            have h0 := hsub_zero (rem.length - 1) (by omega)
            rw [h0] at hc
            exact hlast hc.symm
          have hrem_trim : trimZeros rem = rem := trimZeros_eq_of_coeffAt_eq rem rem (fun _ => rfl) |>.symm ▸ by
            apply trimZeros_eq_of_coeffAt_eq; intro i; exact coeffAt_trimZeros sub i
          have hrem_fuel : (trimZeros rem).length ≤ fuel := by
            rw [hrem_trim]; omega
          have ih := polyDivModAux_spec fuel rem b' hb hbl hrem_fuel
          refine ⟨ih.1, ih.2.1, ?_⟩
          intro i
          have hih := ih.2.2 i
          rw [coeffAt_trimZeros sub i, coeffAt_polySubFp] at hih
          rw [← coeffAt_trimZeros a i, hae]
          change coeffAt a' i = coeffAt (polyAdd (polyMulFp b' (polyAdd (polyShift k [c]) _)) _) i
          rw [coeffAt_polyAdd, polyEq_mul_add_left b' (polyShift k [c]) _ i, coeffAt_polyAdd,
              polyEq_mul_comm_aux b' (polyShift k [c]) i, coeffAt_polyMulFp_shift_single c b' k i,
              Fp.add_assoc]
          have hrew : coeffAt (polyMulFp b' (polyDivModAux fuel rem b').1) i +
              coeffAt (polyDivModAux fuel rem b').2 i =
              coeffAt a' i - coeffAt (polyShift k (polyScale c b')) i := by
            rw [← coeffAt_polyAdd, ← hih]
          rw [hrew, Fp.sub_eq_add_neg]
          calc coeffAt a' i
              = coeffAt a' i + 0 := (Fp.add_zero _).symm
            _ = coeffAt a' i + (coeffAt (polyShift k (polyScale c b')) i +
                -(coeffAt (polyShift k (polyScale c b')) i)) := by rw [Fp.add_neg_cancel]
            _ = coeffAt (polyShift k (polyScale c b')) i +
                (coeffAt a' i + -(coeffAt (polyShift k (polyScale c b')) i)) := by
              rw [← Fp.add_assoc, Fp.add_comm (coeffAt a' i), Fp.add_assoc]
    · simp only [hle, ↓reduceIte]
      have htrim : trimZeros (trimZeros a) = trimZeros a :=
        trimZeros_eq_of_coeffAt_eq (trimZeros a) a (coeffAt_trimZeros a)
      refine ⟨htrim, by omega, ?_⟩
      intro i
      rw [coeffAt_polyAdd, polyEq_mul_comm_aux b [] i]
      simp [polyMulFp, coeffAt, Fp.zero_add, coeffAt_trimZeros]

private theorem getLast_ne_zero_of_trimZeros {p : List Fp}
    (ht : trimZeros p = p) (hne : p ≠ []) : p.getLast hne ≠ 0 := by
  have hne' : trimZeros p ≠ [] := by rw [ht]; exact hne
  have h := trimZeros_getLast_ne_zero p hne'
  have hc1 := coeffAt_getLast (trimZeros p) hne'
  have hc2 := coeffAt_getLast p hne
  rw [coeffAt_trimZeros, congrArg List.length ht] at hc1
  rw [← hc2, hc1]
  exact h

private theorem coeffAt_polyMulFp_one (a : List Fp) (i : Nat) :
    coeffAt (polyMulFp [1] a) i = coeffAt a i := by
  have h := coeffAt_polyMulFp_shift_single 1 a 0 i
  simpa [polyShift, coeffAt_polyScale, Fp.one_mul] using h

/-- Extended Euclidean Bézout algorithm in `Fp[X]` (pure-`Init`, strong induction on `b.length`). -/
private theorem poly_bezout :
    ∀ (n : Nat) (a b : List Fp),
      trimZeros a = a → trimZeros b = b → b.length ≤ n →
      ∃ g s t : List Fp,
        trimZeros g = g ∧
        polyEq (polyAdd (polyMulFp s a) (polyMulFp t b)) g ∧
        (∃ qa, polyEq (polyMulFp g qa) a) ∧
        (∃ qb, polyEq (polyMulFp g qb) b)
  | 0, a, b, ha, hb, hlen => by
    have hb0 : b = [] := by cases b with | nil => rfl | cons _ _ => simp at hlen
    subst hb0
    refine ⟨a, [1], [], ha, ?_, ⟨[1], ?_⟩, ⟨[], ?_⟩⟩
    · intro i
      rw [coeffAt_polyAdd, coeffAt_polyMulFp_one]
      simp [polyMulFp, coeffAt, Fp.add_zero]
    · intro i
      rw [polyEq_mul_comm_aux a [1] i, coeffAt_polyMulFp_one]
    · intro i; rw [polyEq_mul_comm_aux a [] i]; rfl
  | n + 1, a, b, ha, hb, hlen => by
    cases hbe : b with
    | nil =>
      refine ⟨a, [1], [], ha, ?_, ⟨[1], ?_⟩, ⟨[], ?_⟩⟩
      · intro i
        rw [coeffAt_polyAdd, coeffAt_polyMulFp_one]
        simp [polyMulFp, coeffAt, Fp.add_zero]
      · intro i
        rw [polyEq_mul_comm_aux a [1] i, coeffAt_polyMulFp_one]
      · intro i; rw [polyEq_mul_comm_aux a [] i]; rfl
    | cons b0 bs =>
      have hbne : b0 :: bs ≠ [] := List.cons_ne_nil b0 bs
      have hbl : (b0 :: bs).getLast hbne ≠ 0 :=
        getLast_ne_zero_of_trimZeros (hbe ▸ hb) hbne
      let res := polyDivModAux a.length a (b0 :: bs)
      have hdiv := polyDivModAux_spec a.length a (b0 :: bs) hbne hbl (by rw [ha])
      have hrlen : res.2.length ≤ n := by
        have hlt : res.2.length < (b0 :: bs).length := hdiv.2.1
        rw [hbe] at hlen; omega
      obtain ⟨g, s, t, hgt, hbez, ⟨qb, hqb⟩, ⟨qr, hqr⟩⟩ :=
        poly_bezout n (b0 :: bs) res.2 (by rw [← hbe]; exact hb) hdiv.1 hrlen
      -- `s * b + t * r = g` and `a = b * q + r` → `t * a + (s - t * q) * b = g`!
      refine ⟨g, t, polySubFp s (polyMulFp t res.1), hgt, ?_, ?_, ⟨qb, hqb⟩⟩
      · intro i
        have hba : polyEq (polyAdd (polyMulFp (b0 :: bs) res.1) res.2) a := polyEq_symm hdiv.2.2
        have hstep1 : coeffAt (polyMulFp t a) i =
            coeffAt (polyMulFp t (polyMulFp (b0 :: bs) res.1)) i + coeffAt (polyMulFp t res.2) i := by
          rw [polyEq_mul_left_congr t (polyEq_symm hba) i, polyEq_mul_add_left t _ _ i, coeffAt_polyAdd]
        have hstep2 : coeffAt (polyMulFp (polySubFp s (polyMulFp t res.1)) (b0 :: bs)) i =
            coeffAt (polyMulFp s (b0 :: bs)) i - coeffAt (polyMulFp (polyMulFp t res.1) (b0 :: bs)) i := by
          unfold polySubFp
          rw [polyEq_mul_add_right s _ (b0 :: bs) i, coeffAt_polyAdd,
              polyEq_mul_scale_left (-(1 : Fp)) _ _ i, coeffAt_polyScale,
              Fp.neg_mul, Fp.one_mul, Fp.sub_eq_add_neg]
        have hstep3 : coeffAt (polyMulFp t (polyMulFp (b0 :: bs) res.1)) i =
            coeffAt (polyMulFp (polyMulFp t res.1) (b0 :: bs)) i := by
          rw [polyEq_mul_left_congr t (polyEq_mul_comm_aux (b0 :: bs) res.1) i,
              ← polyEq_mul_assoc t res.1 (b0 :: bs) i]
        rw [coeffAt_polyAdd, hstep1, hstep2, hstep3]
        let x := coeffAt (polyMulFp (polyMulFp t res.1) (b0 :: bs)) i
        let y := coeffAt (polyMulFp t res.2) i
        let z := coeffAt (polyMulFp s (b0 :: bs)) i
        have hcancel : (x + y) + (z - x) = z + y := by
          rw [Fp.sub_eq_add_neg]
          calc (x + y) + (z + -x)
              = x + (y + (z + -x)) := Fp.add_assoc _ _ _
            _ = x + ((y + z) + -x) := by rw [Fp.add_assoc y z (-x)]
            _ = x + (-x + (y + z)) := by rw [Fp.add_comm (y + z) (-x)]
            _ = (x + -x) + (y + z) := (Fp.add_assoc _ _ _).symm
            _ = 0 + (y + z) := by rw [Fp.add_neg_cancel]
            _ = z + y := by rw [Fp.zero_add, Fp.add_comm]
        rw [hcancel]
        have hbi := hbez i
        rwa [coeffAt_polyAdd] at hbi
      · -- `g ∣ a` since `a = b * q + r = g * (qb * q + qr)`!
        refine ⟨polyAdd (polyMulFp qb res.1) qr, ?_⟩
        intro i
        rw [polyEq_mul_add_left g _ qr i, coeffAt_polyAdd,
            ← polyEq_mul_assoc g qb res.1 i, polyEq_mul_right_congr res.1 hqb i, hqr i,
            ← coeffAt_polyAdd, ← hdiv.2.2 i]

/-- **Core 1-Line Algebraic Identity Killing Quadratic Factors of `X^5 - 3`:**
`v^5 - (u^3 v - 2 u v^2)^2 = (v^2 - 3 u^2 v + u^4) * (v^3 - u^2 v^2)` in `Fp`. -/
private theorem quad_factor_identity (u v : Fp) :
    v.pow 5 - (u.pow 3 * v - (2 : Fp) * u * v.pow 2) * (u.pow 3 * v - (2 : Fp) * u * v.pow 2) =
      (v.pow 2 - (3 : Fp) * u.pow 2 * v + u.pow 4) * (v.pow 3 - u.pow 2 * v.pow 2) := by
  -- Prove directly in `Fp` via `Nat` / `Int` lift or clean distributive expansion!
  -- Actually `v^5 - (u^6 v^2 - 4 u^4 v^3 + 4 u^2 v^4) = v^5 - 4 u^2 v^4 + 4 u^4 v^3 - u^6 v^2`!
  have h2 : (2 : Fp) * (2 : Fp) = (4 : Fp) := by apply Fp.ext; decide
  have h31 : (3 : Fp) + (1 : Fp) = (4 : Fp) := by apply Fp.ext; decide
  have h22 : (2 : Fp) + (2 : Fp) = (4 : Fp) := by apply Fp.ext; decide
  have hpow2 : ∀ x : Fp, x.pow 2 = x * x := fun x => by simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
  have hpow3 : ∀ x : Fp, x.pow 3 = x * x * x := fun x => by simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
  have hpow4 : ∀ x : Fp, x.pow 4 = x * x * x * x := fun x => by simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
  have hpow5 : ∀ x : Fp, x.pow 5 = x * x * x * x * x := fun x => by simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
  -- Define shorthand monomials in `Fp`:
  -- `u2 = u^2`, `u4 = u^4`, `u6 = u^6`, `v2 = v^2`, `v3 = v^3`, `v4 = v^4`, `v5 = v^5`
  let u2 := u.pow 2
  let u4 := u.pow 4
  let v2 := v.pow 2
  let v3 := v.pow 3
  let v4 := v.pow 4
  let v5 := v.pow 5
  have hv23 : v2 * v3 = v5 := by rw [← fp_pow_add]
  have hv22 : v2 * v2 = v4 := by rw [← fp_pow_add]
  have hv13 : v * v3 = v4 := by rw [Fp.mul_comm]; rfl
  have hv12 : v * v2 = v3 := by rw [Fp.mul_comm]; rfl
  have hu22 : u2 * u2 = u4 := by rw [← fp_pow_add]
  have hu33 : u.pow 3 * u.pow 3 = u4 * u2 := by rw [← fp_pow_add, ← fp_pow_add]
  have hu31 : u.pow 3 * u = u4 := rfl
  have hu11 : u * u = u2 := (hpow2 u).symm
  -- Expand LHS = `v5 - (u4*u2*v2 - 4*u4*v3 + 4*u2*v4)`
  have hA : (u.pow 3 * v) * (u.pow 3 * v) = u4 * u2 * v2 := by
    calc (u.pow 3 * v) * (u.pow 3 * v)
        = (u.pow 3 * u.pow 3) * (v * v) := by
          rw [Fp.mul_assoc, ← Fp.mul_assoc v, Fp.mul_comm v, Fp.mul_assoc (u.pow 3), ← Fp.mul_assoc]
      _ = u4 * u2 * v2 := by rw [hu33, ← hpow2]
  have hB : (u.pow 3 * v) * ((2 : Fp) * u * v2) = (2 : Fp) * (u4 * v3) := by
    calc (u.pow 3 * v) * ((2 : Fp) * u * v2)
        = (2 : Fp) * ((u.pow 3 * u) * (v * v2)) := by
          rw [Fp.mul_assoc (2 : Fp) u v2, Fp.mul_comm (2 : Fp) (u * v2), ← Fp.mul_assoc,
              Fp.mul_comm _ (2 : Fp)]
          congr 1
          rw [Fp.mul_assoc, ← Fp.mul_assoc v, Fp.mul_comm v u, Fp.mul_assoc u, ← Fp.mul_assoc]
      _ = (2 : Fp) * (u4 * v3) := by rw [hu31, hv12]
  have hC : ((2 : Fp) * u * v2) * ((2 : Fp) * u * v2) = (4 : Fp) * (u2 * v4) := by
    calc ((2 : Fp) * u * v2) * ((2 : Fp) * u * v2)
        = ((2 : Fp) * (2 : Fp)) * ((u * u) * (v2 * v2)) := by
          rw [Fp.mul_assoc, ← Fp.mul_assoc v2 ((2 : Fp) * u), Fp.mul_comm v2 ((2 : Fp) * u),
              Fp.mul_assoc ((2 : Fp) * u) v2, ← Fp.mul_assoc ((2 : Fp) * u) ((2 : Fp) * u),
              Fp.mul_assoc (2 : Fp) u ((2 : Fp) * u), ← Fp.mul_assoc u (2 : Fp) u,
              Fp.mul_comm u (2 : Fp), Fp.mul_assoc (2 : Fp) u u, ← Fp.mul_assoc (2 : Fp) (2 : Fp),
              Fp.mul_assoc ((2 : Fp) * (2 : Fp))]
      _ = (4 : Fp) * (u2 * v4) := by rw [h2, hu11, hv22]
  have hSq : (u.pow 3 * v - (2 : Fp) * u * v2) * (u.pow 3 * v - (2 : Fp) * u * v2) =
      u4 * u2 * v2 + (-(4 : Fp) * (u4 * v3)) + (4 : Fp) * (u2 * v4) := by
    rw [Fp.sub_mul, Fp.mul_sub, Fp.mul_sub, hA, hB, Fp.mul_comm ((2 : Fp) * u * v2), hB, hC]
    rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.neg_add, Fp.neg_neg]
    have hneg2 : -((2 : Fp) * (u4 * v3)) + -((2 : Fp) * (u4 * v3)) = -(4 : Fp) * (u4 * v3) := by
      rw [← Fp.neg_add, ← Fp.right_distrib, h22, Fp.neg_mul]
    calc (u4 * u2 * v2 + -((2 : Fp) * (u4 * v3))) + (-((2 : Fp) * (u4 * v3)) + (4 : Fp) * (u2 * v4))
        = (u4 * u2 * v2 + (-((2 : Fp) * (u4 * v3)) + -((2 : Fp) * (u4 * v3)))) + (4 : Fp) * (u2 * v4) := by
          rw [Fp.add_assoc (u4 * u2 * v2), ← Fp.add_assoc (-((2 : Fp) * (u4 * v3))), ← Fp.add_assoc]
      _ = u4 * u2 * v2 + (-(4 : Fp) * (u4 * v3)) + (4 : Fp) * (u2 * v4) := by rw [hneg2]
  have hLHS : v5 - (u.pow 3 * v - (2 : Fp) * u * v2) * (u.pow 3 * v - (2 : Fp) * u * v2) =
      v5 + -(4 : Fp) * (u2 * v4) + (4 : Fp) * (u4 * v3) + -(u4 * u2 * v2) := by
    rw [hSq, Fp.sub_eq_add_neg, Fp.neg_add, Fp.neg_add,
        ← Fp.neg_mul (-(4 : Fp)), Fp.neg_neg, ← Fp.neg_mul (4 : Fp)]
    let t1 := -(u4 * u2 * v2)
    let t2 := (4 : Fp) * (u4 * v3)
    let t3 := -(4 : Fp) * (u2 * v4)
    show v5 + ((t1 + t2) + t3) = ((v5 + t3) + t2) + t1
    rw [fp_add3_perm t1 t2 t3, ← Fp.add_assoc, ← Fp.add_assoc]
  -- Expand RHS = `(v2 - 3*u2*v + u4) * (v3 - u2*v2)`
  have hR1 : v2 * (v3 - u2 * v2) = v5 + -(u2 * v4) := by
    rw [Fp.mul_sub, hv23, Fp.mul_comm v2 (u2 * v2), Fp.mul_assoc u2 v2 v2, hv22, Fp.sub_eq_add_neg]
  have hR2 : ((3 : Fp) * u2 * v) * (v3 - u2 * v2) = (3 : Fp) * (u2 * v4) + -((3 : Fp) * (u4 * v3)) := by
    rw [Fp.mul_sub, Fp.sub_eq_add_neg]
    have h2a : ((3 : Fp) * u2 * v) * v3 = (3 : Fp) * (u2 * v4) := by
      rw [Fp.mul_assoc ((3 : Fp) * u2) v v3, hv13, Fp.mul_assoc]
    have h2b : ((3 : Fp) * u2 * v) * (u2 * v2) = (3 : Fp) * (u4 * v3) := by
      rw [Fp.mul_assoc (3 : Fp) u2 v, Fp.mul_assoc (3 : Fp), ← Fp.mul_assoc (u2 * v),
          Fp.mul_assoc u2 v u2, Fp.mul_comm v u2, ← Fp.mul_assoc u2 u2 v, hu22,
          Fp.mul_assoc u4 v v2, hv12]
    rw [h2a, h2b]
  have hR3 : u4 * (v3 - u2 * v2) = u4 * v3 + -(u4 * u2 * v2) := by
    rw [Fp.mul_sub, ← Fp.mul_assoc u4 u2 v2, Fp.sub_eq_add_neg]
  have hRHS : (v2 - (3 : Fp) * u2 * v + u4) * (v3 - u2 * v2) =
      v5 + -(4 : Fp) * (u2 * v4) + (4 : Fp) * (u4 * v3) + -(u4 * u2 * v2) := by
    rw [Fp.right_distrib, Fp.sub_mul, hR1, hR2, hR3, Fp.sub_eq_add_neg, Fp.neg_add, Fp.neg_neg]
    have hsum1 : -(u2 * v4) + -((3 : Fp) * (u2 * v4)) = -(4 : Fp) * (u2 * v4) := by
      rw [← Fp.neg_add, Fp.add_comm (u2 * v4), Fp.neg_mul, ← h31, Fp.right_distrib, Fp.one_mul]
    have hsum2 : (3 : Fp) * (u4 * v3) + u4 * v3 = (4 : Fp) * (u4 * v3) := by
      rw [← h31, Fp.right_distrib, Fp.one_mul]
    let a := -(u2 * v4)
    let b := -((3 : Fp) * (u2 * v4))
    let c := (3 : Fp) * (u4 * v3)
    let d := u4 * v3
    let e := -(u4 * u2 * v2)
    show ((v5 + a) + (b + c)) + (d + e) = ((v5 + (-(4 : Fp) * (u2 * v4))) + (4 : Fp) * (u4 * v3)) + e
    rw [← hsum1, ← hsum2]
    calc ((v5 + a) + (b + c)) + (d + e)
        = (((v5 + a) + b) + c) + (d + e) := by rw [← Fp.add_assoc (v5 + a) b c]
      _ = ((((v5 + a) + b) + c) + d) + e := (Fp.add_assoc _ d e).symm
      _ = (((v5 + (a + b)) + c) + d) + e := by rw [Fp.add_assoc v5 a b]
      _ = ((v5 + (a + b)) + (c + d)) + e := by rw [Fp.add_assoc (v5 + (a + b)) c d]
  exact hLHS.trans hRHS.symm

/-- **No quadratic factor of `X^5 - 3` over Goldilocks `Fp`:**
any factorization `X^5 - 3 = (v + u X + X^2)(c0 + c1 X + c2 X^2 + X^3)` forces `v^5 = 9`, impossible. -/
private theorem no_quad_factor_x5_sub_3 (u v c0 c1 c2 : Fp)
    (h : polyEq (polyMulFp [v, u, 1] [c0, c1, c2, 1]) modPolyX5Sub3) : False := by
  have h0 : v * c0 = -(3 : Fp) := by
    have hi := h 0; simpa [polyMulFp, polyScale, polyAdd, coeffAt, modPolyX5Sub3, Fp.add_zero] using hi
  have h1 : v * c1 + u * c0 = 0 := by
    have hi := h 1
    simpa [polyMulFp, polyScale, polyAdd, coeffAt, modPolyX5Sub3, Fp.add_zero, Fp.zero_add] using hi
  have h2 : v * c2 + (u * c1 + c0) = 0 := by
    have hi := h 2
    simpa [polyMulFp, polyScale, polyAdd, coeffAt, modPolyX5Sub3, Fp.add_zero, Fp.zero_add, Fp.one_mul] using hi
  have h3 : v + (u * c2 + c1) = 0 := by
    have hi := h 3
    simpa [polyMulFp, polyScale, polyAdd, coeffAt, modPolyX5Sub3, Fp.add_zero, Fp.zero_add, Fp.one_mul, Fp.mul_one] using hi
  have h4 : u + c2 = 0 := by
    have hi := h 4
    simpa [polyMulFp, polyScale, polyAdd, coeffAt, modPolyX5Sub3, Fp.add_zero, Fp.zero_add, Fp.one_mul, Fp.mul_one] using hi
  have hc2 : c2 = -u := by
    calc c2 = 0 + c2 := (Fp.zero_add _).symm
      _ = (-u + u) + c2 := by rw [Fp.neg_add_cancel]
      _ = -u + (u + c2) := Fp.add_assoc _ _ _
      _ = -u + 0 := by rw [h4]
      _ = -u := Fp.add_zero _
  have hc1 : c1 = u.pow 2 - v := by
    rw [hc2, Fp.mul_neg] at h3
    have hu2 : u * u = u.pow 2 := by simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
    rw [hu2] at h3
    have hsum : (v - u.pow 2) + c1 = 0 := by
      rw [Fp.sub_eq_add_neg, Fp.add_assoc]; exact h3
    calc c1 = (u.pow 2 - v) + ((v - u.pow 2) + c1) := by
          rw [← Fp.add_assoc]
          have h00 : (u.pow 2 - v) + (v - u.pow 2) = 0 := by
            rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.add_comm v (-(u.pow 2))]
            calc (u.pow 2 + -v) + (-(u.pow 2) + v)
                = (u.pow 2 + -(u.pow 2)) + (-v + v) := fp_add_swap _ _ _ _
              _ = 0 + 0 := by rw [Fp.add_neg_cancel, Fp.neg_add_cancel]
              _ = 0 := Fp.add_zero 0
          rw [h00, Fp.zero_add]
      _ = (u.pow 2 - v) + 0 := by rw [hsum]
      _ = u.pow 2 - v := Fp.add_zero _
  have hc0 : c0 = (2 : Fp) * u * v - u.pow 3 := by
    rw [hc2, hc1, Fp.mul_neg, Fp.mul_sub] at h2
    have hu3 : u * u.pow 2 = u.pow 3 := by simp [Fp.pow_succ, Fp.pow_zero, Fp.mul_comm]
    rw [hu3] at h2
    have h2uv : -(v * u) + -(u * v) = -((2 : Fp) * u * v) := by
      rw [Fp.mul_comm v u, ← Fp.neg_add]
      have h11 : (1 : Fp) + (1 : Fp) = (2 : Fp) := by apply Fp.ext; decide
      conv_lhs => rw [← Fp.one_mul (u * v)]
      rw [← Fp.right_distrib (1 : Fp) 1, h11, Fp.mul_assoc]
    have hsum : (u.pow 3 - (2 : Fp) * u * v) + c0 = 0 := by
      rw [Fp.sub_eq_add_neg, ← h2uv]
      calc (u.pow 3 + (-(v * u) + -(u * v))) + c0
          = ((-(v * u) + -(u * v)) + u.pow 3) + c0 := by rw [Fp.add_comm (u.pow 3)]
        _ = -(v * u) + ((-(u * v) + u.pow 3) + c0) := by
            rw [Fp.add_assoc (-(v * u)), Fp.add_assoc (-(v * u))]
        _ = -(v * u) + ((u.pow 3 + -(u * v)) + c0) := by rw [Fp.add_comm (-(u * v)) (u.pow 3)]
        _ = 0 := by simpa [Fp.sub_eq_add_neg] using h2
    calc c0 = ((2 : Fp) * u * v - u.pow 3) + ((u.pow 3 - (2 : Fp) * u * v) + c0) := by
          rw [← Fp.add_assoc]
          have h00 : ((2 : Fp) * u * v - u.pow 3) + (u.pow 3 - (2 : Fp) * u * v) = 0 := by
            rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.add_comm (u.pow 3) (-((2 : Fp) * u * v))]
            calc ((2 : Fp) * u * v + -(u.pow 3)) + (-((2 : Fp) * u * v) + u.pow 3)
                = ((2 : Fp) * u * v + -((2 : Fp) * u * v)) + (-(u.pow 3) + u.pow 3) := fp_add_swap _ _ _ _
              _ = 0 + 0 := by rw [Fp.add_neg_cancel, Fp.neg_add_cancel]
              _ = 0 := Fp.add_zero 0
          rw [h00, Fp.zero_add]
      _ = ((2 : Fp) * u * v - u.pow 3) + 0 := by rw [hsum]
      _ = (2 : Fp) * u * v - u.pow 3 := Fp.add_zero _
  have hQ : u.pow 3 * v - (2 : Fp) * u * v.pow 2 = 3 := by
    rw [hc0, Fp.mul_sub] at h0
    have h0' : -(v * ((2 : Fp) * u * v) - v * u.pow 3) = 3 := by
      have : -(-(3 : Fp)) = 3 := Fp.neg_neg 3
      rw [← this, ← h0]
    rw [Fp.sub_eq_add_neg, Fp.neg_add, Fp.neg_neg, Fp.add_comm] at h0'
    have ht1 : v * u.pow 3 = u.pow 3 * v := Fp.mul_comm _ _
    have ht2 : v * ((2 : Fp) * u * v) = (2 : Fp) * u * v.pow 2 := by
      rw [Fp.mul_comm v, Fp.mul_assoc ((2 : Fp) * u) v v]
      congr 1; simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
    rw [ht1, ht2] at h0'
    exact h0'
  have hP : v.pow 2 - (3 : Fp) * u.pow 2 * v + u.pow 4 = 0 := by
    rw [hc1, hc0, Fp.mul_sub, Fp.mul_sub] at h1
    have ht1 : v * u.pow 2 = u.pow 2 * v := Fp.mul_comm _ _
    have ht2 : v * v = v.pow 2 := by simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
    have ht3 : u * ((2 : Fp) * u * v) = (2 : Fp) * u.pow 2 * v := by
      rw [← Fp.mul_assoc u ((2 : Fp) * u) v, ← Fp.mul_assoc u (2 : Fp) u,
          Fp.mul_comm u (2 : Fp), Fp.mul_assoc (2 : Fp) u u]
      congr 2; simp [Fp.pow_succ, Fp.pow_zero, Fp.one_mul]
    have ht4 : u * u.pow 3 = u.pow 4 := by rw [Fp.mul_comm]; rfl
    rw [ht1, ht2, ht3, ht4] at h1
    have h12 : (1 : Fp) + (2 : Fp) = (3 : Fp) := by apply Fp.ext; decide
    have hsum3 : u.pow 2 * v + (2 : Fp) * u.pow 2 * v = (3 : Fp) * u.pow 2 * v := by
      conv_lhs => rw [← Fp.one_mul (u.pow 2 * v)]
      rw [Fp.mul_assoc (2 : Fp), ← Fp.right_distrib (1 : Fp) 2, h12, ← Fp.mul_assoc]
    have hneg : -((u.pow 2 * v - v.pow 2) + ((2 : Fp) * u.pow 2 * v - u.pow 4)) = 0 := by
      rw [h1]; apply Fp.ext; decide
    rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.neg_add, Fp.neg_add, Fp.neg_add,
        Fp.neg_neg, Fp.neg_neg] at hneg
    have hrew : (-(u.pow 2 * v) + v.pow 2) + (-((2 : Fp) * u.pow 2 * v) + u.pow 4) =
        v.pow 2 - (3 : Fp) * u.pow 2 * v + u.pow 4 := by
      rw [Fp.sub_eq_add_neg, ← hsum3, Fp.neg_add]
      let a := -(u.pow 2 * v)
      let b := -((2 : Fp) * u.pow 2 * v)
      show (a + v.pow 2) + (b + u.pow 4) = (v.pow 2 + (a + b)) + u.pow 4
      calc (a + v.pow 2) + (b + u.pow 4)
          = (v.pow 2 + a) + (b + u.pow 4) := by rw [Fp.add_comm a]
        _ = ((v.pow 2 + a) + b) + u.pow 4 := (Fp.add_assoc _ b _).symm
        _ = (v.pow 2 + (a + b)) + u.pow 4 := by rw [Fp.add_assoc (v.pow 2) a b]
    rwa [hrew] at hneg
  have hid := quad_factor_identity u v
  rw [hP, hQ, Fp.zero_mul] at hid
  have hv5 : v.pow 5 = 9 := by
    have h33 : (3 : Fp) * (3 : Fp) = (9 : Fp) := by apply Fp.ext; decide
    rw [h33] at hid
    exact Fp.sub_eq_zero.mp hid
  exact no_fifth_root_9 v hv5

/-- **Pure-`Init` Irreducibility of `X^5 - 3` over Goldilocks `Fp` (`x5_sub_3_irreducible`):**
any trimmed factorization `X^5 - 3 = p * q` in `Fp[X]` is trivial (`p.length = 1` or `q.length = 1`). -/
theorem x5_sub_3_irreducible (p q : List Fp)
    (hp : trimZeros p = p) (hq : trimZeros q = q)
    (hmul : polyEq (polyMulFp p q) modPolyX5Sub3) :
    p.length = 1 ∨ q.length = 1 := by
  have hmod_trim : trimZeros modPolyX5Sub3 = modPolyX5Sub3 := by decide
  have hpne : p ≠ [] := by
    intro h0; subst h0
    have h5 := hmul 5
    have : (0 : Fp) = 1 := by simpa [polyMulFp, coeffAt, modPolyX5Sub3] using h5
    have := congrArg Fp.val this; simp at this
  have hqne : q ≠ [] := by
    intro h0; subst h0
    have h5 := hmul 5
    have h05 : coeffAt (polyMulFp p []) 5 = 0 := by rw [polyEq_mul_comm_aux p [] 5]; rfl
    rw [h05] at h5
    have : (0 : Fp) = 1 := by simpa [coeffAt, modPolyX5Sub3] using h5
    have := congrArg Fp.val this; simp at this
  have hpl : p.getLast hpne ≠ 0 := by
    have := trimZeros_getLast_ne_zero p (by rw [hp]; exact hpne)
    simpa [hp] using this
  have hql : q.getLast hqne ≠ 0 := by
    have := trimZeros_getLast_ne_zero q (by rw [hq]; exact hqne)
    simpa [hq] using this
  have hlen : p.length + q.length - 1 = 6 := by
    have h1 := trimZeros_polyMulFp_length hpne hqne hpl hql
    have h2 := trimZeros_eq_of_coeffAt_eq _ _ hmul
    rw [h2, hmod_trim] at h1
    simpa [modPolyX5Sub3] using h1.symm
  -- Helper: any trimmed degree-1 divisor of `X^5 - 3` yields a 5th root of `3`, contradiction.
  have no_deg1 : ∀ (d e : List Fp) (hdne : d ≠ []),
      d.length = 2 → d.getLast hdne ≠ 0 →
      polyEq (polyMulFp d e) modPolyX5Sub3 → False := by
    intro d e hdne hd2 hdlast hde
    cases d with
    | nil => exact absurd rfl hdne
    | cons d0 ds =>
      cases ds with
      | nil => simp at hd2
      | cons d1 ds2 =>
        cases ds2 with
        | cons _ _ => simp at hd2
        | nil =>
          have hd1nz : d1 ≠ 0 := by simpa using hdlast
          let r : Fp := -(d0 * fpInv d1)
          have hroot_d : evalPoly [d0, d1] r = 0 := by
            simp only [evalPoly, Fp.mul_zero, Fp.add_zero]
            dsimp [r]
            rw [Fp.neg_mul, Fp.mul_assoc, Fp.mul_comm (fpInv d1) d1, fp_mul_inv hd1nz,
                Fp.mul_one, Fp.add_neg_cancel]
          have hmod_eval : evalPoly modPolyX5Sub3 r = 0 := by
            rw [← evalPoly_eq_of_polyEq hde r, evalPoly_polyMulFp, hroot_d, Fp.zero_mul]
          have hr5 : r.pow 5 = 3 := by
            have hpow5 : evalPoly modPolyX5Sub3 r = r.pow 5 - 3 := by
              simp only [modPolyX5Sub3, evalPoly, Fp.mul_zero, Fp.add_zero, Fp.zero_add, Fp.mul_one]
              rw [Fp.add_comm (-(3 : Fp)), ← Fp.sub_eq_add_neg]
              congr 1
              simp only [Fp.pow_succ, Fp.pow_zero, Fp.one_mul, Fp.mul_assoc]
            rw [hpow5] at hmod_eval
            exact Fp.sub_eq_zero.mp hmod_eval
          exact no_fifth_root_3 r hr5
  -- Helper: any trimmed degree-2 × degree-3 factorization of `X^5 - 3` is impossible.
  have no_deg2 : ∀ (d e : List Fp) (hdne : d ≠ []) (hene : e ≠ []),
      d.length = 3 → e.length = 4 → d.getLast hdne ≠ 0 → e.getLast hene ≠ 0 →
      polyEq (polyMulFp d e) modPolyX5Sub3 → False := by
    intro d e hdne hene hd3 he4 hdlast helast hde
    cases d with
    | nil => exact absurd rfl hdne
    | cons d0 ds =>
      cases ds with
      | nil => simp at hd3
      | cons d1 ds1 =>
        cases ds1 with
        | nil => simp at hd3
        | cons d2 ds2 =>
          cases ds2 with
          | cons _ _ => simp at hd3
          | nil =>
            cases e with
            | nil => exact absurd rfl hene
            | cons e0 es =>
              cases es with
              | nil => simp at he4
              | cons e1 es1 =>
                cases es1 with
                | nil => simp at he4
                | cons e2 es2 =>
                  cases es2 with
                  | nil => simp at he4
                  | cons e3 es3 =>
                    cases es3 with
                    | cons _ _ => simp at he4
                    | nil =>
                      have hd2nz : d2 ≠ 0 := by simpa using hdlast
                      have htop : d2 * e3 = 1 := by
                        have h5 := hde 5
                        simpa [polyMulFp, polyScale, polyAdd, coeffAt, modPolyX5Sub3,
                               Fp.add_zero, Fp.zero_add] using h5
                      have he3_eq : e3 = fpInv d2 := by
                        calc e3 = 1 * e3 := (Fp.one_mul _).symm
                          _ = (fpInv d2 * d2) * e3 := by rw [fp_inv_mul hd2nz]
                          _ = fpInv d2 * (d2 * e3) := Fp.mul_assoc _ _ _
                          _ = fpInv d2 * 1 := by rw [htop]
                          _ = fpInv d2 := Fp.mul_one _
                      let sc := fpInv d2
                      let dm : List Fp := [sc * d0, sc * d1, 1]
                      let em : List Fp := [d2 * e0, d2 * e1, d2 * e2, 1]
                      have hdm_eq : polyEq dm (polyScale sc [d0, d1, d2]) := by
                        intro i
                        have hsc : sc * d2 = 1 := fp_inv_mul hd2nz
                        cases i with
                        | zero => rfl
                        | succ i =>
                          cases i with
                          | zero => rfl
                          | succ i =>
                            cases i with
                            | zero => exact hsc.symm
                            | succ _ => rfl
                      have hem_eq : polyEq em (polyScale d2 [e0, e1, e2, e3]) := by
                        intro i
                        cases i with
                        | zero => rfl
                        | succ i =>
                          cases i with
                          | zero => rfl
                          | succ i =>
                            cases i with
                            | zero => rfl
                            | succ i =>
                              cases i with
                              | zero => exact htop.symm
                              | succ _ => rfl
                      have hprod : polyEq (polyMulFp dm em) modPolyX5Sub3 := by
                        intro i
                        rw [polyEq_mul_right_congr em hdm_eq i,
                            polyEq_mul_left_congr (polyScale sc [d0, d1, d2]) hem_eq i,
                            polyEq_mul_scale_left sc [d0, d1, d2] _ i,
                            coeffAt_polyScale,
                            polyEq_mul_comm_aux [d0, d1, d2] _ i,
                            polyEq_mul_scale_left d2 [e0, e1, e2, e3] [d0, d1, d2] i,
                            coeffAt_polyScale,
                            polyEq_mul_comm_aux [e0, e1, e2, e3] [d0, d1, d2] i,
                            hde i, ← Fp.mul_assoc, fp_inv_mul hd2nz, Fp.one_mul]
                      exact no_quad_factor_x5_sub_3 (sc * d1) (sc * d0) (d2 * e0) (d2 * e1) (d2 * e2) hprod
  have hpPos : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hpne | cons _ _ => simp
  have hqPos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hqne | cons _ _ => simp
  have hcases : p.length = 1 ∨ p.length = 2 ∨ p.length = 3 ∨ p.length = 4 ∨ p.length = 5 ∨ p.length = 6 := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact (no_deg1 p q hpne h2 hpl hmul).elim
  · exact (no_deg2 p q hpne hqne h3 (by omega) hpl hql hmul).elim
  · exact (no_deg2 q p hqne hpne (by omega) h4 hql hpl (polyEq_trans (polyEq_mul_comm_aux q p) hmul)).elim
  · exact (no_deg1 q p hqne (by omega) hql (polyEq_trans (polyEq_mul_comm_aux q p) hmul)).elim
  · exact Or.inr (by omega)

/-- **Every nonzero element of `Fp5 = Fp[X] / (X^5 - 3)` has a multiplicative inverse (pure-`Init`)!** -/
theorem exists_inv {a : Fp5} (ha : a ≠ 0) : ∃ b : Fp5, a * b = 1 := by
  let pa := trimZeros a.toPoly
  have hpa_trim : trimZeros pa = pa :=
    trimZeros_eq_of_coeffAt_eq pa a.toPoly (coeffAt_trimZeros a.toPoly)
  have hmod_trim : trimZeros modPolyX5Sub3 = modPolyX5Sub3 := by decide
  obtain ⟨g, s, t, hg_trim, hbez, ⟨qa, hqa⟩, ⟨qm, hqm⟩⟩ :=
    poly_bezout modPolyX5Sub3.length pa modPolyX5Sub3 hpa_trim hmod_trim (Nat.le_refl _)
  have hpa_ne : pa ≠ [] := by
    intro h0
    apply ha
    have hof : ofPoly pa = 0 := by rw [h0]; rfl
    rw [ofPoly_trimZeros, ofPoly_toPoly] at hof
    exact hof
  have hpa_le : pa.length ≤ 5 :=
    Nat.le_trans (trimZeros_length_le a.toPoly) (Nat.le_refl 5)
  let qm' := trimZeros qm
  have hqm'_trim : trimZeros qm' = qm' :=
    trimZeros_eq_of_coeffAt_eq qm' qm (coeffAt_trimZeros qm)
  have hqm'_mul : polyEq (polyMulFp g qm') modPolyX5Sub3 :=
    polyEq_trans (polyEq_mul_left_congr g (fun i => coeffAt_trimZeros qm i)) hqm
  have hirr := x5_sub_3_irreducible g qm' hg_trim hqm'_trim hqm'_mul
  have hg1 : g.length = 1 := by
    rcases hirr with hg1 | hqm1
    · exact hg1
    · exfalso
      -- If `qm'.length = 1`, then `g.length = 6`, impossible since `g ∣ pa` and `pa.length ≤ 5`!
      have hg_ne : g ≠ [] := by
        intro h0; subst h0
        have h5 : (0 : Fp) = 1 := hqm'_mul 5
        have hv := congrArg Fp.val h5
        rw [Fp.zero_val, Fp.one_val] at hv
        omega
      have hqm'_ne : qm' ≠ [] := by
        cases hq : qm' with | nil => rw [hq] at hqm1; simp at hqm1 | cons _ _ => exact List.cons_ne_nil _ _
      have hgl : g.getLast hg_ne ≠ 0 := getLast_ne_zero_of_trimZeros hg_trim hg_ne
      have hqml : qm'.getLast hqm'_ne ≠ 0 := getLast_ne_zero_of_trimZeros hqm'_trim hqm'_ne
      have hglen6 : g.length = 6 := by
        have h1 := trimZeros_polyMulFp_length hg_ne hqm'_ne hgl hqml
        have h2 := trimZeros_eq_of_coeffAt_eq _ _ hqm'_mul
        rw [h2, hmod_trim] at h1
        have h6 : modPolyX5Sub3.length = 6 := rfl
        omega
      let qa' := trimZeros qa
      have hqa'_mul : polyEq (polyMulFp g qa') pa :=
        polyEq_trans (polyEq_mul_left_congr g (fun i => coeffAt_trimZeros qa i)) hqa
      have hqa'_ne : qa' ≠ [] := by
        intro h0
        have h0eq : polyEq (polyMulFp g []) pa := h0 ▸ hqa'_mul
        have hpa0 : trimZeros pa = [] := by
          rw [trimZeros_eq_of_coeffAt_eq pa (polyMulFp g []) (polyEq_symm h0eq)]
          have hgz : polyEq (polyMulFp g []) [] := fun i => by rw [polyEq_mul_comm_aux g [] i]; rfl
          exact trimZeros_eq_of_coeffAt_eq _ _ hgz
        rw [hpa_trim] at hpa0
        exact hpa_ne hpa0
      have hqal : qa'.getLast hqa'_ne ≠ 0 := trimZeros_getLast_ne_zero qa hqa'_ne
      have h1 := trimZeros_polyMulFp_length hg_ne hqa'_ne hgl hqal
      have h2 := trimZeros_eq_of_coeffAt_eq _ _ hqa'_mul
      rw [h2, hpa_trim] at h1
      have hqaPos : 1 ≤ qa'.length := by
        cases hq : qa' with | nil => exact absurd hq hqa'_ne | cons _ _ => simp
      omega
  cases hge : g with
  | nil => rw [hge] at hg1; simp at hg1
  | cons g0 gs =>
    cases gs with
    | cons _ _ => rw [hge] at hg1; simp at hg1
    | nil =>
      have hg0nz : g0 ≠ 0 :=
        getLast_ne_zero_of_trimZeros (hge ▸ hg_trim) (List.cons_ne_nil g0 [])
      let b : Fp5 := embed (fpInv g0) * ofPoly s
      refine ⟨b, ?_⟩
      have hof : ofPoly (polyAdd (polyMulFp s pa) (polyMulFp t modPolyX5Sub3)) = ofPoly [g0] := by
        rw [← hge]; exact ofPoly_eq_of_polyEq hbez
      rw [ofPoly_polyAdd, ofPoly_polyMulFp, ofPoly_polyMulFp, ofPoly_modPolyX5Sub3,
          mul_zero, add_zero, ofPoly_trimZeros, ofPoly_toPoly] at hof
      have hofg : ofPoly [g0] = embed g0 := by
        apply ext <;> simp [ofPoly, embed, mulX, add, zero, Fp.mul_zero, Fp.add_zero]
      rw [hofg] at hof
      dsimp [b]
      rw [mul_comm a (embed (fpInv g0) * ofPoly s), mul_assoc (embed (fpInv g0)),
          hof, ← embed_mul, fp_inv_mul hg0nz, embed_one]

/-- **Integral Domain Theorem for Goldilocks `Fp^5 = Fp[X] / (X^5 - 3)` (`Fp5.mul_eq_zero`):**
`Fp^5` has ZERO zero divisors (it is a genuine field of order `p^5`). -/
theorem mul_eq_zero {a b : Fp5} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    obtain ⟨invA, hinv⟩ := exists_inv ha
    calc b = 1 * b := (one_mul b).symm
      _ = (invA * a) * b := by rw [mul_comm invA a, hinv]
      _ = invA * (a * b) := mul_assoc invA a b
      _ = invA * 0 := by rw [h]
      _ = 0 := mul_zero invA

end Fp5

/-! ## Section 3: Pure-`Init` Counting & Polynomial Root Bound over `Fp^5` (`|Fp^5| = p^5`) -/

/-- Exact count of elements `α ∈ Fp^5` satisfying boolean predicate `P : Fp5 → Bool`. -/
def countFp5 (P : Fp5 → Bool) : Nat :=
  sumFinNat goldilocksP fun i0 =>
    sumFinNat goldilocksP fun i1 =>
      sumFinNat goldilocksP fun i2 =>
        sumFinNat goldilocksP fun i3 =>
          countFin goldilocksP fun i4 =>
            P ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩,
               ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩

private theorem sumFinNat_mono : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i ≤ g i) → sumFinNat n f ≤ sumFinNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [sumFinNat]
    have h1 := h ⟨n, Nat.lt_succ_self n⟩
    have h2 := sumFinNat_mono n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    omega

private theorem sumFinNat_add : ∀ (n : Nat) (f g : Fin n → Nat),
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFinNat, sumFinNat_add n]
    omega

private theorem sumFinNat_const : ∀ (n c : Nat), sumFinNat n (fun _ => c) = n * c
  | 0, _ => by simp [sumFinNat]
  | n + 1, c => by simp only [sumFinNat, sumFinNat_const n c, Nat.succ_mul]; omega

private theorem sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  rw [sumFinNat_const, Nat.mul_zero]

private theorem sumFinNat_ite_eq : ∀ (n : Nat) (a : Fin n) (c : Nat),
    sumFinNat n (fun i => if i = a then c else 0) = c
  | 0, a, _ => Fin.elim0 a
  | n + 1, a, c => by
    simp only [sumFinNat]
    by_cases ha : a.val = n
    · have haEq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a := Fin.ext ha.symm
      have hrest : (fun i : Fin n => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a then c else 0) =
          fun _ => 0 := by
        funext i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ a := fun h => by
          have hv : i.val = a.val := congrArg (Fin.val (n := n + 1)) h
          omega
        simp [hne]
      simp only [haEq, ↓reduceIte, hrest, sumFinNat_zero, Nat.add_zero]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := fun h => ha (congrArg Fin.val h).symm
      have hlt : a.val < n := by omega
      have hrest : (fun i : Fin n => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a then c else 0) =
          fun i : Fin n => if i = ⟨a.val, hlt⟩ then c else 0 := by
        funext i
        by_cases hi : i.val = a.val
        · have h2 : i = ⟨a.val, hlt⟩ := Fin.ext hi
          simp [h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ a := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨a.val, hlt⟩ := fun h => hi (congrArg Fin.val h)
          simp only [h2, ↓reduceIte]
          by_cases h' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a
          · exact absurd h' h1
          · simp [h']
      simp only [hne, ↓reduceIte, Nat.zero_add, hrest]
      exact sumFinNat_ite_eq n ⟨a.val, hlt⟩ c

theorem countFp5_total : countFp5 (fun _ => true) = goldilocksP ^ 5 := by
  unfold countFp5
  simp only [countFin_true, sumFinNat_const]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

theorem countFp5_false : countFp5 (fun _ => false) = 0 := by
  unfold countFp5
  simp only [countFin_false, sumFinNat_zero]

theorem countFp5_mono {P Q : Fp5 → Bool} (h : ∀ x, P x = true → Q x = true) :
    countFp5 P ≤ countFp5 Q := by
  unfold countFp5
  apply sumFinNat_mono; intro i0
  apply sumFinNat_mono; intro i1
  apply sumFinNat_mono; intro i2
  apply sumFinNat_mono; intro i3
  apply countFin_mono; intro i4 hi4
  exact h _ hi4

theorem countFp5_or_le (P Q : Fp5 → Bool) :
    countFp5 (fun x => P x || Q x) ≤ countFp5 P + countFp5 Q := by
  unfold countFp5
  have hstep : ∀ i0 i1 i2 i3 : Fin goldilocksP,
      countFin goldilocksP (fun i4 => P ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩, ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩ ||
                                      Q ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩, ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩) ≤
      countFin goldilocksP (fun i4 => P ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩, ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩) +
      countFin goldilocksP (fun i4 => Q ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩, ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩) :=
    fun i0 i1 i2 i3 => countFin_or_le goldilocksP _ _
  calc _ ≤ sumFinNat goldilocksP (fun i0 => sumFinNat goldilocksP (fun i1 => sumFinNat goldilocksP (fun i2 => sumFinNat goldilocksP (fun i3 =>
            countFin goldilocksP (fun i4 => P ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩, ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩) +
            countFin goldilocksP (fun i4 => Q ⟨⟨i0.val, i0.isLt⟩, ⟨i1.val, i1.isLt⟩, ⟨i2.val, i2.isLt⟩, ⟨i3.val, i3.isLt⟩, ⟨i4.val, i4.isLt⟩⟩))))) := by
        apply sumFinNat_mono; intro i0; apply sumFinNat_mono; intro i1; apply sumFinNat_mono; intro i2; apply sumFinNat_mono; intro i3
        exact hstep i0 i1 i2 i3
    _ = countFp5 P + countFp5 Q := by
        simp only [sumFinNat_add, countFp5]

theorem countFp5_eq_point (α : Fp5) : countFp5 (fun x => decide (x = α)) = 1 := by
  unfold countFp5
  let a0 : Fin goldilocksP := ⟨α.c0.val, α.c0.isLt⟩
  let a1 : Fin goldilocksP := ⟨α.c1.val, α.c1.isLt⟩
  let a2 : Fin goldilocksP := ⟨α.c2.val, α.c2.isLt⟩
  let a3 : Fin goldilocksP := ⟨α.c3.val, α.c3.isLt⟩
  let a4 : Fin goldilocksP := ⟨α.c4.val, α.c4.isLt⟩
  have h4 : ∀ i0 i1 i2 i3 : Fin goldilocksP,
      countFin goldilocksP (fun i4 =>
        decide (Fp5.mk ⟨i0.val, i0.isLt⟩ ⟨i1.val, i1.isLt⟩ ⟨i2.val, i2.isLt⟩ ⟨i3.val, i3.isLt⟩ ⟨i4.val, i4.isLt⟩ = α)) =
      if i0 = a0 then (if i1 = a1 then (if i2 = a2 then (if i3 = a3 then 1 else 0) else 0) else 0) else 0 := by
    intro i0 i1 i2 i3
    by_cases h0 : i0 = a0
    · by_cases h1 : i1 = a1
      · by_cases h2 : i2 = a2
        · by_cases h3 : i3 = a3
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            have heq : (fun i4 : Fin goldilocksP =>
                decide (Fp5.mk ⟨a0.val, a0.isLt⟩ ⟨a1.val, a1.isLt⟩ ⟨a2.val, a2.isLt⟩ ⟨a3.val, a3.isLt⟩ ⟨i4.val, i4.isLt⟩ = α)) =
                fun i4 : Fin goldilocksP => decide (i4 = a4) := by
              funext i4
              by_cases h4eq : i4 = a4
              · subst h4eq
                have hα : Fp5.mk ⟨a0.val, a0.isLt⟩ ⟨a1.val, a1.isLt⟩ ⟨a2.val, a2.isLt⟩ ⟨a3.val, a3.isLt⟩ ⟨a4.val, a4.isLt⟩ = α := by
                  cases α; rfl
                simp [hα]
              · have hne : Fp5.mk ⟨a0.val, a0.isLt⟩ ⟨a1.val, a1.isLt⟩ ⟨a2.val, a2.isLt⟩ ⟨a3.val, a3.isLt⟩ ⟨i4.val, i4.isLt⟩ ≠ α := by
                  intro he
                  exact h4eq (Fin.ext (congrArg (fun z => z.c4.val) he))
                simp [hne, h4eq]
            rw [heq]; exact countFin_eq_point goldilocksP a4
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            have hf : (fun i4 : Fin goldilocksP =>
                decide (Fp5.mk ⟨a0.val, a0.isLt⟩ ⟨a1.val, a1.isLt⟩ ⟨a2.val, a2.isLt⟩ ⟨i3.val, i3.isLt⟩ ⟨i4.val, i4.isLt⟩ = α)) = fun _ => false := by
              funext i4; apply decide_eq_false; intro he; exact h3 (Fin.ext (congrArg (fun z => z.c3.val) he))
            rw [hf, countFin_false]
        · simp only [h0, h1, h2, ↓reduceIte]
          have hf : (fun i4 : Fin goldilocksP =>
              decide (Fp5.mk ⟨a0.val, a0.isLt⟩ ⟨a1.val, a1.isLt⟩ ⟨i2.val, i2.isLt⟩ ⟨i3.val, i3.isLt⟩ ⟨i4.val, i4.isLt⟩ = α)) = fun _ => false := by
            funext i4; apply decide_eq_false; intro he; exact h2 (Fin.ext (congrArg (fun z => z.c2.val) he))
          rw [hf, countFin_false]
      · simp only [h0, h1, ↓reduceIte]
        have hf : (fun i4 : Fin goldilocksP =>
            decide (Fp5.mk ⟨a0.val, a0.isLt⟩ ⟨i1.val, i1.isLt⟩ ⟨i2.val, i2.isLt⟩ ⟨i3.val, i3.isLt⟩ ⟨i4.val, i4.isLt⟩ = α)) = fun _ => false := by
          funext i4; apply decide_eq_false; intro he; exact h1 (Fin.ext (congrArg (fun z => z.c1.val) he))
        rw [hf, countFin_false]
    · simp only [h0, ↓reduceIte]
      have hf : (fun i4 : Fin goldilocksP =>
          decide (Fp5.mk ⟨i0.val, i0.isLt⟩ ⟨i1.val, i1.isLt⟩ ⟨i2.val, i2.isLt⟩ ⟨i3.val, i3.isLt⟩ ⟨i4.val, i4.isLt⟩ = α)) = fun _ => false := by
        funext i4; apply decide_eq_false; intro he; exact h0 (Fin.ext (congrArg (fun z => z.c0.val) he))
      rw [hf, countFin_false]
  rw [sumFinNat_congr fun i0 => sumFinNat_congr fun i1 => sumFinNat_congr fun i2 => sumFinNat_congr fun i3 => h4 i0 i1 i2 i3]
  have hcollapse : ∀ i0 i1 i2 : Fin goldilocksP,
      sumFinNat goldilocksP (fun i3 => if i0 = a0 then (if i1 = a1 then (if i2 = a2 then (if i3 = a3 then 1 else 0) else 0) else 0) else 0) =
      if i0 = a0 then (if i1 = a1 then (if i2 = a2 then 1 else 0) else 0) else 0 := by
    intro i0 i1 i2
    by_cases h0 : i0 = a0 <;> by_cases h1 : i1 = a1 <;> by_cases h2 : i2 = a2 <;>
      simp [h0, h1, h2, sumFinNat_zero, sumFinNat_ite_eq]
  rw [sumFinNat_congr fun i0 => sumFinNat_congr fun i1 => sumFinNat_congr fun i2 => hcollapse i0 i1 i2]
  have hcollapse2 : ∀ i0 i1 : Fin goldilocksP,
      sumFinNat goldilocksP (fun i2 => if i0 = a0 then (if i1 = a1 then (if i2 = a2 then 1 else 0) else 0) else 0) =
      if i0 = a0 then (if i1 = a1 then 1 else 0) else 0 := by
    intro i0 i1
    by_cases h0 : i0 = a0 <;> by_cases h1 : i1 = a1 <;>
      simp [h0, h1, sumFinNat_zero, sumFinNat_ite_eq]
  rw [sumFinNat_congr fun i0 => sumFinNat_congr fun i1 => hcollapse2 i0 i1]
  have hcollapse3 : ∀ i0 : Fin goldilocksP,
      sumFinNat goldilocksP (fun i1 => if i0 = a0 then (if i1 = a1 then 1 else 0) else 0) =
      if i0 = a0 then 1 else 0 := by
    intro i0
    by_cases h0 : i0 = a0 <;> simp [h0, sumFinNat_zero, sumFinNat_ite_eq]
  rw [sumFinNat_congr hcollapse3, sumFinNat_ite_eq]

/-! ### Univariate Polynomials over `Fp^5` & Root Bound (`≤ N - 1` roots in `Fp^5`) -/

def evalPoly5 : List Fp5 → Fp5 → Fp5
  | [], _ => 0
  | c :: rest, x => c + x * evalPoly5 rest x

def polyAdd5 : List Fp5 → List Fp5 → List Fp5
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd5 xs ys

def polyScale5 (s : Fp5) : List Fp5 → List Fp5
  | [] => []
  | c :: rest => (s * c) :: polyScale5 s rest

def factorPoly5 (α : Fp5) : List Fp5 → List Fp5
  | [] => []
  | [_] => []
  | _ :: rest => polyAdd5 rest (polyScale5 α (factorPoly5 α rest))

def trimZeros5 : List Fp5 → List Fp5
  | [] => []
  | c :: rest =>
    match trimZeros5 rest with
    | [] => if c = 0 then [] else [c]
    | t :: ts => c :: t :: ts

private theorem evalPoly5_polyAdd5 : ∀ (p q : List Fp5) (x : Fp5),
    evalPoly5 (polyAdd5 p q) x = evalPoly5 p x + evalPoly5 q x
  | [], q, x => by simp [polyAdd5, evalPoly5, Fp5.zero_add]
  | p, [], x => by cases p <;> simp [polyAdd5, evalPoly5, Fp5.add_zero]
  | a :: p, b :: q, x => by
    simp only [polyAdd5, evalPoly5, evalPoly5_polyAdd5 p q x, Fp5.left_distrib]
    calc (a + b) + (x * evalPoly5 p x + x * evalPoly5 q x)
        = a + (b + (x * evalPoly5 p x + x * evalPoly5 q x)) := Fp5.add_assoc _ _ _
      _ = a + ((b + x * evalPoly5 p x) + x * evalPoly5 q x) := by rw [Fp5.add_assoc]
      _ = a + ((x * evalPoly5 p x + b) + x * evalPoly5 q x) := by rw [Fp5.add_comm b]
      _ = a + (x * evalPoly5 p x + (b + x * evalPoly5 q x)) := by rw [Fp5.add_assoc]
      _ = (a + x * evalPoly5 p x) + (b + x * evalPoly5 q x) := (Fp5.add_assoc _ _ _).symm

private theorem evalPoly5_polyScale5 (s : Fp5) : ∀ (p : List Fp5) (x : Fp5),
    evalPoly5 (polyScale5 s p) x = s * evalPoly5 p x
  | [], _ => by simp [polyScale5, evalPoly5, Fp5.mul_zero]
  | c :: rest, x => by
    simp only [polyScale5, evalPoly5, evalPoly5_polyScale5 s rest x, Fp5.left_distrib]
    congr 1; rw [← Fp5.mul_assoc, Fp5.mul_comm x s, Fp5.mul_assoc]

private theorem evalPoly5_factorPoly5 (α : Fp5) : ∀ (p : List Fp5) (x : Fp5),
    evalPoly5 p x - evalPoly5 p α = (x - α) * evalPoly5 (factorPoly5 α p) x
  | [], x => by simp [factorPoly5, evalPoly5, Fp5.sub_self, Fp5.mul_zero]
  | [_], x => by simp only [factorPoly5, evalPoly5, Fp5.mul_zero, Fp5.add_zero, Fp5.sub_self]
  | c :: b :: rest, x => by
    have ih := evalPoly5_factorPoly5 α (b :: rest) x
    simp only [factorPoly5, evalPoly5_polyAdd5, evalPoly5_polyScale5]
    show (c + x * evalPoly5 (b :: rest) x) - (c + α * evalPoly5 (b :: rest) α) =
      (x - α) * (evalPoly5 (b :: rest) x + α * evalPoly5 (factorPoly5 α (b :: rest)) x)
    rw [Fp5.left_distrib, ← Fp5.mul_assoc, Fp5.mul_comm (x - α) α, Fp5.mul_assoc, ← ih]
    rw [Fp5.sub_mul, Fp5.mul_sub]
    let rx := evalPoly5 (b :: rest) x
    let ra := evalPoly5 (b :: rest) α
    have hlhs : (c + x * rx) - (c + α * ra) = x * rx - α * ra := by
      rw [Fp5.sub_eq_add_neg, Fp5.neg_add]
      calc (c + x * rx) + (-c + -(α * ra))
          = (c + -c) + (x * rx + -(α * ra)) := by
            rw [Fp5.add_assoc, ← Fp5.add_assoc (x * rx) (-c), Fp5.add_comm (x * rx) (-c),
                Fp5.add_assoc (-c) (x * rx), ← Fp5.add_assoc]
        _ = 0 + (x * rx - α * ra) := by rw [Fp5.add_neg_cancel]; rfl
        _ = x * rx - α * ra := Fp5.zero_add _
    have hrhs : (x * rx - α * rx) + (α * rx - α * ra) = x * rx - α * ra := by
      rw [Fp5.sub_eq_add_neg, Fp5.sub_eq_add_neg, Fp5.sub_eq_add_neg]
      calc (x * rx + -(α * rx)) + (α * rx + -(α * ra))
          = x * rx + ((-(α * rx) + α * rx) + -(α * ra)) := by
            rw [Fp5.add_assoc, ← Fp5.add_assoc (-(α * rx)) (α * rx)]
        _ = x * rx + (0 + -(α * ra)) := by rw [Fp5.neg_add_cancel]
        _ = x * rx + -(α * ra) := by rw [Fp5.zero_add]
    exact hlhs.trans hrhs.symm

private theorem polyScale5_length (s : Fp5) : ∀ p : List Fp5, (polyScale5 s p).length = p.length
  | [] => rfl
  | _ :: rest => by simp [polyScale5, polyScale5_length s rest]

private theorem polyAdd5_length : ∀ (p q : List Fp5),
    (polyAdd5 p q).length = max p.length q.length
  | [], q => by simp [polyAdd5]
  | p, [] => by cases p <;> simp [polyAdd5]
  | _ :: p, _ :: q => by simp [polyAdd5, polyAdd5_length p q]

private theorem polyAdd5_getLast_of_lt : ∀ (p q : List Fp5) (hp : p ≠ []) (hlt : q.length < p.length),
    (polyAdd5 p q).getLast (by
      intro h; have hlen := congrArg List.length h
      rw [polyAdd5_length] at hlen
      cases p with | nil => exact hp rfl | cons _ _ => simp at hlen) = p.getLast hp
  | [], _, hp, _ => absurd rfl hp
  | _ :: _, [], _, _ => by simp [polyAdd5]
  | _ :: p, _ :: q, _, hlt => by
    cases p with
    | nil => simp at hlt
    | cons p1 ps =>
      have hp' : p1 :: ps ≠ [] := List.cons_ne_nil _ _
      have hlt' : q.length < (p1 :: ps).length := by simp at hlt ⊢; omega
      have hne : polyAdd5 (p1 :: ps) q ≠ [] := by
        intro h; have hlen := congrArg List.length h; rw [polyAdd5_length] at hlen; simp at hlen
      simp only [polyAdd5, List.getLast_cons hne, List.getLast_cons hp']
      exact polyAdd5_getLast_of_lt (p1 :: ps) q hp' hlt'

private theorem factorPoly5_length (α : Fp5) : ∀ p : List Fp5,
    (factorPoly5 α p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [factorPoly5, polyAdd5_length, polyScale5_length, factorPoly5_length α (b :: rest)]
    simp

private theorem factorPoly5_getLast (α : Fp5) : ∀ (p : List Fp5) (hlen : 2 ≤ p.length),
    (factorPoly5 α p).getLast (by
      intro h; have hl := congrArg List.length h
      rw [factorPoly5_length] at hl; simp at hl; omega) =
      p.getLast (by intro h; subst h; simp at hlen)
  | [], hlen => by simp at hlen
  | [_], hlen => by simp at hlen
  | _ :: b :: rest, _ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    have hlt : (polyScale5 α (factorPoly5 α (b :: rest))).length < (b :: rest).length := by
      rw [polyScale5_length, factorPoly5_length]; simp
    have hEq := polyAdd5_getLast_of_lt (b :: rest) (polyScale5 α (factorPoly5 α (b :: rest))) hne hlt
    simpa [factorPoly5, List.getLast_cons hne] using hEq

private theorem poly_root_bound_monic5 :
    ∀ (m : Nat) (p : List Fp5) (hlen : p.length = m + 1),
      p.getLast (by intro h; subst h; simp at hlen) ≠ 0 →
      countFp5 (fun x => decide (evalPoly5 p x = 0)) ≤ m
  | 0, p, hlen, hlast => by
    cases p with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | nil =>
        have hc : c ≠ 0 := by simpa using hlast
        have hfalse : (fun x : Fp5 => decide (evalPoly5 [c] x = 0)) = fun _ => false := by
          funext x; apply decide_eq_false
          simpa [evalPoly5, Fp5.mul_zero, Fp5.add_zero] using hc
        rw [hfalse, countFp5_false]
      | cons _ _ => simp at hlen
  | m + 1, p, hlen, hlast => by
    by_cases hroot : ∃ α : Fp5, evalPoly5 p α = 0
    · obtain ⟨α, hα⟩ := hroot
      let q := factorPoly5 α p
      have hqlen : q.length = m + 1 := by dsimp [q]; rw [factorPoly5_length, hlen]; omega
      have hqlast : q.getLast (by intro h; rw [h] at hqlen; simp at hqlen) ≠ 0 := by
        dsimp [q]; rw [factorPoly5_getLast α p (by omega)]; exact hlast
      have hsub : ∀ x : Fp5,
          decide (evalPoly5 p x = 0) = true →
          (decide (x = α) || decide (evalPoly5 q x = 0)) = true := by
        intro x hx
        have hpx : evalPoly5 p x = 0 := of_decide_eq_true hx
        have hfac : (x - α) * evalPoly5 q x = 0 := by
          rw [← evalPoly5_factorPoly5 α p x, hpx, hα, Fp5.sub_self]
        rcases Fp5.mul_eq_zero hfac with hxa | hqx
        · rw [Fp5.sub_eq_zero.mp hxa]; simp
        · rw [hqx]; simp
      have h1 := countFp5_mono hsub
      have h2 := countFp5_or_le (fun x => decide (x = α)) (fun x => decide (evalPoly5 q x = 0))
      have h3 := countFp5_eq_point α
      have h4 := poly_root_bound_monic5 m q hqlen hqlast
      omega
    · have hfalse : (fun x : Fp5 => decide (evalPoly5 p x = 0)) = fun _ => false := by
        funext x; apply decide_eq_false; intro hx; exact hroot ⟨x, hx⟩
      rw [hfalse, countFp5_false]; exact Nat.zero_le _

private theorem evalPoly5_trimZeros5 : ∀ (p : List Fp5) (x : Fp5),
    evalPoly5 (trimZeros5 p) x = evalPoly5 p x
  | [], _ => rfl
  | c :: rest, x => by
    have ih := evalPoly5_trimZeros5 rest x
    simp only [trimZeros5]
    cases heq : trimZeros5 rest with
    | nil =>
      have hrest0 : evalPoly5 rest x = 0 := by rw [← ih, heq]; rfl
      by_cases hc : c = 0 <;> simp [hc, evalPoly5, hrest0, Fp5.mul_zero, Fp5.add_zero]
    | cons t ts => simp only [evalPoly5, ← ih, heq]

private theorem trimZeros5_length_le : ∀ p : List Fp5, (trimZeros5 p).length ≤ p.length
  | [] => Nat.le_refl 0
  | c :: rest => by
    have ih := trimZeros5_length_le rest
    simp only [trimZeros5]
    cases heq : trimZeros5 rest with
    | nil => by_cases hc : c = 0 <;> simp [hc]
    | cons t ts => rw [heq] at ih; simp at ih ⊢; omega

private theorem trimZeros5_cons_getLast_ne_zero (c : Fp5) :
    ∀ (t : List Fp5), (∀ h : t ≠ [], t.getLast h ≠ 0) →
      ∀ (hne : (match t with | [] => if c = 0 then [] else [c] | x :: xs => c :: x :: xs) ≠ []),
      (match t with | [] => if c = 0 then [] else [c] | x :: xs => c :: x :: xs).getLast hne ≠ 0
  | [], _, hne => by by_cases hc : c = 0 <;> simp [hc] at hne ⊢
  | x :: xs, ht, _ => by simpa using ht (List.cons_ne_nil x xs)

private theorem trimZeros5_getLast_ne_zero : ∀ (p : List Fp5) (hne : trimZeros5 p ≠ []),
    (trimZeros5 p).getLast hne ≠ 0
  | [], hne => absurd rfl hne
  | c :: rest, hne =>
    trimZeros5_cons_getLast_ne_zero c (trimZeros5 rest) (trimZeros5_getLast_ne_zero rest) hne

private theorem trimZeros5_ne_nil_of_mem_ne_zero :
    ∀ (p : List Fp5), (∃ c ∈ p, c ≠ 0) → trimZeros5 p ≠ []
  | [], ⟨_, hmem, _⟩ => by simp at hmem
  | c :: rest, ⟨d, hmem, hd⟩ => by
    simp only [List.mem_cons] at hmem
    simp only [trimZeros5]
    cases heq : trimZeros5 rest with
    | nil =>
      rcases hmem with rfl | hrest
      · simp [hd]
      · exact absurd heq (trimZeros5_ne_nil_of_mem_ne_zero rest ⟨d, hrest, hd⟩)
    | cons _ _ => exact List.cons_ne_nil _ _

/-- **Univariate Polynomial Root Bound over Goldilocks `Fp^5` (`poly_root_bound_fp5`):**
any nonzero polynomial of length `N` (degree `< N`) over `Fp^5` has at most `N - 1` roots in `Fp^5`. -/
theorem poly_root_bound_fp5 {p : List Fp5} (hnz : ∃ c ∈ p, c ≠ 0) :
    countFp5 (fun x => decide (evalPoly5 p x = 0)) ≤ p.length - 1 := by
  have hne : trimZeros5 p ≠ [] := trimZeros5_ne_nil_of_mem_ne_zero p hnz
  have hpos : 0 < (trimZeros5 p).length := by
    cases h : trimZeros5 p with | nil => exact absurd h hne | cons _ _ => simp
  have hlen : (trimZeros5 p).length = ((trimZeros5 p).length - 1) + 1 := by omega
  have hlast := trimZeros5_getLast_ne_zero p hne
  have hbound := poly_root_bound_monic5 ((trimZeros5 p).length - 1) (trimZeros5 p) hlen hlast
  have heq : (fun x : Fp5 => decide (evalPoly5 p x = 0)) =
      fun x : Fp5 => decide (evalPoly5 (trimZeros5 p) x = 0) := by
    funext x; rw [evalPoly5_trimZeros5]
  rw [heq]
  have hle := trimZeros5_length_le p
  omega

/-! ## Section 4: Stage-2 `Fp^5` Freivalds Soundness & Stage-1 PCS Pinning Theorems -/

/-- Sum over `Fin n` in `Fp^5`. -/
def sumFinFp5 : (n : Nat) → (Fin n → Fp5) → Fp5
  | 0, _ => 0
  | n + 1, f => sumFinFp5 n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                f ⟨n, Nat.lt_succ_self n⟩

/-- Matrix-vector product of a base-field matrix `X ∈ Fp^{M × N}` with an `Fp^5` vector `v ∈ (Fp^5)^N`. -/
def fpMatVec5 {M N : Nat} (X : Fin M → Fin N → Fp) (v : Fin N → Fp5) : Fin M → Fp5 :=
  fun i => sumFinFp5 N (fun j => Fp5.embed (X i j) * v j)

/-- Vandermonde challenge vector `r(α) = (1, α, α^2, ..., α^{N-1})^T ∈ (Fp^5)^N`. -/
def vandermonde5 (N : Nat) (α : Fp5) : Fin N → Fp5 :=
  fun j => α.pow j.val

private theorem sumFinFp5_add : ∀ (n : Nat) (f g : Fin n → Fp5),
    sumFinFp5 n (fun i => f i + g i) = sumFinFp5 n f + sumFinFp5 n g
  | 0, _, _ => by simp [sumFinFp5, Fp5.add_zero]
  | n + 1, f, g => by
    simp only [sumFinFp5, sumFinFp5_add n]
    let a := sumFinFp5 n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := sumFinFp5 n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨n, Nat.lt_succ_self n⟩
    let d := g ⟨n, Nat.lt_succ_self n⟩
    show (a + b) + (c + d) = (a + c) + (b + d)
    calc (a + b) + (c + d) = a + (b + (c + d)) := Fp5.add_assoc _ _ _
      _ = a + ((b + c) + d) := by rw [Fp5.add_assoc]
      _ = a + ((c + b) + d) := by rw [Fp5.add_comm b c]
      _ = a + (c + (b + d)) := by rw [Fp5.add_assoc]
      _ = (a + c) + (b + d) := (Fp5.add_assoc _ _ _).symm

private theorem sumFinFp5_sub : ∀ (n : Nat) (f g : Fin n → Fp5),
    sumFinFp5 n (fun i => f i - g i) = sumFinFp5 n f - sumFinFp5 n g
  | 0, _, _ => by simp [sumFinFp5, Fp5.sub_self]
  | n + 1, f, g => by
    simp only [sumFinFp5, sumFinFp5_sub n]
    let a := sumFinFp5 n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := sumFinFp5 n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨n, Nat.lt_succ_self n⟩
    let d := g ⟨n, Nat.lt_succ_self n⟩
    show (a - b) + (c - d) = (a + c) - (b + d)
    rw [Fp5.sub_eq_add_neg, Fp5.sub_eq_add_neg, Fp5.sub_eq_add_neg, Fp5.neg_add]
    calc (a + -b) + (c + -d) = a + (-b + (c + -d)) := Fp5.add_assoc _ _ _
      _ = a + ((-b + c) + -d) := by rw [Fp5.add_assoc]
      _ = a + ((c + -b) + -d) := by rw [Fp5.add_comm (-b) c]
      _ = a + (c + (-b + -d)) := by rw [Fp5.add_assoc]
      _ = (a + c) + (-b + -d) := (Fp5.add_assoc _ _ _).symm

private theorem sumFinFp5_mul_left (s : Fp5) : ∀ (n : Nat) (f : Fin n → Fp5),
    s * sumFinFp5 n f = sumFinFp5 n (fun i => s * f i)
  | 0, _ => by simp [sumFinFp5, Fp5.mul_zero]
  | n + 1, f => by simp only [sumFinFp5, Fp5.left_distrib, sumFinFp5_mul_left s n]

private theorem sumFinFp5_mul_right (s : Fp5) : ∀ (n : Nat) (f : Fin n → Fp5),
    sumFinFp5 n f * s = sumFinFp5 n (fun i => f i * s)
  | 0, _ => by simp [sumFinFp5, Fp5.zero_mul]
  | n + 1, f => by simp only [sumFinFp5, Fp5.right_distrib, sumFinFp5_mul_right s n]

private theorem sumFinFp5_zero : ∀ n : Nat, sumFinFp5 n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFinFp5, sumFinFp5_zero n, Fp5.add_zero]

private theorem sumFinFp5_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Fp5),
    sumFinFp5 m (fun i => sumFinFp5 n (fun j => f i j)) =
      sumFinFp5 n (fun j => sumFinFp5 m (fun i => f i j))
  | 0, n, _ => by simp [sumFinFp5, sumFinFp5_zero]
  | m + 1, n, f => by simp only [sumFinFp5]; rw [sumFinFp5_swap m n, ← sumFinFp5_add]

private theorem fp5_embed_sumFinFp : ∀ (n : Nat) (f : Fin n → Fp),
    Fp5.embed (sumFinFp n f) = sumFinFp5 n (fun i => Fp5.embed (f i))
  | 0, _ => rfl
  | n + 1, f => by simp only [sumFinFp, sumFinFp5, Fp5.embed_add, fp5_embed_sumFinFp n]

theorem fpMatVec5_assoc {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (v : Fin N → Fp5) (i : Fin M) :
    fpMatVec5 A (fpMatVec5 B v) i = fpMatVec5 (fpMatMul A B) v i := by
  unfold fpMatVec5 fpMatMul
  have h1 : sumFinFp5 K (fun k => Fp5.embed (A i k) * sumFinFp5 N (fun j => Fp5.embed (B k j) * v j)) =
      sumFinFp5 K (fun k => sumFinFp5 N (fun j => Fp5.embed (A i k) * (Fp5.embed (B k j) * v j))) := by
    congr 1; funext k; exact sumFinFp5_mul_left (Fp5.embed (A i k)) N _
  have h2 : sumFinFp5 N (fun j => Fp5.embed (sumFinFp K (fun k => A i k * B k j)) * v j) =
      sumFinFp5 N (fun j => sumFinFp5 K (fun k => (Fp5.embed (A i k) * Fp5.embed (B k j)) * v j)) := by
    congr 1; funext j
    rw [fp5_embed_sumFinFp, sumFinFp5_mul_right]
    congr 1; funext k; rw [Fp5.embed_mul]
  rw [h1, h2, sumFinFp5_swap]
  congr 1; funext j; congr 1; funext k
  exact (Fp5.mul_assoc _ _ _).symm

private theorem evalPoly5_ofFn : ∀ (N : Nat) (f : Fin N → Fp5) (α : Fp5),
    evalPoly5 (List.ofFn f) α = sumFinFp5 N (fun j => f j * α.pow j.val)
  | 0, _, _ => rfl
  | N + 1, f, α => by
    rw [List.ofFn_succ, evalPoly5, evalPoly5_ofFn N (fun j => f j.succ) α]
    have hshift : ∀ (m : Nat) (g : Fin (m + 1) → Fp5),
        g ⟨0, Nat.zero_lt_succ m⟩ + α * sumFinFp5 m (fun j => g j.succ * α.pow j.val) =
          sumFinFp5 (m + 1) (fun j => g j * α.pow j.val) := by
      intro m
      induction m with
      | zero =>
        intro g
        simp [sumFinFp5, Fp5.pow_zero, Fp5.mul_one, Fp5.mul_zero, Fp5.add_zero, Fp5.zero_add]
      | succ k ih =>
        intro g
        simp only [sumFinFp5]
        rw [Fp5.left_distrib, ← Fp5.add_assoc]
        have hih := ih (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        simp only [Fin.succ] at hih ⊢
        rw [hih]
        congr 1
        rw [← Fp5.mul_assoc, Fp5.mul_comm α (g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩),
            Fp5.mul_assoc, ← Fp5.pow_succ']
    exact hshift N f

/-- Stage-2 `Fp^5` single-challenge Freivalds acceptance predicate: `A (B r(α)) = C r(α)` in `(Fp^5)^M`. -/
def freivaldsFp5Accepts {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (α : Fp5) : Bool :=
  decide (∀ i : Fin M,
    fpMatVec5 A (fpMatVec5 B (vandermonde5 N α)) i = fpMatVec5 C (vandermonde5 N α) i)

/-- **Core Stage-2 `Fp^5` Freivalds Exact Root Count (`stage2_fp5_freivalds_count`):**
if `A * B ≠ C` in `Fp^{M × N}`, then at most `N - 1` out of `p^5` challenges `α ∈ Fp^5`
satisfy `A (B r(α)) = C r(α)`. -/
theorem stage2_fp5_freivalds_count {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFp5 (freivaldsFp5Accepts A B C) ≤ N - 1 ∧ countFp5 (fun _ => true) = goldilocksP ^ 5 := by
  refine ⟨?_, countFp5_total⟩
  obtain ⟨i₀, j₀, hij⟩ := hne
  let dRow : Fin N → Fp5 := fun j => Fp5.embed (fpMatMul A B i₀ j - C i₀ j)
  let poly : List Fp5 := List.ofFn dRow
  have hlen : poly.length = N := List.length_ofFn
  have hnz : ∃ c ∈ poly, c ≠ 0 := by
    refine ⟨dRow j₀, List.mem_ofFn.mpr ⟨j₀, rfl⟩, fun h0 => ?_⟩
    have hc0 : fpMatMul A B i₀ j₀ - C i₀ j₀ = 0 := congrArg Fp5.c0 h0
    exact hij (Fp.sub_eq_zero.mp hc0)
  have hsub : ∀ α : Fp5, freivaldsFp5Accepts A B C α = true →
      decide (evalPoly5 poly α = 0) = true := by
    intro α hacc
    have hall := of_decide_eq_true hacc
    have hrow := hall i₀
    rw [fpMatVec5_assoc] at hrow
    apply decide_eq_true
    dsimp [poly, dRow]
    rw [evalPoly5_ofFn]
    have hsubEq : sumFinFp5 N (fun j => Fp5.embed (fpMatMul A B i₀ j - C i₀ j) * α.pow j.val) =
        fpMatVec5 (fpMatMul A B) (vandermonde5 N α) i₀ - fpMatVec5 C (vandermonde5 N α) i₀ := by
      unfold fpMatVec5 vandermonde5
      rw [← sumFinFp5_sub]
      congr 1; funext j
      rw [Fp5.embed_sub, Fp5.sub_mul]
    rw [hsubEq, hrow, Fp5.sub_self]
  have hle := countFp5_mono hsub
  have hrb := poly_root_bound_fp5 hnz
  rw [hlen] at hrb
  exact Nat.le_trans hle hrb

/-- **Deliverable 3 — Stage-2 `Fp^5` Freivalds Soundness (`stage2_fp5_freivalds_sound`):**
For any `N ≤ 8192` and false `C ≠ A * B` committed in Stage-1 BEFORE `α ∈ Fp^5` is squeezed,
the soundness error satisfies `count / p^5 ≤ (N - 1) / p^5 < 2^{-306}` (and `< 2^{-307}`),
expressed losslessly in exact `ℕ` arithmetic (`count * 2^306 ≤ p^5`). -/
theorem stage2_fp5_freivalds_sound {M K N : Nat}
    (hN : N ≤ 8192)
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFp5 (freivaldsFp5Accepts A B C) ≤ N - 1 ∧
      countFp5 (freivaldsFp5Accepts A B C) * 2 ^ 306 ≤ goldilocksP ^ 5 := by
  have h1 := (stage2_fp5_freivalds_count A B C hne).1
  have h2 : N - 1 ≤ 8191 := by omega
  have h3 : 8191 * 2 ^ 306 ≤ goldilocksP ^ 5 := by decide
  exact ⟨h1, Nat.le_trans (Nat.mul_le_mul_right (2 ^ 306) (Nat.le_trans h1 h2)) h3⟩

/-- Sharp `2^{-307}` corollary for `N ≤ 8192` in `Fp^5`. -/
theorem stage2_fp5_freivalds_sound_307 {M K N : Nat}
    (hN : N ≤ 8192)
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFp5 (freivaldsFp5Accepts A B C) * 2 ^ 307 ≤ goldilocksP ^ 5 := by
  have h1 := (stage2_fp5_freivalds_count A B C hne).1
  have h2 : N - 1 ≤ 8191 := by omega
  have h3 : 8191 * 2 ^ 307 ≤ goldilocksP ^ 5 := by decide
  exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 307) (Nat.le_trans h1 h2)) h3

/-- **End-to-End Integer Stage-2 `Fp^5` Freivalds Soundness (`int_stage2_fp5_freivalds_sound`):**
Combines Goldilocks no-wraparound (`int_matmul_eq_of_mod_p_eq` — covering both checked `INT8`
with `K ≤ 2^{17}` and `FP8 E4M3FN` quire with `K ≤ 2^{27}`) with `stage2_fp5_freivalds_sound`. -/
theorem int_stage2_fp5_freivalds_sound {M K N mMax : Nat}
    (hN : N ≤ 8192)
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) (C : Fin M → Fin N → Int)
    (hA : ∀ i k, Int.natAbs (A i k) ≤ mMax)
    (hB : ∀ k j, Int.natAbs (B k j) ≤ mMax)
    (hC : ∀ i j, Int.natAbs (C i j) < halfP)
    (hK : K * (mMax * mMax) < halfP)
    (hneZ : ∃ i : Fin M, ∃ j : Fin N, intMatMul A B i j ≠ C i j) :
    countFp5
      (freivaldsFp5Accepts
        (fun i r => Fp.ofInt (A i r))
        (fun r j => Fp.ofInt (B r j))
        (fun i j => Fp.ofInt (C i j))) * 2 ^ 306 ≤ goldilocksP ^ 5 := by
  have hneF : ∃ i : Fin M, ∃ j : Fin N,
      fpMatMul (fun i r => Fp.ofInt (A i r)) (fun r j => Fp.ofInt (B r j)) i j ≠
        Fp.ofInt (C i j) := by
    apply Classical.byContradiction
    intro hall
    have hMod : ∀ i j,
        fpMatMul (fun i r => Fp.ofInt (A i r)) (fun r j => Fp.ofInt (B r j)) i j =
          Fp.ofInt (C i j) := by
      intro i j
      apply Classical.byContradiction
      intro hneq
      exact hall ⟨i, j, hneq⟩
    obtain ⟨i, j, hneij⟩ := hneZ
    exact hneij (int_matmul_eq_of_mod_p_eq A B C hA hB hC hK hMod i j)
  exact (stage2_fp5_freivalds_sound hN _ _ _ hneF).2

/-- **Stage-1 PCS Column-Pinning Soundness (`stage1_pin_binding_sound`):**
If two committed degree-`< H` column polynomials `p1, p2 : List Fp` (of length `H ≤ 2^25`)
differ in at least one coefficient, then at most `H - 1` pinning points `z_0 ∈ Fp^5` satisfy
`evalPoly5 (p1.map Fp5.embed) z_0 = evalPoly5 (p2.map Fp5.embed) z_0`, giving binding error
`≤ (H - 1) / p^5 < 2^{-294}` (`< 2^{-128}` QROM even after `2^{64}` quantum queries!). -/
theorem stage1_pin_binding_sound {H : Nat} (hH : H ≤ 2 ^ 25)
    (p1 p2 : Fin H → Fp) (hne : ∃ t : Fin H, p1 t ≠ p2 t) :
    countFp5 (fun z0 =>
      decide (evalPoly5 (List.ofFn (fun t => Fp5.embed (p1 t))) z0 =
              evalPoly5 (List.ofFn (fun t => Fp5.embed (p2 t))) z0)) * 2 ^ 294 ≤
      goldilocksP ^ 5 := by
  obtain ⟨t₀, ht₀⟩ := hne
  let diff : List Fp5 := List.ofFn (fun t => Fp5.embed (p1 t - p2 t))
  have hlen : diff.length = H := List.length_ofFn
  have hnz : ∃ c ∈ diff, c ≠ 0 := by
    refine ⟨Fp5.embed (p1 t₀ - p2 t₀), List.mem_ofFn.mpr ⟨t₀, rfl⟩, fun h0 => ?_⟩
    exact ht₀ (Fp.sub_eq_zero.mp (congrArg Fp5.c0 h0))
  have hsub : ∀ z0 : Fp5,
      decide (evalPoly5 (List.ofFn (fun t => Fp5.embed (p1 t))) z0 =
              evalPoly5 (List.ofFn (fun t => Fp5.embed (p2 t))) z0) = true →
      decide (evalPoly5 diff z0 = 0) = true := by
    intro z0 heq
    have hEq := of_decide_eq_true heq
    apply decide_eq_true
    dsimp [diff]
    rw [evalPoly5_ofFn]
    have hdiff : sumFinFp5 H (fun j => Fp5.embed (p1 j - p2 j) * z0.pow j.val) =
        evalPoly5 (List.ofFn (fun t => Fp5.embed (p1 t))) z0 -
        evalPoly5 (List.ofFn (fun t => Fp5.embed (p2 t))) z0 := by
      rw [evalPoly5_ofFn, evalPoly5_ofFn, ← sumFinFp5_sub]
      congr 1; funext j; rw [Fp5.embed_sub, Fp5.sub_mul]
    rw [hdiff, hEq, Fp5.sub_self]
  have h1 := countFp5_mono hsub
  have hrb := poly_root_bound_fp5 hnz
  rw [hlen] at hrb
  have hle : countFp5 (fun z0 =>
      decide (evalPoly5 (List.ofFn (fun t => Fp5.embed (p1 t))) z0 =
              evalPoly5 (List.ofFn (fun t => Fp5.embed (p2 t))) z0)) ≤ 2 ^ 25 - 1 := by
    have := Nat.le_trans h1 hrb; omega
  have hnum : (2 ^ 25 - 1) * 2 ^ 294 ≤ goldilocksP ^ 5 := by decide
  exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 294) hle) hnum

/-- **Combined Stage-2 + `z_0`-Pinning Union Budget (`stage2_combined_soundness_budget`):**
Even summing `Freivalds` (`N - 1`, `N ≤ 8192`) + `3 × 10 = 30` pinned column polynomials
(`8` data + `off` + `act` per matrix `A, B, C`, height `H ≤ 2^25`), the total algebraic
soundness error in `Fp^5` stays strictly below `2^{-289}` (`≪ 2^{-128}` PQ QROM)! -/
theorem stage2_combined_soundness_budget {N H : Nat} (hN : N ≤ 8192) (hH : H ≤ 2 ^ 25) :
    ((N - 1) + 30 * (H - 1)) * 2 ^ 289 ≤ goldilocksP ^ 5 := by
  have h1 : (N - 1) + 30 * (H - 1) ≤ 8191 + 30 * (2 ^ 25 - 1) := by omega
  have h2 : (8191 + 30 * (2 ^ 25 - 1)) * 2 ^ 289 ≤ goldilocksP ^ 5 := by decide
  exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 289) h1) h2

/-! ### Explicit Pure-`Init` Axiom Fence (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.fp_pow_pm1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp_pow_pm1

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.Fp5.x5_sub_3_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fp5.x5_sub_3_irreducible

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.Fp5.mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fp5.mul_eq_zero

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.stage2_fp5_freivalds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage2_fp5_freivalds_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.int_stage2_fp5_freivalds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_stage2_fp5_freivalds_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.stage1_pin_binding_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage1_pin_binding_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsStage2.stage2_combined_soundness_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stage2_combined_soundness_budget

/-! ## Section 5: Executable Zero-Hash `FreivaldsStage2` Formal Aiur Circuit

Zero online `B2M16` / `Blake2bPacked` hashing of `(A, B, C)` and ZERO 526k `UInt8` tables!
Only the 510-row `ZkmlLuts` (`int8_to_u8` 256 rows + `fp8_decode` 254 rows) is included:
- `load8_a_int8(off)` / `load8_b_int8(off)` / `load8_c_i32(off)` (Stage-1 PCS-bound stream chips!)
- `load8_a_fp8(off)`  / `load8_b_fp8(off)`  / `load8_c_i63(off)` (Stage-1 PCS-bound FP8 stream chips!)
- `verify_stage2_int8(m_tiles, k_tiles, n_tiles, alpha)` (`k = 1` in `Fp^5`, zero `Nil` rows!)
- `verify_stage2_fp8(m_tiles, k_tiles, n_tiles, alpha)` (`k = 1` in `Fp^5`, zero `Nil` rows!)
- `verify_stage2_qkv_int8(t_tiles, d_tiles, n_tiles, alpha, gamma)` (batched Q/K/V, single `X` pass!)
-/

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml
open IxCCAiurZkml.Matmul.Freivalds

def freivaldsStage2Decls : Modules.Program Nat := aiur_library% zkmlLutsNat ⟦
module FreivaldsStage2 {
  type Vec5 = [Field; 5];
  enum YChunk8 { Nil, Cons([Vec5; 8], &YChunk8) }

  inline fn vec5_zero() -> Vec5 { [0, 0, 0, 0, 0] }
  inline fn vec5_one_ext5() -> Vec5 { [1, 0, 0, 0, 0] }

  inline fn vec5_add(a: Vec5, b: Vec5) -> Vec5 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]]
  }

  inline fn vec5_constrain_eq(a: Vec5, b: Vec5) -> () {
    constrain_eq!(a[0], b[0], "stage2 freivalds vec5[0] mismatch");
    constrain_eq!(a[1], b[1], "stage2 freivalds vec5[1] mismatch");
    constrain_eq!(a[2], b[2], "stage2 freivalds vec5[2] mismatch");
    constrain_eq!(a[3], b[3], "stage2 freivalds vec5[3] mismatch");
    constrain_eq!(a[4], b[4], "stage2 freivalds vec5[4] mismatch");
  }

  -- Exact `Fp^5 = Fp[X] / (X^5 - 3)` multiplication (matching `ExtVal5` and `Fp5.mul`).
  inline fn ext5_mul(a: Vec5, b: Vec5) -> Vec5 {
    let c0 = a[0] * b[0] + 3 * (a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1]);
    let c1 = a[0] * b[1] + a[1] * b[0] + 3 * (a[2] * b[4] + a[3] * b[3] + a[4] * b[2]);
    let c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0] + 3 * (a[3] * b[4] + a[4] * b[3]);
    let c3 = a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0] + 3 * (a[4] * b[4]);
    let c4 = a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0];
    [c0, c1, c2, c3, c4]
  }

  -- Scalar-times-`Vec5` 8-lane dot product `acc + ∑_{j=0}^7 v[j] * r[j]` (`5` base muls/elem!).
  inline fn dot8_vec5(acc: Vec5, v: [Field; 8], r: [Vec5; 8]) -> Vec5 {
    let s0 = acc[0] + v[0]*r[0][0] + v[1]*r[1][0] + v[2]*r[2][0] + v[3]*r[3][0]
                    + v[4]*r[4][0] + v[5]*r[5][0] + v[6]*r[6][0] + v[7]*r[7][0];
    let s1 = acc[1] + v[0]*r[0][1] + v[1]*r[1][1] + v[2]*r[2][1] + v[3]*r[3][1]
                    + v[4]*r[4][1] + v[5]*r[5][1] + v[6]*r[6][1] + v[7]*r[7][1];
    let s2 = acc[2] + v[0]*r[0][2] + v[1]*r[1][2] + v[2]*r[2][2] + v[3]*r[3][2]
                    + v[4]*r[4][2] + v[5]*r[5][2] + v[6]*r[6][2] + v[7]*r[7][2];
    let s3 = acc[3] + v[0]*r[0][3] + v[1]*r[1][3] + v[2]*r[2][3] + v[3]*r[3][3]
                    + v[4]*r[4][3] + v[5]*r[5][3] + v[6]*r[6][3] + v[7]*r[7][3];
    let s4 = acc[4] + v[0]*r[0][4] + v[1]*r[1][4] + v[2]*r[2][4] + v[3]*r[3][4]
                    + v[4]*r[4][4] + v[5]*r[5][4] + v[6]*r[6][4] + v[7]*r[7][4];
    [s0, s1, s2, s3, s4]
  }

  -- Check `b ∈ [0, 255]` via the existing 256-row `ZkmlLuts::int8_to_u8` LUT (`b - 128 ∈ [-128, 127]`).
  -- ZERO extra static table rows and ZERO 526k `UInt8` tables!
  inline fn check_u8(b: Field) -> () {
    let _ = ZkmlLuts::int8_to_u8(b - 128);
  }

  -- Check `x ∈ [0, 2^32 - 1]` via built-in `"u32.bytes"` + 4× `check_u8`.
  inline fn check_u32(u: Field) -> () {
    let bs = hint::<[Field; 4]>("u32.bytes", u);
    check_u8(bs[0]); check_u8(bs[1]); check_u8(bs[2]); check_u8(bs[3]);
    constrain_eq!(bs[0] + 256 * bs[1] + 65536 * bs[2] + 16777216 * bs[3], u, "stage2 u32 range");
  }

  -- Check signed `c ∈ [-2^31, 2^31 - 1]` (`u = c + 2^31 ∈ [0, 2^32 - 1]`).
  inline fn check_i32(c: Field) -> () {
    check_u32(c + 2147483648);
  }

  -- Check signed `FP8 E4M3FN` quire `c ∈ [-2^62, 2^62 - 1] ⊂ [-halfP, +halfP]`
  -- via built-in `"bytes_le"` (`u = c + 2^62 < 2^63`: `bs[7] ∈ [0, 127]`).
  inline fn check_i63(c: Field) -> () {
    let u = c + 4611686018427387904;
    let bs = hint::<[Field; 8]>("bytes_le", u);
    check_u8(bs[0]); check_u8(bs[1]); check_u8(bs[2]); check_u8(bs[3]);
    check_u8(bs[4]); check_u8(bs[5]); check_u8(bs[6]);
    check_u8(bs[7]);
    let _ = ZkmlLuts::int8_to_u8(bs[7]);
    let lo = bs[0] + 256 * bs[1] + 65536 * bs[2] + 16777216 * bs[3];
    let hi = bs[4] + 256 * bs[5] + 65536 * bs[6] + 16777216 * bs[7];
    constrain_eq!(lo + 4294967296 * hi, u, "stage2 i63 quire range");
  }

  -- ── Stage-1 PCS-Bound Stream Chips (1 row per 8 elements, canonical `off = 8*t`, zero `Nil` rows!) ──

  fn load8_a_int8(off: Field) -> [Field; 8] {
    let x = hint::<[Field; 8]>("stark.io.read8", (0, off));
    let _ = ZkmlLuts::int8_to_u8(x[0]); let _ = ZkmlLuts::int8_to_u8(x[1]);
    let _ = ZkmlLuts::int8_to_u8(x[2]); let _ = ZkmlLuts::int8_to_u8(x[3]);
    let _ = ZkmlLuts::int8_to_u8(x[4]); let _ = ZkmlLuts::int8_to_u8(x[5]);
    let _ = ZkmlLuts::int8_to_u8(x[6]); let _ = ZkmlLuts::int8_to_u8(x[7]);
    x
  }

  fn load8_b_int8(off: Field, b_tag: Field) -> [Field; 8] {
    constrain_eq!(b_tag, 1, "stage2 b_int8 chip tag");
    let x = hint::<[Field; 8]>("stark.io.read8", (1, off));
    let _ = ZkmlLuts::int8_to_u8(x[0]); let _ = ZkmlLuts::int8_to_u8(x[1]);
    let _ = ZkmlLuts::int8_to_u8(x[2]); let _ = ZkmlLuts::int8_to_u8(x[3]);
    let _ = ZkmlLuts::int8_to_u8(x[4]); let _ = ZkmlLuts::int8_to_u8(x[5]);
    let _ = ZkmlLuts::int8_to_u8(x[6]); let _ = ZkmlLuts::int8_to_u8(x[7]);
    x
  }

  fn load8_c_i32(off: Field) -> [Field; 8] {
    let x = hint::<[Field; 8]>("stark.io.read8", (2, off));
    check_i32(x[0]); check_i32(x[1]); check_i32(x[2]); check_i32(x[3]);
    check_i32(x[4]); check_i32(x[5]); check_i32(x[6]); check_i32(x[7]);
    x
  }

  fn load8_a_fp8(off: Field) -> [Field; 8] {
    let raw = hint::<[Field; 8]>("stark.io.read8", (0, off));
    [ZkmlLuts::fp8_decode(raw[0]), ZkmlLuts::fp8_decode(raw[1]),
     ZkmlLuts::fp8_decode(raw[2]), ZkmlLuts::fp8_decode(raw[3]),
     ZkmlLuts::fp8_decode(raw[4]), ZkmlLuts::fp8_decode(raw[5]),
     ZkmlLuts::fp8_decode(raw[6]), ZkmlLuts::fp8_decode(raw[7])]
  }

  fn load8_b_fp8(off: Field, b_tag: Field) -> [Field; 8] {
    constrain_eq!(b_tag, 1, "stage2 b_fp8 chip tag");
    let raw = hint::<[Field; 8]>("stark.io.read8", (1, off));
    [ZkmlLuts::fp8_decode(raw[0]), ZkmlLuts::fp8_decode(raw[1]),
     ZkmlLuts::fp8_decode(raw[2]), ZkmlLuts::fp8_decode(raw[3]),
     ZkmlLuts::fp8_decode(raw[4]), ZkmlLuts::fp8_decode(raw[5]),
     ZkmlLuts::fp8_decode(raw[6]), ZkmlLuts::fp8_decode(raw[7])]
  }

  fn load8_c_i63(off: Field) -> [Field; 8] {
    let x = hint::<[Field; 8]>("stark.io.read8", (2, off));
    check_i63(x[0]); check_i63(x[1]); check_i63(x[2]); check_i63(x[3]);
    check_i63(x[4]); check_i63(x[5]); check_i63(x[6]); check_i63(x[7]);
    x
  }

  fn rev_ychunk8(xs: &YChunk8, acc: &YChunk8) -> &YChunk8 {
    match *xs {
      YChunk8::Nil => acc,
      YChunk8::Cons(chunk, rest) => rev_ychunk8(rest, &YChunk8::Cons(chunk, acc)),
    }
  }

  -- `O(N)` Vandermonde precompute `r_j = α^j ∈ Fp^5` (`0 ≤ j < 8 * n8`).
  fn build_r_ext5(n8_rem: Field, alpha: Vec5, cur: Vec5, acc: &YChunk8) -> &YChunk8 {
    match n8_rem {
      0 => rev_ychunk8(acc, &YChunk8::Nil),
      _ => {
        let r0 = cur;
        let r1 = ext5_mul(r0, alpha);
        let r2 = ext5_mul(r1, alpha);
        let r3 = ext5_mul(r2, alpha);
        let r4 = ext5_mul(r3, alpha);
        let r5 = ext5_mul(r4, alpha);
        let r6 = ext5_mul(r5, alpha);
        let r7 = ext5_mul(r6, alpha);
        let next = ext5_mul(r7, alpha);
        build_r_ext5(n8_rem - 1, alpha, next,
          &YChunk8::Cons([r0, r1, r2, r3, r4, r5, r6, r7], acc))
      },
    }
  }

  -- ── Zero-`Nil`-Terminator Inner Dot Loops (`EXACT` power-of-two row count `MK/8, KN/8, MN/8`!) ──

  fn row_ext5_b_int8(off: Field, r_ptr: &YChunk8, rem: Field, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let x = load8_b_int8(off, 1);
        let next = dot8_vec5(acc, x, rc);
        match rem - 1 {
          0 => (off + 8, next),
          _ => row_ext5_b_int8(off + 8, rest, rem - 1, next),
        }
      },
    }
  }

  fn row_ay_a_int8(off: Field, y_ptr: &YChunk8, rem: Field, acc: Vec5) -> (Field, Vec5) {
    match *y_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(yc, rest) => {
        let x = load8_a_int8(off);
        let next = dot8_vec5(acc, x, yc);
        match rem - 1 {
          0 => (off + 8, next),
          _ => row_ay_a_int8(off + 8, rest, rem - 1, next),
        }
      },
    }
  }

  fn row_ext5_c_i32(off: Field, r_ptr: &YChunk8, rem: Field, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let x = load8_c_i32(off);
        let next = dot8_vec5(acc, x, rc);
        match rem - 1 {
          0 => (off + 8, next),
          _ => row_ext5_c_i32(off + 8, rest, rem - 1, next),
        }
      },
    }
  }

  fn row_ext5_b_fp8(off: Field, r_ptr: &YChunk8, rem: Field, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let x = load8_b_fp8(off, 1);
        let next = dot8_vec5(acc, x, rc);
        match rem - 1 {
          0 => (off + 8, next),
          _ => row_ext5_b_fp8(off + 8, rest, rem - 1, next),
        }
      },
    }
  }

  fn row_ay_a_fp8(off: Field, y_ptr: &YChunk8, rem: Field, acc: Vec5) -> (Field, Vec5) {
    match *y_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(yc, rest) => {
        let x = load8_a_fp8(off);
        let next = dot8_vec5(acc, x, yc);
        match rem - 1 {
          0 => (off + 8, next),
          _ => row_ay_a_fp8(off + 8, rest, rem - 1, next),
        }
      },
    }
  }

  fn row_ext5_c_i63(off: Field, r_ptr: &YChunk8, rem: Field, acc: Vec5) -> (Field, Vec5) {
    match *r_ptr {
      YChunk8::Nil => (off, acc),
      YChunk8::Cons(rc, rest) => {
        let x = load8_c_i63(off);
        let next = dot8_vec5(acc, x, rc);
        match rem - 1 {
          0 => (off + 8, next),
          _ => row_ext5_c_i63(off + 8, rest, rem - 1, next),
        }
      },
    }
  }

  fn pass_b_int8(b_off: Field, k8_rem: Field, n8: Field, r_fwd: &YChunk8, y_rev: &YChunk8) -> &YChunk8 {
    match k8_rem {
      0 => rev_ychunk8(y_rev, &YChunk8::Nil),
      _ => {
        let (o1, y0) = row_ext5_b_int8(b_off, r_fwd, n8, vec5_zero());
        let (o2, y1) = row_ext5_b_int8(o1,    r_fwd, n8, vec5_zero());
        let (o3, y2) = row_ext5_b_int8(o2,    r_fwd, n8, vec5_zero());
        let (o4, y3) = row_ext5_b_int8(o3,    r_fwd, n8, vec5_zero());
        let (o5, y4) = row_ext5_b_int8(o4,    r_fwd, n8, vec5_zero());
        let (o6, y5) = row_ext5_b_int8(o5,    r_fwd, n8, vec5_zero());
        let (o7, y6) = row_ext5_b_int8(o6,    r_fwd, n8, vec5_zero());
        let (o8, y7) = row_ext5_b_int8(o7,    r_fwd, n8, vec5_zero());
        pass_b_int8(o8, k8_rem - 1, n8, r_fwd,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn pass_ac_int8(a_off: Field, c_off: Field, m_rem: Field, k8: Field, n8: Field,
                  r_fwd: &YChunk8, y_fwd: &YChunk8) -> () {
    match m_rem {
      0 => (),
      _ => {
        let (a_next, z) = row_ay_a_int8(a_off, y_fwd, k8, vec5_zero());
        let (c_next, w) = row_ext5_c_i32(c_off, r_fwd, n8, vec5_zero());
        vec5_constrain_eq(z, w);
        pass_ac_int8(a_next, c_next, m_rem - 1, k8, n8, r_fwd, y_fwd)
      },
    }
  }

  fn pass_b_fp8(b_off: Field, k8_rem: Field, n8: Field, r_fwd: &YChunk8, y_rev: &YChunk8) -> &YChunk8 {
    match k8_rem {
      0 => rev_ychunk8(y_rev, &YChunk8::Nil),
      _ => {
        let (o1, y0) = row_ext5_b_fp8(b_off, r_fwd, n8, vec5_zero());
        let (o2, y1) = row_ext5_b_fp8(o1,    r_fwd, n8, vec5_zero());
        let (o3, y2) = row_ext5_b_fp8(o2,    r_fwd, n8, vec5_zero());
        let (o4, y3) = row_ext5_b_fp8(o3,    r_fwd, n8, vec5_zero());
        let (o5, y4) = row_ext5_b_fp8(o4,    r_fwd, n8, vec5_zero());
        let (o6, y5) = row_ext5_b_fp8(o5,    r_fwd, n8, vec5_zero());
        let (o7, y6) = row_ext5_b_fp8(o6,    r_fwd, n8, vec5_zero());
        let (o8, y7) = row_ext5_b_fp8(o7,    r_fwd, n8, vec5_zero());
        pass_b_fp8(o8, k8_rem - 1, n8, r_fwd,
          &YChunk8::Cons([y0, y1, y2, y3, y4, y5, y6, y7], y_rev))
      },
    }
  }

  fn pass_ac_fp8(a_off: Field, c_off: Field, m_rem: Field, k8: Field, n8: Field,
                 r_fwd: &YChunk8, y_fwd: &YChunk8) -> () {
    match m_rem {
      0 => (),
      _ => {
        let (a_next, z) = row_ay_a_fp8(a_off, y_fwd, k8, vec5_zero());
        let (c_next, w) = row_ext5_c_i63(c_off, r_fwd, n8, vec5_zero());
        vec5_constrain_eq(z, w);
        pass_ac_fp8(a_next, c_next, m_rem - 1, k8, n8, r_fwd, y_fwd)
      },
    }
  }

  -- Batched Q/K/V Stage-2 `Fp^5` combiner: `v_comb = v_Q + γ v_K + γ^2 v_V` in `(Fp^5)^D`.
  fn combine_qkv_y_ext5(vq: &YChunk8, vk: &YChunk8, vv: &YChunk8, g: Vec5, g2: Vec5,
                        acc: &YChunk8) -> &YChunk8 {
    match *vq {
      YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
      YChunk8::Cons(cq, rq) => match *vk {
        YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
        YChunk8::Cons(ck, rk) => match *vv {
          YChunk8::Nil => rev_ychunk8(acc, &YChunk8::Nil),
          YChunk8::Cons(cv, rv) => {
            let comb = [
              vec5_add(cq[0], vec5_add(ext5_mul(g, ck[0]), ext5_mul(g2, cv[0]))),
              vec5_add(cq[1], vec5_add(ext5_mul(g, ck[1]), ext5_mul(g2, cv[1]))),
              vec5_add(cq[2], vec5_add(ext5_mul(g, ck[2]), ext5_mul(g2, cv[2]))),
              vec5_add(cq[3], vec5_add(ext5_mul(g, ck[3]), ext5_mul(g2, cv[3]))),
              vec5_add(cq[4], vec5_add(ext5_mul(g, ck[4]), ext5_mul(g2, cv[4]))),
              vec5_add(cq[5], vec5_add(ext5_mul(g, ck[5]), ext5_mul(g2, cv[5]))),
              vec5_add(cq[6], vec5_add(ext5_mul(g, ck[6]), ext5_mul(g2, cv[6]))),
              vec5_add(cq[7], vec5_add(ext5_mul(g, ck[7]), ext5_mul(g2, cv[7])))
            ];
            combine_qkv_y_ext5(rq, rk, rv, g, g2, &YChunk8::Cons(comb, acc))
          },
        },
      },
    }
  }

  fn pass_qkv_xc_int8(x_off: Field, q_off: Field, k_off: Field, v_off: Field,
                      t_rem: Field, d8: Field, n8: Field,
                      r_fwd: &YChunk8, v_comb: &YChunk8, g: Vec5, g2: Vec5) -> () {
    match t_rem {
      0 => (),
      _ => {
        let (x_next, z) = row_ay_a_int8(x_off, v_comb, d8, vec5_zero());
        let (q_next, wq) = row_ext5_c_i32(q_off, r_fwd, n8, vec5_zero());
        let (k_next, wk) = row_ext5_c_i32(k_off, r_fwd, n8, vec5_zero());
        let (v_next, wv) = row_ext5_c_i32(v_off, r_fwd, n8, vec5_zero());
        let w = vec5_add(wq, vec5_add(ext5_mul(g, wk), ext5_mul(g2, wv)));
        vec5_constrain_eq(z, w);
        pass_qkv_xc_int8(x_next, q_next, k_next, v_next, t_rem - 1, d8, n8, r_fwd, v_comb, g, g2)
      },
    }
  }

  -- ── Public Stage-2 PCS-Pinned Entrypoints (`M = 16*m_tiles`, `K = 16*k_tiles`, `N = 16*n_tiles`) ──

  -- Stage-2 PCS-pinned `Fp^5` checked `INT8 × INT8 → Int32` matmul (ZERO online `B2M16` hashing!).
  fn verify_stage2_int8(m_tiles: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5) -> Field {
    check_u32(m_tiles - 1); check_u32(k_tiles - 1); check_u32(n_tiles - 1);
    let m = 16 * m_tiles;
    let k8 = 2 * k_tiles;
    let n8 = 2 * n_tiles;
    let r_fwd = build_r_ext5(n8, alpha, vec5_one_ext5(), &YChunk8::Nil);
    let y_fwd = pass_b_int8(0, k8, n8, r_fwd, &YChunk8::Nil);
    pass_ac_int8(0, 0, m, k8, n8, r_fwd, y_fwd);
    1
  }

  -- Stage-2 PCS-pinned `Fp^5` NaN-rejecting `FP8 E4M3FN` quire matmul (ZERO online `B2M16` hashing!).
  fn verify_stage2_fp8(m_tiles: Field, k_tiles: Field, n_tiles: Field, alpha: Vec5) -> Field {
    check_u32(m_tiles - 1); check_u32(k_tiles - 1); check_u32(n_tiles - 1);
    let m = 16 * m_tiles;
    let k8 = 2 * k_tiles;
    let n8 = 2 * n_tiles;
    let r_fwd = build_r_ext5(n8, alpha, vec5_one_ext5(), &YChunk8::Nil);
    let y_fwd = pass_b_fp8(0, k8, n8, r_fwd, &YChunk8::Nil);
    pass_ac_fp8(0, 0, m, k8, n8, r_fwd, y_fwd);
    1
  }

  -- Stage-2 PCS-pinned `Fp^5` batched Q/K/V `INT8` projection (`3×` fewer `X` checks, ZERO hashing!).
  fn verify_stage2_qkv_int8(t_tiles: Field, d_tiles: Field, n_tiles: Field,
                            alpha: Vec5, gamma: Vec5) -> Field {
    check_u32(t_tiles - 1); check_u32(d_tiles - 1); check_u32(n_tiles - 1);
    let t = 16 * t_tiles;
    let d8 = 2 * d_tiles;
    let n8 = 2 * n_tiles;
    let w_sz = 16 * d_tiles * 16 * n_tiles;
    let o_sz = t * 16 * n_tiles;
    let r_fwd = build_r_ext5(n8, alpha, vec5_one_ext5(), &YChunk8::Nil);
    let vq = pass_b_int8(0,        d8, n8, r_fwd, &YChunk8::Nil);
    let vk = pass_b_int8(w_sz,     d8, n8, r_fwd, &YChunk8::Nil);
    let vv = pass_b_int8(2 * w_sz, d8, n8, r_fwd, &YChunk8::Nil);
    let g2 = ext5_mul(gamma, gamma);
    let v_comb = combine_qkv_y_ext5(vq, vk, vv, gamma, g2, &YChunk8::Nil);
    pass_qkv_xc_int8(0, 0, o_sz, 2 * o_sz, t, d8, n8, r_fwd, v_comb, gamma, g2);
    1
  }
}
⟧

/-- Full `FreivaldsStage2` `Modules.Program F` (only 510 static LUT rows, ZERO `Blake2bPacked`!). -/
def freivaldsStage2Program : Modules.Program F :=
  (zkmlLutsNat.append freivaldsStage2Decls).toField F

/-- Public entrypoints of `FreivaldsStage2`. -/
def freivaldsStage2Entries : List String := [
  "FreivaldsStage2::verify_stage2_int8",
  "FreivaldsStage2::verify_stage2_fp8",
  "FreivaldsStage2::verify_stage2_qkv_int8"
]

/-! ## Section 6: Analytic Scaling Projection (`n = 16..2048` & GPT-2 `TransformerBlock`) -/

/-- Per-scale comparison record between `DirectMatmulTile16`, `FreivaldsCommitted`, and `FreivaldsStage2`. -/
structure Stage2ScaleProjection where
  n : Nat
  directMacs : Nat
  stage2Elems : Nat
  committedB2bCompressions : Nat
  stage2B2bCompressions : Nat
  directToStage2ElemRatio : Nat
  deriving Repr

/-- Exact workload projection for square `n × n` `INT8` matmul (`n` multiple of 16). -/
def squareStage2Projection (n : Nat) : Stage2ScaleProjection :=
  let directMacs := n * n * n
  let stage2Elems := 3 * n * n
  -- `FreivaldsCommitted` hashes `A` (`n^2` B), `B` (`64 + n^2` B), `C` (`4 n^2` B) at 128 B/compr
  let committedB2b := (n * n) / 128 + (64 + n * n + 127) / 128 + (4 * n * n) / 128
  { n
    directMacs
    stage2Elems
    committedB2bCompressions := committedB2b
    stage2B2bCompressions := 0
    directToStage2ElemRatio := if stage2Elems == 0 then 0 else directMacs / stage2Elems }

/-- GPT-2-small single-layer (`d=768, d_ff=3072, H=12`) online `B2M16` elimination projection. -/
structure Gpt2Stage2Projection where
  seqLen : Nat
  committedB2bCompressions : Nat
  stage2B2bCompressions : Nat
  linearMatmulElems : Nat
  directLinearMacs : Nat
  deriving Repr

def gpt2Stage2Projection (seqLen : Nat) : Gpt2Stage2Projection :=
  let d := 768
  let ff := 3072
  -- Q,K,V (3 * d*d), O (d*d), FFN up/gate/down (2 * d*ff) + activations
  let wBytes := 4 * d * d + 2 * d * ff
  let aBytes := 8 * seqLen * d + 2 * seqLen * ff
  let committedB2b := (wBytes + aBytes + 127) / 128
  let linearElems := seqLen * d * 8 + seqLen * ff * 2 + wBytes
  let directMacs := seqLen * (4 * d * d + 2 * d * ff)
  { seqLen
    committedB2bCompressions := committedB2b
    stage2B2bCompressions := 0
    linearMatmulElems := linearElems
    directLinearMacs := directMacs }

end IxCCAiurZkml.Matmul.FreivaldsStage2
