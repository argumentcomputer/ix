/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.RoundCorrect

/-!
# The grid of a format

The finite values of a format `f`, together with the values it would have
with an unbounded exponent range *above*, form the *grid* of `f`: the
rationals that are an integer multiple of the spacing `2^quantumExp(E)` of
their binade `[2^E, 2^(E+1))` (`OnGrid`).  A rational is representable
exactly when it is on the grid and at most `maxFiniteRat` in magnitude
(`IEEEFloat.Theory.Representable`).

For `x > 0` the *cell* of `x` is the pair of consecutive grid points
`lo x ≤ x < hi x`, where `lo x = t · 2^Q` and `hi x = (t + 1) · 2^Q` with
`Q = quantumExp (log₂ x)` and `t = ⌊x / 2^Q⌋`.  No grid point lies strictly
between them (`Grid.le_lo_or_hi_le`).  `round` chooses between `lo` and `hi`
(`Grid.rmag_eq_lo_or_hi`), which is the basis of all the rounding theory.
-/

namespace IEEEFloat

open RatPow

namespace Format

/-- Exponent of the smallest spacing, the subnormal quantum `2^(emin - (p-1))`. -/
def minQuantumExp (f : Format) : Int := f.emin - f.fracBits

/-- The largest finite magnitude, `(2^p - 1) · 2^(emax - (p - 1))`. -/
def maxFiniteRat (f : Format) : Rat := ((2 ^ f.p - 1 : Nat) : Rat) * 2 ^ f.maxQuantumExp

end Format

/-- `x` is on the grid of `f`: an integer multiple of the spacing
`2^quantumExp (log₂ |x|)` of its binade.  (`0` is on the grid.)  There is no
upper bound on the grid; representable values are the grid points of
magnitude at most `maxFiniteRat`. -/
def OnGrid (f : Format) (x : Rat) : Prop :=
  ∃ k : Int, x = (k : Rat) * 2 ^ f.quantumExp (floorLog2 x.abs)

namespace Grid

/-! ## Powers of two -/

theorem rat_lt_or_le (a b : Rat) : a < b ∨ b ≤ a := by
  rcases Rat.le_total (a := b) (b := a) with h | h
  · exact Or.inr h
  · by_cases h' : a = b
    · subst h'; exact Or.inr h
    · left; grind

theorem mul_pow_lt_iff {x y : Rat} (Q : Int) : x * 2 ^ Q < y * 2 ^ Q ↔ x < y :=
  Rat.mul_lt_mul_right (two_zpow_pos Q)

theorem mul_pow_le_iff {x y : Rat} (Q : Int) : x * 2 ^ Q ≤ y * 2 ^ Q ↔ x ≤ y := by
  constructor
  · intro h; exact Rat.le_of_mul_le_mul_right h (two_zpow_pos Q)
  · intro h; exact Rat.mul_le_mul_of_nonneg_right h (RatPow.two_zpow_nonneg Q)

theorem mul_pow_inj {x y : Rat} (Q : Int) : x * 2 ^ Q = y * 2 ^ Q ↔ x = y := by
  constructor
  · intro h
    have h1 := (mul_pow_le_iff (x := x) (y := y) Q).mp (by rw [h]; exact Rat.le_refl)
    have h2 := (mul_pow_le_iff (x := y) (y := x) Q).mp (by rw [h]; exact Rat.le_refl)
    exact Rat.le_antisymm h1 h2
  · intro h; rw [h]

/-- `2^(Q + n) = 2^n · 2^Q` with `2^n` a natural number. -/
theorem pow_add_nat (Q : Int) (n : Nat) : (2 : Rat) ^ (Q + n) = ((2 ^ n : Nat) : Rat) * 2 ^ Q := by
  rw [two_zpow_add, natCast_two_pow]; exact Rat.mul_comm _ _

theorem pow_shift (Q Q' : Int) (h : Q ≤ Q') :
    (2 : Rat) ^ Q' = ((2 ^ (Q' - Q).toNat : Nat) : Rat) * 2 ^ Q := by
  rw [← pow_add_nat, Int.toNat_of_nonneg (by lia)]; congr 1; lia

theorem natMul_lt_pow {m n : Nat} (Q : Int) : (m : Rat) * 2 ^ Q < 2 ^ (Q + n) ↔ m < 2 ^ n := by
  rw [pow_add_nat, mul_pow_lt_iff]; exact Rat.natCast_lt_natCast

theorem natMul_le_pow {m n : Nat} (Q : Int) : (m : Rat) * 2 ^ Q ≤ 2 ^ (Q + n) ↔ m ≤ 2 ^ n := by
  rw [pow_add_nat, mul_pow_le_iff]; exact Rat.natCast_le_natCast

theorem pow_le_natMul {m n : Nat} (Q : Int) : (2 : Rat) ^ (Q + n) ≤ m * 2 ^ Q ↔ 2 ^ n ≤ m := by
  rw [pow_add_nat, mul_pow_le_iff]; exact Rat.natCast_le_natCast

theorem pow_lt_natMul {m n : Nat} (Q : Int) : (2 : Rat) ^ (Q + n) < m * 2 ^ Q ↔ 2 ^ n < m := by
  rw [pow_add_nat, mul_pow_lt_iff]; exact Rat.natCast_lt_natCast

theorem natMul_pow_nonneg (m : Nat) (Q : Int) : (0 : Rat) ≤ (m : Rat) * 2 ^ Q :=
  Rat.mul_nonneg (Rat.natCast_nonneg) (RatPow.two_zpow_nonneg Q)

theorem natMul_pow_pos {m : Nat} (hm : 0 < m) (Q : Int) : (0 : Rat) < (m : Rat) * 2 ^ Q :=
  Rat.mul_pos (by exact_mod_cast hm) (RatPow.two_zpow_pos Q)

/-! ## Binary logarithm -/

theorem floorLog2_le_of_lt_pow {a : Rat} (ha : 0 < a) {E : Int} (h : a < 2 ^ (E + 1)) :
    floorLog2 a ≤ E := by
  have := (floorLog2_spec ha).1
  have : floorLog2 a < E + 1 := RatPow.two_zpow_lt_iff.mp (by grind)
  lia

theorem le_floorLog2_of_pow_le {a : Rat} (ha : 0 < a) {E : Int} (h : 2 ^ E ≤ a) :
    E ≤ floorLog2 a := by
  have := (floorLog2_spec ha).2
  have : E < floorLog2 a + 1 := RatPow.two_zpow_lt_iff.mp (by grind)
  lia

theorem floorLog2_mono {a b : Rat} (ha : 0 < a) (h : a ≤ b) : floorLog2 a ≤ floorLog2 b :=
  le_floorLog2_of_pow_le (by grind) (Rat.le_trans (floorLog2_spec ha).1 h)

theorem floorLog2_pow (E : Int) : floorLog2 (2 ^ E) = E :=
  (floorLog2_eq_iff (RatPow.two_zpow_pos E) E).mpr ⟨Rat.le_refl, RatPow.two_zpow_lt_iff.mpr (by lia)⟩

theorem lt_pow_of_floorLog2_lt {a : Rat} (ha : 0 < a) {E : Int} (h : floorLog2 a < E) : a < 2 ^ E :=
  by
  have := (floorLog2_spec ha).2; have : (2:Rat) ^ (floorLog2 a + 1) ≤ 2 ^ E := RatPow.two_zpow_le_iff.mpr (by lia)
  grind

theorem pow_le_of_le_floorLog2 {a : Rat} (ha : 0 < a) {E : Int} (h : E ≤ floorLog2 a) : 2 ^ E ≤ a :=
  Rat.le_trans (RatPow.two_zpow_le_iff.mpr h) (floorLog2_spec ha).1

/-! ## Format constants -/

variable {f : Format}

theorem fracBits_add_one (hf : f.WF) : (f.fracBits : Int) + 1 = f.p := by
  unfold Format.fracBits; have := hf.2; lia

theorem p_eq (hf : f.WF) : f.p = f.fracBits + 1 := by
  unfold Format.fracBits; have := hf.2; lia

theorem one_le_fracBits (hf : f.WF) : 1 ≤ f.fracBits := by
  unfold Format.fracBits; have := hf.2; lia

theorem two_pow_p (hf : f.WF) : 2 ^ f.p = 2 * 2 ^ f.fracBits := by
  rw [p_eq hf, Nat.pow_succ]; lia

theorem emin_eq : f.emin = 1 - (f.bias : Int) := rfl

theorem bias_eq (hf : f.WF) : 2 * f.bias + 2 = 2 ^ f.e := by
  unfold Format.bias
  have : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := hf.1; lia
  have : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
  lia

theorem maxBExp_eq (hf : f.WF) : f.maxBExp = 2 * f.bias + 1 := by
  have := bias_eq hf; unfold Format.maxBExp; lia

theorem emin_le_emax (hf : f.WF) : f.emin ≤ f.emax := by
  have := bias_eq hf
  have : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (n := 2) (by lia) hf.1; simpa using this
  unfold Format.emin Format.emax; lia

theorem minQuantumExp_le_maxQuantumExp (hf : f.WF) : f.minQuantumExp ≤ f.maxQuantumExp := by
  have := emin_le_emax hf
  unfold Format.minQuantumExp Format.maxQuantumExp; lia

theorem quantumExp_mono {E E' : Int} (h : E ≤ E') : f.quantumExp E ≤ f.quantumExp E' := by
  unfold Format.quantumExp; lia

theorem minQuantumExp_le (E : Int) : f.minQuantumExp ≤ f.quantumExp E := by
  unfold Format.quantumExp Format.minQuantumExp; lia

theorem quantumExp_of_le {E : Int} (h : f.emin ≤ E) : f.quantumExp E = E - f.fracBits := by
  unfold Format.quantumExp; lia

theorem quantumExp_of_lt {E : Int} (h : E < f.emin) : f.quantumExp E = f.minQuantumExp := by
  unfold Format.quantumExp Format.minQuantumExp; lia

theorem maxFiniteRat_pos (hf : f.WF) : 0 < f.maxFiniteRat := by
  unfold Format.maxFiniteRat
  apply natMul_pow_pos
  have : 2 ≤ 2 ^ f.p := by
    have := Nat.pow_le_pow_right (n := 2) (by lia) (show 1 ≤ f.p by have := hf.2; lia)
    simpa using this
  lia

theorem maxFiniteRat_lt (hf : f.WF) : f.maxFiniteRat < 2 ^ (f.emax + 1) := by
  unfold Format.maxFiniteRat
  have e : f.emax + 1 = f.maxQuantumExp + (f.p : Nat) := by
    unfold Format.maxQuantumExp; have := fracBits_add_one hf; lia
  rw [e, natMul_lt_pow]
  have := Nat.two_pow_pos f.p; lia

theorem pow_emax_le_maxFiniteRat (hf : f.WF) : (2 : Rat) ^ f.emax ≤ f.maxFiniteRat := by
  unfold Format.maxFiniteRat
  have e : f.emax = f.maxQuantumExp + (f.fracBits : Nat) := by
    unfold Format.maxQuantumExp; lia
  rw [e, pow_le_natMul, two_pow_p hf]
  have := Nat.two_pow_pos f.fracBits; lia

/-! ## Grid points -/

theorem onGrid_zero : OnGrid f 0 := ⟨0, by simp⟩

theorem onGrid_neg {x : Rat} : OnGrid f (-x) ↔ OnGrid f x := by
  unfold OnGrid
  rw [Rat.abs_neg]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by rw [Rat.intCast_neg]; grind⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by rw [Rat.intCast_neg]; grind⟩

theorem abs_of_pos {x : Rat} (hx : 0 < x) : x.abs = x := Rat.abs_of_nonneg (Rat.le_of_lt hx)

theorem onGrid_natMul_lt (hf : f.WF) {m : Nat} {Q : Int} (hm : m < 2 ^ f.p)
    (hQ : f.minQuantumExp ≤ Q) : OnGrid f ((m : Rat) * 2 ^ Q) := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simpa using (onGrid_zero (f := f))
  have hx := natMul_pow_pos hpos Q
  have hlt : (m : Rat) * 2 ^ Q < 2 ^ (Q + (f.p : Nat)) := (natMul_lt_pow Q).mpr hm
  have hE := floorLog2_le_of_lt_pow hx (E := Q + f.fracBits) (by
    rw [show Q + (f.fracBits : Int) + 1 = Q + (f.p : Nat) by have := fracBits_add_one hf; lia]
    exact hlt)
  unfold OnGrid
  rw [abs_of_pos hx]
  generalize floorLog2 ((m : Rat) * 2 ^ Q) = E at hE
  have hqe : f.quantumExp E ≤ Q := by
    unfold Format.quantumExp; unfold Format.minQuantumExp at hQ; lia
  refine ⟨((m * 2 ^ (Q - f.quantumExp E).toNat : Nat) : Int), ?_⟩
  rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.mul_assoc, ← pow_shift _ _ hqe]

/-- `m · 2^Q` with `m ≤ 2^p` and `Q ≥ minQuantumExp` is on the grid. -/
theorem onGrid_natMul (hf : f.WF) {m : Nat} {Q : Int} (hm : m ≤ 2 ^ f.p)
    (hQ : f.minQuantumExp ≤ Q) : OnGrid f ((m : Rat) * 2 ^ Q) := by
  rcases Nat.lt_or_eq_of_le hm with h | h
  · exact onGrid_natMul_lt hf h hQ
  · subst h
    have e : ((2 ^ f.p : Nat) : Rat) * 2 ^ Q = ((2 ^ f.fracBits : Nat) : Rat) * 2 ^ (Q + 1) := by
      rw [← pow_add_nat, ← pow_add_nat]; congr 1; have := fracBits_add_one hf; lia
    rw [e]
    exact onGrid_natMul_lt hf (Nat.pow_lt_pow_right (by lia) (by rw [p_eq hf]; lia)) (by lia)

/-- The canonical form of a positive grid point: `x = m · 2^quantumExp (log₂ x)` with
`0 < m < 2^p`. -/
theorem OnGrid.canonical (hf : f.WF) {x : Rat} (h : OnGrid f x) (hx : 0 < x) :
    ∃ m : Nat, x = (m : Rat) * 2 ^ f.quantumExp (floorLog2 x) ∧ 0 < m ∧ m < 2 ^ f.p := by
  obtain ⟨k, hk⟩ := h
  rw [abs_of_pos hx] at hk
  generalize hQ : f.quantumExp (floorLog2 x) = Q at hk
  have hk0 : 0 < k := by
    false_or_by_contra
    have : (k : Rat) ≤ 0 := by exact_mod_cast (show k ≤ 0 by lia)
    have := Rat.mul_le_mul_of_nonneg_right this (RatPow.two_zpow_nonneg Q)
    grind
  refine ⟨k.toNat, ?_, by lia, ?_⟩
  · rw [hk, ← Rat.intCast_natCast, Int.toNat_of_nonneg (by lia)]
  · have h2 := (floorLog2_spec hx).2
    have hQE : floorLog2 x + 1 ≤ Q + (f.p : Nat) := by
      rw [← hQ]; unfold Format.quantumExp; have := fracBits_add_one hf; lia
    have h3 : x < 2 ^ (Q + (f.p : Nat)) := by
      have := RatPow.two_zpow_le_iff.mpr hQE; grind
    have e : x = ((k.toNat : Nat) : Rat) * 2 ^ Q := by
      rw [hk, ← Rat.intCast_natCast, Int.toNat_of_nonneg (by lia)]
    rw [e] at h3
    exact (natMul_lt_pow Q).mp h3

/-- A positive rational is on the grid iff it is `m · 2^Q` with `m < 2^p` and
`Q ≥ minQuantumExp`. -/
theorem onGrid_iff_natMul (hf : f.WF) {x : Rat} (hx : 0 < x) :
    OnGrid f x ↔ ∃ m : Nat, ∃ Q : Int, x = (m : Rat) * 2 ^ Q ∧ m < 2 ^ f.p ∧ f.minQuantumExp ≤ Q := by
  constructor
  · intro h
    obtain ⟨m, hm, _, hm2⟩ := OnGrid.canonical hf h hx
    exact ⟨m, _, hm, hm2, minQuantumExp_le _⟩
  · rintro ⟨m, Q, rfl, hm, hQ⟩
    exact onGrid_natMul_lt hf hm hQ

/-- Grid points below `2^(emax+1)` are at most `maxFiniteRat`. -/
theorem le_maxFiniteRat_of_onGrid (hf : f.WF) {x : Rat} (h : OnGrid f x) (hx : 0 < x)
    (hlt : x < 2 ^ (f.emax + 1)) : x ≤ f.maxFiniteRat := by
  obtain ⟨m, hm, _, hm2⟩ := OnGrid.canonical hf h hx
  have hE := floorLog2_le_of_lt_pow hx hlt
  have hQ : f.quantumExp (floorLog2 x) ≤ f.maxQuantumExp := by
    have := emin_le_emax hf
    unfold Format.quantumExp Format.maxQuantumExp; lia
  rw [hm]; unfold Format.maxFiniteRat
  rw [pow_shift _ _ hQ, ← Rat.mul_assoc, mul_pow_le_iff, ← Rat.natCast_mul, Rat.natCast_le_natCast]
  have := Nat.one_le_two_pow (n := (f.maxQuantumExp - f.quantumExp (floorLog2 x)).toNat)
  have : m ≤ 2 ^ f.p - 1 := by lia
  exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by lia))

/-! ## The cell of a positive rational -/

/-- The quantum exponent of `x`'s binade. -/
def cellQ (f : Format) (x : Rat) : Int := f.quantumExp (floorLog2 x)

/-- `⌊x / 2^cellQ⌋`. -/
def cellT (f : Format) (x : Rat) : Nat := (x / 2 ^ cellQ f x).floor.toNat

/-- The grid point at or below `x`. -/
def lo (f : Format) (x : Rat) : Rat := (cellT f x : Rat) * 2 ^ cellQ f x

/-- The grid point above `x`. -/
def hi (f : Format) (x : Rat) : Rat := ((cellT f x + 1 : Nat) : Rat) * 2 ^ cellQ f x

section cell

variable {x : Rat}

theorem div_mul_pow (x : Rat) (Q : Int) : x / 2 ^ Q * 2 ^ Q = x :=
  Rat.div_mul_cancel (two_zpow_ne_zero Q)

theorem cellT_cast (hx : 0 < x) : ((cellT f x : Nat) : Rat) = (x / 2 ^ cellQ f x).floor := by
  unfold cellT
  have : 0 ≤ (x / 2 ^ cellQ f x).floor :=
    Rat.le_floor_iff.mpr (by simpa using div_nonneg' (Rat.le_of_lt hx) (RatPow.two_zpow_pos _))
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg this]

theorem lo_le (hx : 0 < x) : lo f x ≤ x := by
  unfold lo
  rw [cellT_cast hx]
  have := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (x / 2 ^ cellQ f x)) (RatPow.two_zpow_nonneg (cellQ f x))
  rw [div_mul_pow] at this; exact this

theorem lt_hi (hx : 0 < x) : x < hi f x := by
  unfold hi
  rw [Rat.natCast_add, cellT_cast hx]
  have := Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one (x / 2 ^ cellQ f x)) (RatPow.two_zpow_pos (cellQ f x))
  rw [div_mul_pow, Rat.intCast_add] at this; simpa using this

theorem lo_nonneg : 0 ≤ lo f x := natMul_pow_nonneg _ _

theorem hi_pos : 0 < hi f x := natMul_pow_pos (by lia) _

theorem hi_sub_lo : hi f x - lo f x = 2 ^ cellQ f x := by
  unfold hi lo; rw [Rat.natCast_add]; grind

theorem hi_eq : hi f x = lo f x + 2 ^ cellQ f x := by
  have := hi_sub_lo (f := f) (x := x); grind

theorem cellT_lt (hf : f.WF) (hx : 0 < x) : cellT f x < 2 ^ f.p := by
  have h1 := lo_le (f := f) hx
  have h2 := (floorLog2_spec hx).2
  have hQE : floorLog2 x + 1 ≤ cellQ f x + (f.p : Nat) := by
    unfold cellQ Format.quantumExp; have := fracBits_add_one hf; lia
  have h3 := RatPow.two_zpow_le_iff.mpr hQE
  have : lo f x < 2 ^ (cellQ f x + (f.p : Nat)) := by grind
  exact (natMul_lt_pow _).mp this

theorem cellT_ge (hx : 0 < x) (h : f.emin ≤ floorLog2 x) : 2 ^ f.fracBits ≤ cellT f x := by
  have h1 := lt_hi (f := f) hx
  have h2 := (floorLog2_spec hx).1
  have e : floorLog2 x = cellQ f x + (f.fracBits : Nat) := by
    unfold cellQ; rw [quantumExp_of_le h]; lia
  rw [e] at h2
  have : (2 : Rat) ^ (cellQ f x + (f.fracBits : Nat)) < hi f x := by grind
  unfold hi at this
  have := (pow_lt_natMul _).mp this
  lia

theorem cellT_lt_sub (hx : 0 < x) (h : floorLog2 x < f.emin) : cellT f x < 2 ^ f.fracBits := by
  have h1 := lo_le (f := f) hx
  have h2 := lt_pow_of_floorLog2_lt hx h
  have e : f.emin = cellQ f x + (f.fracBits : Nat) := by
    unfold cellQ; rw [quantumExp_of_lt h]; unfold Format.minQuantumExp; lia
  rw [e] at h2
  exact (natMul_lt_pow (cellQ f x)).mp (by unfold lo at h1; grind)

theorem onGrid_lo (hf : f.WF) : OnGrid f (lo f x) := by
  rcases rat_lt_or_le 0 x with hx | hx
  · exact onGrid_natMul hf (Nat.le_of_lt (cellT_lt hf hx)) (minQuantumExp_le _)
  · exact onGrid_natMul hf (by
      have : cellT f x = 0 := by
        unfold cellT
        have : (x / 2 ^ cellQ f x).floor ≤ 0 := by
          rw [show (0 : Int) = (0 : Int) by rfl]
          have : x / 2 ^ cellQ f x ≤ 0 := by
            have := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt (Rat.inv_pos.mpr (RatPow.two_zpow_pos (cellQ f x))))
            simpa [Rat.div_def] using this
          have := Rat.floor_le (x / 2 ^ cellQ f x)
          have : ((x / 2 ^ cellQ f x).floor : Rat) ≤ 0 := by grind
          exact_mod_cast this
        lia
      rw [this]; exact Nat.zero_le _) (minQuantumExp_le _)

theorem onGrid_hi (hf : f.WF) (hx : 0 < x) : OnGrid f (hi f x) :=
  onGrid_natMul hf (cellT_lt hf hx) (minQuantumExp_le _)

/-- **No grid point strictly between `lo x` and `hi x`.** -/
theorem le_lo_or_hi_le (hf : f.WF) (hx : 0 < x) {z : Rat} (hz : OnGrid f z) (hz0 : 0 < z) :
    z ≤ lo f x ∨ hi f x ≤ z := by
  obtain ⟨k, hk, _, hk2⟩ := OnGrid.canonical hf hz hz0
  have hT := cellT_lt hf hx
  rcases Int.lt_trichotomy (f.quantumExp (floorLog2 z)) (cellQ f x) with h | h | h
  · -- coarser cell: `z < 2^log2 x ≤ lo x`
    left
    have h1 : floorLog2 z < floorLog2 x := by
      false_or_by_contra
      have := quantumExp_mono (f := f) (show floorLog2 x ≤ floorLog2 z by lia)
      unfold cellQ at h; lia
    have h2 : f.emin ≤ floorLog2 x := by
      false_or_by_contra
      have := minQuantumExp_le (f := f) (floorLog2 z)
      have := quantumExp_of_lt (f := f) (E := floorLog2 x) (by lia)
      unfold cellQ at h; lia
    have h3 := lt_pow_of_floorLog2_lt hz0 (E := floorLog2 x) h1
    have h4 := cellT_ge (f := f) hx h2
    have e : floorLog2 x = cellQ f x + (f.fracBits : Nat) := by
      unfold cellQ; rw [quantumExp_of_le h2]; lia
    rw [e] at h3
    have := (pow_le_natMul (cellQ f x)).mpr h4
    unfold lo; grind
  · rw [h] at hk
    rcases Nat.lt_or_ge (cellT f x) k with h' | h'
    · right; unfold hi; rw [hk, mul_pow_le_iff, Rat.natCast_le_natCast]; lia
    · left; unfold lo; rw [hk, mul_pow_le_iff, Rat.natCast_le_natCast]; lia
  · right
    have h1 : cellQ f x + (f.p : Nat) ≤ floorLog2 z := by
      unfold cellQ Format.quantumExp at *; have := fracBits_add_one hf; lia
    have h2 := pow_le_of_le_floorLog2 hz0 h1
    have : hi f x ≤ 2 ^ (cellQ f x + (f.p : Nat)) := (natMul_le_pow _).mpr hT
    grind

theorem lo_eq_iff (hf : f.WF) (hx : 0 < x) : lo f x = x ↔ OnGrid f x := by
  constructor
  · intro h; rw [← h]; exact onGrid_lo hf
  · intro h
    rcases le_lo_or_hi_le hf hx h hx with h' | h'
    · exact Rat.le_antisymm (lo_le hx) h'
    · have := lt_hi (f := f) hx; grind

/-- `lo x` is the largest grid point `≤ x`. -/
theorem le_lo (hf : f.WF) (hx : 0 < x) {z : Rat} (hz : OnGrid f z) (h : z ≤ x) : z ≤ lo f x := by
  rcases rat_lt_or_le 0 z with hz0 | hz0
  · rcases le_lo_or_hi_le hf hx hz hz0 with h' | h'
    · exact h'
    · have := lt_hi (f := f) hx; grind
  · have := lo_nonneg (f := f) (x := x); grind

/-- `hi x` is the smallest grid point `> x`. -/
theorem hi_le (hf : f.WF) (hx : 0 < x) {z : Rat} (hz : OnGrid f z) (h : x < z) : hi f x ≤ z := by
  rcases le_lo_or_hi_le hf hx hz (by grind) with h' | h'
  · have := lo_le (f := f) hx; grind
  · exact h'

end cell

/-! ## Rounding a positive magnitude -/

/-- The magnitude `round` produces for `x > 0` before the overflow check: `x / 2^cellQ`
rounded to an integer by `roundToInt`, times `2^cellQ`. -/
def rmag (f : Format) (rm : RoundingMode) (neg : Bool) (x : Rat) : Rat :=
  (roundToInt rm neg (x / 2 ^ cellQ f x) : Rat) * 2 ^ cellQ f x

section rmag

variable {x : Rat}

theorem cellT_def : (x / 2 ^ cellQ f x).floor.toNat = cellT f x := rfl

theorem sub_lo_eq : x - lo f x = (x / 2 ^ cellQ f x - cellT f x) * 2 ^ cellQ f x := by
  have := div_mul_pow x (cellQ f x)
  unfold lo; grind

theorem hi_sub_eq :
    hi f x - x = (1 - (x / 2 ^ cellQ f x - cellT f x)) * 2 ^ cellQ f x := by
  have := div_mul_pow x (cellQ f x)
  unfold hi; rw [Rat.natCast_add]; grind

theorem frac_eq_zero_iff : x / 2 ^ cellQ f x - (cellT f x : Rat) = 0 ↔ lo f x = x := by
  have h := sub_lo_eq (f := f) (x := x)
  constructor
  · intro h0; rw [h0, Rat.zero_mul] at h; grind
  · intro h0
    have : (x / 2 ^ cellQ f x - (cellT f x : Rat)) * 2 ^ cellQ f x = 0 * 2 ^ cellQ f x := by
      rw [← h, Rat.zero_mul]; grind
    exact (mul_pow_inj _).mp this

theorem frac_lt_half_iff :
    x / 2 ^ cellQ f x - (cellT f x : Rat) < 1 / 2 ↔ x - lo f x < hi f x - x := by
  rw [sub_lo_eq, hi_sub_eq, mul_pow_lt_iff]; grind

theorem half_lt_frac_iff :
    1 / 2 < x / 2 ^ cellQ f x - (cellT f x : Rat) ↔ hi f x - x < x - lo f x := by
  rw [sub_lo_eq, hi_sub_eq, mul_pow_lt_iff]; grind

theorem rmag_of_ite {rm : RoundingMode} {neg : Bool} {c : Prop} [Decidable c]
    (h : roundToInt rm neg (x / 2 ^ cellQ f x) = if c then cellT f x else cellT f x + 1) :
    rmag f rm neg x = if c then lo f x else hi f x := by
  unfold rmag; rw [h]; split <;> rfl

theorem rmag_towardZero (neg : Bool) : rmag f .towardZero neg x = lo f x := rfl

theorem rmag_down_false : rmag f .down false x = lo f x := by
  unfold rmag roundToInt; simp; rfl

theorem rmag_up_true : rmag f .up true x = lo f x := by
  unfold rmag roundToInt; simp; rfl

theorem rmag_up_false :
    rmag f .up false x = if lo f x = x then lo f x else hi f x := by
  apply rmag_of_ite
  unfold roundToInt; simp only [cellT_def, Bool.or_false, decide_eq_true_eq, frac_eq_zero_iff]

theorem rmag_down_true :
    rmag f .down true x = if lo f x = x then lo f x else hi f x := by
  apply rmag_of_ite
  unfold roundToInt
  simp only [cellT_def, Bool.not_true, Bool.or_false, decide_eq_true_eq, frac_eq_zero_iff]

theorem rmag_odd (neg : Bool) :
    rmag f .odd neg x = if lo f x = x ∨ cellT f x % 2 = 1 then lo f x else hi f x := by
  apply rmag_of_ite
  unfold roundToInt
  rw [cellT_def]
  simp only [Bool.or_eq_true, decide_eq_true_eq, frac_eq_zero_iff]

theorem rmag_nearestAway (neg : Bool) :
    rmag f .nearestAway neg x = if x - lo f x < hi f x - x then lo f x else hi f x := by
  apply rmag_of_ite
  unfold roundToInt
  simp only [cellT_def, frac_lt_half_iff]

theorem rmag_nearestEven (neg : Bool) :
    rmag f .nearestEven neg x =
      if x - lo f x < hi f x - x then lo f x
      else if hi f x - x < x - lo f x then hi f x
      else if cellT f x % 2 = 0 then lo f x else hi f x := by
  unfold rmag roundToInt
  simp only [cellT_def, frac_lt_half_iff, half_lt_frac_iff]
  split
  · rfl
  · split
    · rfl
    · by_cases hc : cellT f x % 2 = 0 <;> simp only [hc, ↓reduceIte] <;> rfl

theorem roundToInt_cases (rm : RoundingMode) (neg : Bool) (y : Rat) :
    roundToInt rm neg y = y.floor.toNat ∨ roundToInt rm neg y = y.floor.toNat + 1 := by
  unfold roundToInt; cases rm <;> simp only <;> (repeat' split) <;> simp

/-- `round` picks one of the two ends of the cell. -/
theorem rmag_eq_lo_or_hi (rm : RoundingMode) (neg : Bool) :
    rmag f rm neg x = lo f x ∨ rmag f rm neg x = hi f x := by
  unfold rmag
  rcases roundToInt_cases rm neg (x / 2 ^ cellQ f x) with h | h <;> rw [h]
  · left; rfl
  · right; rfl

/-- On the grid, every mode gives `x` itself. -/
theorem rmag_of_onGrid (hf : f.WF) (hx : 0 < x) (h : OnGrid f x) (rm : RoundingMode) (neg : Bool) :
    rmag f rm neg x = x := by
  have hlo := (lo_eq_iff hf hx).mpr h
  have hhi := lt_hi (f := f) hx
  have hd : x - lo f x < hi f x - x := by grind
  cases rm
  · rw [rmag_nearestEven]; simp only [hd, ↓reduceIte]; exact hlo
  · rw [rmag_nearestAway]; simp only [hd, ↓reduceIte]; exact hlo
  · cases neg
    · rw [rmag_up_false]; simp [hlo]
    · rw [rmag_up_true, hlo]
  · cases neg
    · rw [rmag_down_false, hlo]
    · rw [rmag_down_true]; simp [hlo]
  · rw [rmag_towardZero, hlo]
  · rw [rmag_odd]; simp [hlo]

/-- `rmag x = x` iff `x` is on the grid. -/
theorem rmag_eq_self_iff (hf : f.WF) (hx : 0 < x) (rm : RoundingMode) (neg : Bool) :
    rmag f rm neg x = x ↔ OnGrid f x := by
  constructor
  · intro h
    rcases rmag_eq_lo_or_hi (f := f) (x := x) rm neg with h' | h'
    · rw [← lo_eq_iff hf hx]; rw [h'] at h; exact h
    · have := lt_hi (f := f) hx; rw [h'] at h; grind
  · intro h; exact rmag_of_onGrid hf hx h rm neg

theorem rmag_nonneg (rm : RoundingMode) (neg : Bool) : 0 ≤ rmag f rm neg x := natMul_pow_nonneg _ _

theorem onGrid_rmag (hf : f.WF) (hx : 0 < x) (rm : RoundingMode) (neg : Bool) :
    OnGrid f (rmag f rm neg x) := by
  rcases rmag_eq_lo_or_hi (f := f) (x := x) rm neg with h | h <;> rw [h]
  · exact onGrid_lo hf
  · exact onGrid_hi hf hx

end rmag

/-! ## Uniqueness of canonical significands -/

theorem natMul_pow_eq_shift {s m : Nat} {A B : Int} (h : (s : Rat) * 2 ^ A = m * 2 ^ B)
    (hAB : A ≤ B) : s = m * 2 ^ (B - A).toNat := by
  rw [pow_shift A B hAB, ← Rat.mul_assoc, mul_pow_inj, ← Rat.natCast_mul] at h
  exact_mod_cast h

/-- Two canonical representations `s · 2^A = m · 2^B` (significands below `2^p`, exponents at
least `minQuantumExp`, and each either at the minimal exponent or with a normal significand)
coincide. -/
theorem canon_unique (hf : f.WF) {s m : Nat} {A B : Int} (h : (s : Rat) * 2 ^ A = m * 2 ^ B)
    (hs : s < 2 ^ f.p) (hm : m < 2 ^ f.p) (hA : f.minQuantumExp ≤ A) (hB : f.minQuantumExp ≤ B)
    (hA' : A = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ s) (hB' : B = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ m)
    (hm0 : 0 < m) : s = m ∧ A = B := by
  have hp := two_pow_p hf
  rcases Int.lt_trichotomy A B with hlt | heq | hgt
  · have e := natMul_pow_eq_shift h (Int.le_of_lt hlt)
    have h2 : 2 ≤ 2 ^ (B - A).toNat := by
      have := Nat.pow_le_pow_right (n := 2) (by lia) (show 1 ≤ (B - A).toNat by lia)
      simpa using this
    have : 2 ^ f.fracBits ≤ m := by rcases hB' with h' | h' <;> lia
    have : 2 * m ≤ s := by rw [e, Nat.mul_comm 2 m]; exact Nat.mul_le_mul_left m h2
    lia
  · subst heq
    rw [mul_pow_inj] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · have e := natMul_pow_eq_shift h.symm (Int.le_of_lt hgt)
    have h2 : 2 ≤ 2 ^ (A - B).toNat := by
      have := Nat.pow_le_pow_right (n := 2) (by lia) (show 1 ≤ (A - B).toNat by lia)
      simpa using this
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; simp at e; lia
      · exact h0
    have : 2 ^ f.fracBits ≤ s := by rcases hA' with h' | h' <;> lia
    have : 2 * s ≤ m := by rw [e, Nat.mul_comm 2 s]; exact Nat.mul_le_mul_left s h2
    lia

end Grid

end IEEEFloat
