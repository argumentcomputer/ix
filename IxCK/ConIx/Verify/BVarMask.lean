module

public import IxCK.ConIx.Arena
public import IxCK.ConIx.Mask
public import IxCK.ConIx.Verify.EpochTable
public import IxCK.Kernel.Verify.Subst
public import IxCK.Kernel.Verify.InstList

@[expose] public section

/-!
# Soundness of 64-Bit Loose-`BVar` Support Masks (`IxCK.ConIx.Verify.BVarMask`)

Machine-checked soundness proofs for Module 2 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. Exact bitwise characterization of `maskTestBit`, `singleBVarMask32`, `orMask32`,
   `downMask32` (including the sticky bit-63 overflow summary `bvarOverflowBit32`),
   `downMaskN32` (including `n ≥ 64` sticky saturation), `maskIsClosed`, and `maskUsesBVar0`.
2. Equivalence of `exprHasLooseBVar` with `Ix.Kernel.Expr.looseBVarsBounded`, plus
   substitution-skip soundness:
   - `maskIsClosed_instantiate1_eq_self` / `maskIsClosed_instantiateList_eq_self`
   - `maskUsesBVar0_false_instantiate1_irrel` (argument-independent substitution skip
     even under `≥ 64` nested binders!).
3. Structural `BVarMaskInv` preservation across every `Ix.Kernel.Expr` constructor.
4. `ScratchExprExt` monotonicity & `ArenaMaskInv` preservation across every `ConIxArena`
   expression constructor (`mkBVar`, `mkFVar`, `mkSort`, `mkConst0`, `mkConst1`, `mkConst`,
   `mkApp`, `mkLam`, `mkForallE`, `mkLetE`, `mkNatLit`, `mkStrLit`, `mkProj`), with strictly
   standard axioms only (zero `sorry`, zero `bv_decide`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Expr)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Bitwise specification of split 64-bit `(lo, hi)` masks -/

theorem maskTestBit_iff (lo hi : UInt32) (k : Nat) :
    maskTestBit lo hi k = true ↔
      if k < 32 then (lo &&& ((1 : UInt32) <<< UInt32.ofNat k)) ≠ (0 : UInt32)
      else if k < 63 then (hi &&& ((1 : UInt32) <<< UInt32.ofNat (k - 32))) ≠ (0 : UInt32)
      else (hi &&& bvarOverflowBit32) ≠ (0 : UInt32) := by
  unfold maskTestBit
  by_cases h32 : k < 32
  · have hb : Nat.blt k 32 = true := (nat_blt_eq_true _ _).mpr h32
    simp [hb, h32, bne, BEq.beq]
  · have hb : Nat.blt k 32 = false := by
      cases hb0 : Nat.blt k 32 with
      | false => rfl
      | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h32
    by_cases h63 : k < 63
    · have hb2 : Nat.blt k 63 = true := (nat_blt_eq_true _ _).mpr h63
      simp [hb, hb2, h32, h63, bne, BEq.beq]
    · have hb2 : Nat.blt k 63 = false := by
        cases hb0 : Nat.blt k 63 with
        | false => rfl
        | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h63
      simp [hb, hb2, h32, h63, bne, BEq.beq]

theorem bVarMaskInv_iff_testBit (e : Expr .anon) (lo hi : UInt32) :
    BVarMaskInv e lo hi ↔ ∀ k : Nat, exprHasLooseBVar e k = true → maskTestBit lo hi k = true := by
  unfold BVarMaskInv
  constructor <;> intro h k hk
  · exact (maskTestBit_iff lo hi k).mpr (h k hk)
  · exact (maskTestBit_iff lo hi k).mp (h k hk)

private theorem u32_ofNat_toNat (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 :=
  BitVec.toNat_ofNat (w := 32) (x := n)

private theorem u32_shiftLeft_getLsbD (x y : UInt32) {i : Nat} (hi : i < 32) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 32)) := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec, UInt32.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft,
      BitVec.getLsbD, UInt32.toNat_toBitVec]

private theorem isSentinel32_fallback : isSentinel32 fallbackSentinel32 = true := by decide

theorem u32_and_one_shl_ne_zero {w : UInt32} {k : Nat} (hk : k < 32) :
    (w &&& ((1 : UInt32) <<< UInt32.ofNat k)) ≠ (0 : UInt32) ↔ w.toBitVec.getLsbD k = true := by
  have hkMod : (UInt32.ofNat k).toNat % 32 = k := by
    rw [u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]
  constructor
  · intro hne
    cases hgf : w.toBitVec.getLsbD k with
    | true => rfl
    | false =>
      exfalso
      apply hne
      apply UInt32.eq_of_toBitVec_eq
      apply bv_eq_of_getLsbD_eq; intro i hi
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftLeft_getLsbD _ _ hi, hkMod]
      rw [UInt32.toBitVec_zero, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; rw [hgf]; rfl
      · by_cases hlt : i < k
        · rw [decide_eq_false (by omega)]; simp
        · have hpos : i - k ≠ 0 := by omega
          have h1 : (1 : UInt32).toBitVec.getLsbD (i - k) = false := by
            rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
            change Nat.testBit 1 (i - k) = false
            cases hsub : i - k with
            | zero => exact absurd hsub hpos
            | succ m => simp [Nat.testBit_succ]
          rw [h1]; simp
  · intro htrue heq
    have hbit := congrArg (fun x : UInt32 => x.toBitVec.getLsbD k) heq
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftLeft_getLsbD _ _ hk, hkMod,
        htrue, Nat.sub_self, UInt32.toBitVec_zero, BitVec.getLsbD_zero] at hbit
    have h10 : (1 : UInt32).toBitVec.getLsbD 0 = true := by decide
    rw [h10, decide_eq_true (Nat.le_refl k)] at hbit
    exact Bool.noConfusion hbit

theorem bvarOverflowBit32_ne_zero (hi : UInt32) :
    (hi &&& bvarOverflowBit32) ≠ (0 : UInt32) ↔ hi.toBitVec.getLsbD 31 = true := by
  have heq : bvarOverflowBit32 = (1 : UInt32) <<< UInt32.ofNat 31 := by decide
  rw [heq]
  exact u32_and_one_shl_ne_zero (by omega)

theorem maskTestBit_lsb (lo hi : UInt32) (k : Nat) :
    maskTestBit lo hi k = true ↔
      if k < 32 then lo.toBitVec.getLsbD k = true
      else if k < 63 then hi.toBitVec.getLsbD (k - 32) = true
      else hi.toBitVec.getLsbD 31 = true := by
  rw [maskTestBit_iff]
  by_cases h32 : k < 32
  · simp [h32, u32_and_one_shl_ne_zero h32]
  · by_cases h63 : k < 63
    · simp [h32, h63, u32_and_one_shl_ne_zero (k := k - 32) (by omega)]
    · simp [h32, h63, bvarOverflowBit32_ne_zero]

/-! ## Soundness of `singleBVarMask32`, `orMask32`, `downMask32`, `downMaskN32` -/

theorem singleBVarMask32_testBit (idx : Nat) :
    let (lo, hi) := singleBVarMask32 idx
    maskTestBit lo hi idx = true := by
  unfold singleBVarMask32
  by_cases h32 : idx < 32
  · have hb : Nat.blt idx 32 = true := (nat_blt_eq_true _ _).mpr h32
    simp only [hb, ↓reduceIte]
    rw [maskTestBit_lsb]
    simp only [h32, ↓reduceIte]
    rw [u32_shiftLeft_getLsbD _ _ h32]
    have hmod : (UInt32.ofNat idx).toNat % 32 = idx := by
      rw [u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt h32]
    rw [hmod, Nat.sub_self, decide_eq_true (Nat.le_refl _)]
    decide
  · have hb : Nat.blt idx 32 = false := by
      cases hb0 : Nat.blt idx 32 with
      | false => rfl
      | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h32
    by_cases h63 : idx < 63
    · have hb2 : Nat.blt idx 63 = true := (nat_blt_eq_true _ _).mpr h63
      simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte]
      rw [maskTestBit_lsb]
      simp only [h32, h63, ↓reduceIte]
      rw [u32_shiftLeft_getLsbD _ _ (by omega : idx - 32 < 32)]
      have hmod : (UInt32.ofNat (idx - 32)).toNat % 32 = idx - 32 := by
        rw [u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega : idx - 32 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : idx - 32 < 32)]
      rw [hmod, Nat.sub_self, decide_eq_true (Nat.le_refl _)]
      decide
    · have hb2 : Nat.blt idx 63 = false := by
        cases hb0 : Nat.blt idx 63 with
        | false => rfl
        | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h63
      simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte]
      rw [maskTestBit_lsb]
      simp only [h32, h63, ↓reduceIte]
      decide

theorem orMask32_testBit_left {lo1 hi1 lo2 hi2 : UInt32} {k : Nat}
    (h : maskTestBit lo1 hi1 k = true) :
    maskTestBit (lo1 ||| lo2) (hi1 ||| hi2) k = true := by
  rw [maskTestBit_lsb] at h ⊢
  by_cases h32 : k < 32
  · simp [h32] at h ⊢; exact Or.inl h
  · by_cases h63 : k < 63
    · simp [h32, h63] at h ⊢; exact Or.inl h
    · simp [h32, h63] at h ⊢; exact Or.inl h

theorem orMask32_testBit_right {lo1 hi1 lo2 hi2 : UInt32} {k : Nat}
    (h : maskTestBit lo2 hi2 k = true) :
    maskTestBit (lo1 ||| lo2) (hi1 ||| hi2) k = true := by
  rw [maskTestBit_lsb] at h ⊢
  by_cases h32 : k < 32
  · simp [h32] at h ⊢; exact Or.inr h
  · by_cases h63 : k < 63
    · simp [h32, h63] at h ⊢; exact Or.inr h
    · simp [h32, h63] at h ⊢; exact Or.inr h

/-- **Exact sticky-bit-63 soundness of `downMask32`:**
If bit `k + 1` (or sticky bit 63 when `k + 1 ≥ 63`) is set in `(lo, hi)`, then bit `k`
(or sticky bit 63 when `k ≥ 63`) is set in `downMask32 lo hi`! -/
theorem downMask32_testBit (lo hi : UInt32) (k : Nat)
    (h : maskTestBit lo hi (k + 1) = true) :
    maskTestBit (downMask32 lo hi).1 (downMask32 lo hi).2 k = true := by
  rw [maskTestBit_lsb] at h ⊢
  unfold downMask32 bvarOverflowBit32
  dsimp only
  by_cases h31 : k < 31
  · have h32 : k < 32 := by omega
    have h32s : k + 1 < 32 := by omega
    simp only [h32s, ↓reduceIte] at h
    simp only [h32, ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_or, Bool.or_eq_true]
    left
    simpa [Nat.add_comm] using h
  · by_cases hk31 : k = 31
    · subst hk31
      simp only [show ¬ (31 + 1 < 32) by omega, show 31 + 1 < 63 by omega,
        show 31 + 1 - 32 = 0 by omega, ↓reduceIte] at h
      simp only [show 31 < 32 by omega, ↓reduceIte, UInt32.toBitVec_or,
        BitVec.getLsbD_or, Bool.or_eq_true]
      right
      have h1 : (((hi &&& (1 : UInt32)) <<< (31 : UInt32)).toBitVec).getLsbD 31 =
          hi.toBitVec.getLsbD 0 := by
        simp [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_and]
      rw [h1]; exact h
    · have hge32 : ¬ k < 32 := by omega
      have hge32s : ¬ k + 1 < 32 := by omega
      by_cases h62 : k < 62
      · have h63 : k < 63 := by omega
        have h63s : k + 1 < 63 := by omega
        simp only [hge32s, h63s, ↓reduceIte] at h
        simp only [hge32, h63, ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
          BitVec.getLsbD_or, Bool.or_eq_true]
        left
        have hsub : k + 1 - 32 = 1 + (k - 32) := by omega
        rw [hsub] at h
        simpa [Nat.add_comm] using h
      · by_cases hk62 : k = 62
        · subst hk62
          simp only [show ¬ (62 + 1 < 32) by omega, show ¬ (62 + 1 < 63) by omega, ↓reduceIte] at h
          simp only [show ¬ (62 < 32) by omega, show 62 < 63 by omega,
            show 62 - 32 = 30 by omega, ↓reduceIte, UInt32.toBitVec_or,
            UInt32.toBitVec_shiftRight, BitVec.getLsbD_or, Bool.or_eq_true]
          left
          simpa using h
        · have hge63 : ¬ k < 63 := by omega
          have hge63s : ¬ k + 1 < 63 := by omega
          simp only [hge32s, hge63s, ↓reduceIte] at h
          simp only [hge32, hge63, ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_and,
            BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.or_eq_true]
          right
          have hbit : (0x80000000 : UInt32).toBitVec.getLsbD 31 = true := by decide
          rw [h, hbit]; rfl

theorem downMaskN32Loop_testBit : ∀ (n : Nat) (lo hi : UInt32) (k : Nat),
    maskTestBit lo hi (k + n) = true →
    maskTestBit (downMaskN32Loop n lo hi).1 (downMaskN32Loop n lo hi).2 k = true
  | 0, lo, hi, k, h => by simpa [downMaskN32Loop] using h
  | n + 1, lo, hi, k, h => by
    simp only [downMaskN32Loop]
    have h1 : maskTestBit (downMask32 lo hi).1 (downMask32 lo hi).2 (k + n) = true :=
      downMask32_testBit lo hi (k + n) (by simpa [Nat.add_assoc] using h)
    exact downMaskN32Loop_testBit n (downMask32 lo hi).1 (downMask32 lo hi).2 k h1

/-- **Full soundness of `downMaskN32` across arbitrary `n` binders (including `n ≥ 64`):**
If `maskTestBit lo hi (k + n) = true`, then `maskTestBit (downMaskN32 n lo hi) k = true`. -/
theorem downMaskN32_testBit (n : Nat) (lo hi : UInt32) (k : Nat)
    (h : maskTestBit lo hi (k + n) = true) :
    maskTestBit (downMaskN32 n lo hi).1 (downMaskN32 n lo hi).2 k = true := by
  unfold downMaskN32
  by_cases hn0 : n = 0
  · subst hn0; simpa using h
  · have hb0 : Nat.beq n 0 = false := by
      cases hb : Nat.beq n 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hn0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases h64 : 64 ≤ n
    · have hb64 : Nat.ble 64 n = true := (nat_ble_eq_true _ _).mpr h64
      simp only [hb64, ↓reduceIte]
      have hov : (hi &&& bvarOverflowBit32) ≠ (0 : UInt32) := by
        rw [maskTestBit_iff] at h
        have hge32 : ¬ k + n < 32 := by omega
        have hge63 : ¬ k + n < 63 := by omega
        simpa [hge32, hge63] using h
      have hne : ((hi &&& bvarOverflowBit32) != (0 : UInt32)) = true := by
        simp [bne, BEq.beq, hov]
      simp only [hne, ↓reduceIte]
      rw [maskTestBit_lsb]
      by_cases h32 : k < 32
      · simp only [h32, ↓reduceIte]
        have hmax : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 := by decide
        rw [hmax, BitVec.getLsbD_allOnes]; exact decide_eq_true h32
      · by_cases h63 : k < 63
        · simp only [h32, h63, ↓reduceIte]
          have hmax : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 := by decide
          rw [hmax, BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
        · simp only [h32, h63, ↓reduceIte]; decide
    · have hb64 : Nat.ble 64 n = false := by
        cases hb : Nat.ble 64 n with
        | false => rfl
        | true => exact absurd ((nat_ble_eq_true _ _).mp hb) h64
      simp only [hb64, Bool.false_eq_true, ↓reduceIte]
      exact downMaskN32Loop_testBit n lo hi k h

/-! ## `exprHasLooseBVar` ↔ `Ix.Kernel.Expr.looseBVarsBounded` & Substitution-Skip Soundness -/

theorem looseBVarsBounded_iff_exprHasLooseBVar {md : Ix.Kernel.Mode} :
    ∀ (e : Expr md) (d : Nat),
      e.looseBVarsBounded d = true ↔ ∀ k : Nat, d ≤ k → exprHasLooseBVar e k = false := by
  intro e
  induction e with
  | bvar i =>
    intro d
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq, exprHasLooseBVar]
    constructor
    · intro hlt k hk
      cases hb : Nat.beq i k with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true hb; omega
    · intro h
      by_cases hlt : i < d
      · exact hlt
      · have hf := h i (by omega)
        simp at hf
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d; simp [Expr.looseBVarsBounded, exprHasLooseBVar]
  | app f a ihf iha =>
    intro d
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, exprHasLooseBVar, Bool.or_eq_false_iff,
      ihf d, iha d]
    exact ⟨fun ⟨h1, h2⟩ k hk => ⟨h1 k hk, h2 k hk⟩,
           fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩⟩
  | lam ty body _ iht ihb =>
    intro d
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, exprHasLooseBVar, Bool.or_eq_false_iff,
      iht d, ihb (d + 1)]
    exact ⟨fun ⟨h1, h2⟩ k hk => ⟨h1 k hk, h2 (k + 1) (by omega)⟩,
           fun h => ⟨fun k hk => (h k hk).1, fun k hk => by
             obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
             exact (h m (by omega)).2⟩⟩
  | forallE ty body _ iht ihb =>
    intro d
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, exprHasLooseBVar, Bool.or_eq_false_iff,
      iht d, ihb (d + 1)]
    exact ⟨fun ⟨h1, h2⟩ k hk => ⟨h1 k hk, h2 (k + 1) (by omega)⟩,
           fun h => ⟨fun k hk => (h k hk).1, fun k hk => by
             obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
             exact (h m (by omega)).2⟩⟩
  | letE ty val body _ iht ihv ihb =>
    intro d
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, exprHasLooseBVar, Bool.or_eq_false_iff,
      iht d, ihv d, ihb (d + 1)]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ k hk => ⟨⟨h1 k hk, h2 k hk⟩, h3 (k + 1) (by omega)⟩,
           fun h => ⟨⟨fun k hk => (h k hk).1.1, fun k hk => (h k hk).1.2⟩, fun k hk => by
             obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
             exact (h m (by omega)).2⟩⟩
  | proj _ _ e ih =>
    intro d
    simp only [Expr.looseBVarsBounded, exprHasLooseBVar, ih d]

/-- **`maskIsClosed` soundness:** `(lo ||| hi) == 0` implies `e.looseBVarsBounded 0 = true`. -/
theorem maskIsClosed_looseBVarsBounded {e : Expr .anon} {lo hi : UInt32}
    (hinv : BVarMaskInv e lo hi) (hcl : maskIsClosed lo hi = true) :
    e.looseBVarsBounded 0 = true := by
  have hzero : lo = (0 : UInt32) ∧ hi = (0 : UInt32) := by
    unfold maskIsClosed at hcl
    have hor : lo ||| hi = (0 : UInt32) := (beqU32_eq_true _ _).mp hcl
    constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply bv_eq_of_getLsbD_eq <;> intro i hi32
    · have h := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hor
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_zero,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h ⊢
      exact h.1
    · have h := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hor
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_zero,
        BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h ⊢
      exact h.2
  obtain ⟨rfl, rfl⟩ := hzero
  rw [looseBVarsBounded_iff_exprHasLooseBVar]
  intro k _
  cases hk : exprHasLooseBVar e k with
  | false => rfl
  | true =>
    have hbit := hinv k hk
    by_cases h32 : k < 32
    · simp [h32] at hbit
    · by_cases h63 : k < 63
      · simp [h32, h63] at hbit
      · simp [h32, h63] at hbit

/-- **`maskIsClosed` single-substitution skip soundness:** `e.instantiate1 v k = e`. -/
theorem maskIsClosed_instantiate1_eq_self {e : Expr .anon} {lo hi : UInt32}
    (hinv : BVarMaskInv e lo hi) (hcl : maskIsClosed lo hi = true)
    (v : Expr .anon) (k : Nat) :
    e.instantiate1 v k = e :=
  Expr.instantiate1_eq_self (Expr.looseBVarsBounded_mono (Nat.zero_le k)
    (maskIsClosed_looseBVarsBounded hinv hcl))

/-- **`maskIsClosed` bulk-substitution skip soundness:** `e.instantiateList vs k = e`. -/
theorem maskIsClosed_instantiateList_eq_self {e : Expr .anon} {lo hi : UInt32}
    (hinv : BVarMaskInv e lo hi) (hcl : maskIsClosed lo hi = true)
    (vs : List (Expr .anon)) (k : Nat) :
    e.instantiateList vs k = e :=
  Expr.instantiateList_eq_self (Expr.looseBVarsBounded_mono (Nat.zero_le k)
    (maskIsClosed_looseBVarsBounded hinv hcl))

/-- **`!maskUsesBVar0` soundness:** `(lo &&& 1) == 0` unconditionally guarantees
`exprHasLooseBVar e 0 = false` (even for `bvar ≥ 63` nested under `≥ 64` binders,
because `downMask32` propagates sticky bit 63 downward!). -/
theorem maskUsesBVar0_false_not_hasLooseBVar0 {e : Expr .anon} {lo hi : UInt32}
    (hinv : BVarMaskInv e lo hi) (hno0 : maskUsesBVar0 lo = false) :
    exprHasLooseBVar e 0 = false := by
  cases h0 : exprHasLooseBVar e 0 with
  | false => rfl
  | true =>
    have hbit := hinv 0 h0
    simp only [show 0 < 32 by omega, ↓reduceIte] at hbit
    have hsh : ((1 : UInt32) <<< UInt32.ofNat 0) = (1 : UInt32) := by decide
    rw [hsh] at hbit
    unfold maskUsesBVar0 at hno0
    simp [bne, BEq.beq, hbit] at hno0

theorem instantiate1_irrel_of_not_hasLooseBVar {md : Ix.Kernel.Mode} :
    ∀ (e v₁ v₂ : Expr md) (k : Nat),
      exprHasLooseBVar e k = false → e.instantiate1 v₁ k = e.instantiate1 v₂ k := by
  intro e
  induction e with
  | bvar i =>
    intro v₁ v₂ k hno
    simp only [exprHasLooseBVar] at hno
    have hne : i ≠ k := fun heq => by subst heq; simp at hno
    simp [Expr.instantiate1, hne]
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
  | app f a ihf iha =>
    intro v₁ v₂ k hno
    simp only [exprHasLooseBVar, Bool.or_eq_false_iff] at hno
    simp [Expr.instantiate1, ihf v₁ v₂ k hno.1, iha v₁ v₂ k hno.2]
  | lam ty body _ iht ihb =>
    intro v₁ v₂ k hno
    simp only [exprHasLooseBVar, Bool.or_eq_false_iff] at hno
    simp [Expr.instantiate1, iht v₁ v₂ k hno.1, ihb v₁ v₂ (k + 1) hno.2]
  | forallE ty body _ iht ihb =>
    intro v₁ v₂ k hno
    simp only [exprHasLooseBVar, Bool.or_eq_false_iff] at hno
    simp [Expr.instantiate1, iht v₁ v₂ k hno.1, ihb v₁ v₂ (k + 1) hno.2]
  | letE ty val body _ iht ihv ihb =>
    intro v₁ v₂ k hno
    simp only [exprHasLooseBVar, Bool.or_eq_false_iff] at hno
    simp [Expr.instantiate1, iht v₁ v₂ k hno.1.1, ihv v₁ v₂ k hno.1.2, ihb v₁ v₂ (k + 1) hno.2]
  | proj _ _ e ih =>
    intro v₁ v₂ k hno
    simp only [exprHasLooseBVar] at hno
    simp [Expr.instantiate1, ih v₁ v₂ k hno]

/-- **`!maskUsesBVar0` substitution-skip soundness:** when `maskUsesBVar0 lo = false`,
`e.instantiate1 v 0` does not depend on `v` at all. -/
theorem maskUsesBVar0_false_instantiate1_irrel {e : Expr .anon} {lo hi : UInt32}
    (hinv : BVarMaskInv e lo hi) (hno0 : maskUsesBVar0 lo = false)
    (v₁ v₂ : Expr .anon) :
    e.instantiate1 v₁ 0 = e.instantiate1 v₂ 0 :=
  instantiate1_irrel_of_not_hasLooseBVar e v₁ v₂ 0
    (maskUsesBVar0_false_not_hasLooseBVar0 hinv hno0)

/-! ## Structural `BVarMaskInv` preservation per `Expr` constructor -/

theorem bVarMaskInv_bvar (idx : Nat) :
    BVarMaskInv (.bvar idx) (singleBVarMask32 idx).1 (singleBVarMask32 idx).2 := by
  rw [bVarMaskInv_iff_testBit]
  intro k hk
  simp only [exprHasLooseBVar] at hk
  have heq : idx = k := Nat.eq_of_beq_eq_true hk
  subst heq
  exact singleBVarMask32_testBit idx

theorem bVarMaskInv_closed_leaf (e : Expr .anon)
    (h : ∀ k, exprHasLooseBVar e k = false) (lo hi : UInt32) :
    BVarMaskInv e lo hi := by
  intro k hk; rw [h k] at hk; exact nomatch hk

theorem bVarMaskInv_fvar (idx : Nat) (ty : Expr .anon) :
    BVarMaskInv (.fvar idx ty) (0 : UInt32) (0 : UInt32) :=
  bVarMaskInv_closed_leaf _ (fun _ => rfl) _ _

theorem bVarMaskInv_sort (u : Ix.Kernel.Level) :
    BVarMaskInv (.sort u) (0 : UInt32) (0 : UInt32) :=
  bVarMaskInv_closed_leaf _ (fun _ => rfl) _ _

theorem bVarMaskInv_const (n : Ix.Kernel.Key .anon) (us : List Ix.Kernel.Level) :
    BVarMaskInv (.const n us) (0 : UInt32) (0 : UInt32) :=
  bVarMaskInv_closed_leaf _ (fun _ => rfl) _ _

theorem bVarMaskInv_lit (l : Ix.Kernel.Literal) :
    BVarMaskInv (.lit l) (0 : UInt32) (0 : UInt32) :=
  bVarMaskInv_closed_leaf _ (fun _ => rfl) _ _

theorem bVarMaskInv_app {f a : Expr .anon} {lo1 hi1 lo2 hi2 : UInt32}
    (hf : BVarMaskInv f lo1 hi1) (ha : BVarMaskInv a lo2 hi2) :
    BVarMaskInv (.app f a) (lo1 ||| lo2) (hi1 ||| hi2) := by
  rw [bVarMaskInv_iff_testBit] at hf ha ⊢
  intro k hk
  simp only [exprHasLooseBVar, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact orMask32_testBit_left (hf k hk)
  · exact orMask32_testBit_right (ha k hk)

theorem bVarMaskInv_lam {ty body : Expr .anon} {mb : Ix.Kernel.BinderMeta}
    {dLo dHi bLo bHi : UInt32}
    (hd : BVarMaskInv ty dLo dHi) (hb : BVarMaskInv body bLo bHi) :
    let (sLo, sHi) := shiftBinderMask32 bLo bHi
    BVarMaskInv (.lam ty body mb) (dLo ||| sLo) (dHi ||| sHi) := by
  dsimp only
  rw [← downMask32_eq_shiftBinderMask32]
  rw [bVarMaskInv_iff_testBit] at hd hb ⊢
  intro k hk
  simp only [exprHasLooseBVar, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact orMask32_testBit_left (hd k hk)
  · exact orMask32_testBit_right (downMask32_testBit bLo bHi k (hb (k + 1) hk))

theorem bVarMaskInv_forallE {ty body : Expr .anon} {mb : Ix.Kernel.BinderMeta}
    {dLo dHi bLo bHi : UInt32}
    (hd : BVarMaskInv ty dLo dHi) (hb : BVarMaskInv body bLo bHi) :
    let (sLo, sHi) := shiftBinderMask32 bLo bHi
    BVarMaskInv (.forallE ty body mb) (dLo ||| sLo) (dHi ||| sHi) := by
  dsimp only
  rw [← downMask32_eq_shiftBinderMask32]
  rw [bVarMaskInv_iff_testBit] at hd hb ⊢
  intro k hk
  simp only [exprHasLooseBVar, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact orMask32_testBit_left (hd k hk)
  · exact orMask32_testBit_right (downMask32_testBit bLo bHi k (hb (k + 1) hk))

theorem bVarMaskInv_letE {ty val body : Expr .anon} {lm : Ix.Kernel.LetMeta}
    {tLo tHi vLo vHi bLo bHi : UInt32}
    (ht : BVarMaskInv ty tLo tHi) (hv : BVarMaskInv val vLo vHi)
    (hb : BVarMaskInv body bLo bHi) :
    let (sLo, sHi) := shiftBinderMask32 bLo bHi
    BVarMaskInv (.letE ty val body lm) (tLo ||| vLo ||| sLo) (tHi ||| vHi ||| sHi) := by
  dsimp only
  rw [← downMask32_eq_shiftBinderMask32]
  rw [bVarMaskInv_iff_testBit] at ht hv hb ⊢
  intro k hk
  simp only [exprHasLooseBVar, Bool.or_eq_true] at hk
  rcases hk with (hk | hk) | hk
  · exact orMask32_testBit_left (orMask32_testBit_left (ht k hk))
  · exact orMask32_testBit_left (orMask32_testBit_right (hv k hk))
  · exact orMask32_testBit_right (downMask32_testBit bLo bHi k (hb (k + 1) hk))

theorem bVarMaskInv_proj {sn : Ix.Kernel.Key .anon} {idx : Nat} {sub : Expr .anon}
    {lo hi : UInt32} (hs : BVarMaskInv sub lo hi) :
    BVarMaskInv (.proj sn idx sub) lo hi := by
  intro k hk
  exact hs k hk

/-! ## `ConIxArena` Valid Handles, Monotonicity & Constructor `BVarMaskInv` Preservation -/

/-- A live handle in `ConIxArena` `a` (either a `PhaseA` node `< env.exprs.totalSize`, or a
`PhaseB` scratch node `< scratchExprs.exprCount`). -/
def LiveExprHandle (a : ConIxArena) (e : ExprId) : Prop :=
  if isScratchHandle e then
    scratchIndex e < a.scratchExprs.exprCount.toNat
  else
    e.toNat < a.env.exprs.totalSize.toNat

/-- Helper: bit 29 of `mkScratchHandle idx` is `1`. -/
theorem isScratchHandle_mkScratchHandle (idx : Nat) :
    isScratchHandle (mkScratchHandle idx) = true := by
  unfold isScratchHandle mkScratchHandle scratchFlag32 scratchIdxMask32
  have hne : (((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))) &&&
      (0x20000000 : UInt32)) ≠ (0 : UInt32) := by
    intro hz
    have hbit := congrArg (fun x : UInt32 => x.toBitVec.getLsbD 29) hz
    simp [UInt32.toBitVec_and, UInt32.toBitVec_or] at hbit
  simp [bne, BEq.beq, hne]

/-- Helper: `scratchIndex (mkScratchHandle idx) = idx` for `idx < 2^29`. -/
theorem scratchIndex_mkScratchHandle {idx : Nat} (h : idx < 2 ^ 29) :
    scratchIndex (mkScratchHandle idx) = idx := by
  unfold scratchIndex mkScratchHandle scratchFlag32 scratchIdxMask32
  have hlt32 : idx < 2 ^ 32 := by omega
  have hbv : (((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))) &&&
      (0x1FFFFFFF : UInt32)) = UInt32.ofNat idx := by
    apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h29 : i < 29
    · have hm : (0x1FFFFFFF : UInt32).toBitVec.getLsbD i = true := by
        have hv : (0x1FFFFFFF : UInt32).toNat = 2 ^ 29 - 1 := by decide
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true h29
      have hf : (0x20000000 : UInt32).toBitVec.getLsbD i = false := by
        have hv : (0x20000000 : UInt32).toNat = 2 ^ 29 := by decide
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      rw [hm, hf]; simp
    · have hm : (0x1FFFFFFF : UInt32).toBitVec.getLsbD i = false := by
        have hv : (0x1FFFFFFF : UInt32).toNat = 2 ^ 29 - 1 := by decide
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false h29
      have hx : (UInt32.ofNat idx).toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec, u32_ofNat_toNat, Nat.mod_eq_of_lt hlt32]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hm, hx]; simp
  rw [hbv, u32_ofNat_toNat, Nat.mod_eq_of_lt hlt32]

theorem isScratchHandle_false_of_lt_maxPhaseA {e : UInt32} (h : e.toNat < maxPhaseAHandles) :
    isScratchHandle e = false := by
  unfold isScratchHandle scratchFlag32
  have hz : (e &&& (0x20000000 : UInt32)) = (0 : UInt32) := by
    apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_zero, BitVec.getLsbD_zero]
    by_cases h29 : i = 29
    · subst h29
      have he : e.toBitVec.getLsbD 29 = false := by
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
        exact Nat.testBit_lt_two_pow h
      rw [he]; rfl
    · have hf : (0x20000000 : UInt32).toBitVec.getLsbD i = false := by
        have hv : (0x20000000 : UInt32).toNat = 2 ^ 29 := by decide
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow]
        exact decide_eq_false (Ne.symm h29)
      rw [hf]; exact Bool.and_false _
  rw [hz]; decide

/-- Pure `infoTag` readout of `packInfo` for any valid `etag < 16`. -/
theorem infoTag_packInfo (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (ht : etag.toNat < 16) :
    infoTag (packInfo etag hf hl hlp hp pw bvb) = etag := by
  unfold infoTag packInfo infoFlagHasFVar infoFlagHasLP infoFlagHasLetProj infoFlagIsProofFast
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h4 : i < 4
  · have hm : (0x0F : UInt32).toBitVec.getLsbD i = true := by
      have hv : (0x0F : UInt32).toNat = 2 ^ 4 - 1 := by decide
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h4
    have hlo : ∀ (c : UInt32), (c.toNat = 0 ∨ c.toNat = 16 ∨ c.toNat = 32 ∨ c.toNat = 64 ∨ c.toNat = 128) →
        c.toBitVec.getLsbD i = false := by
      intro c hc
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
      rcases hc with h | h | h | h | h <;> rw [h]
      · simp
      · change Nat.testBit (2 ^ 4) i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      · change Nat.testBit (2 ^ 5) i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      · change Nat.testBit (2 ^ 6) i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      · change Nat.testBit (2 ^ 7) i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    have hsh8 : ((pw &&& (0xFF : UInt32)) <<< (8 : UInt32)).toBitVec.getLsbD i = false := by
      rw [u32_shiftLeft_getLsbD _ _ hi]
      have h8m : (8 : UInt32).toNat % 32 = 8 := by decide
      rw [h8m, decide_eq_false (by omega)]; rfl
    have hsh16 : ((bvb &&& (0xFFFF : UInt32)) <<< (16 : UInt32)).toBitVec.getLsbD i = false := by
      rw [u32_shiftLeft_getLsbD _ _ hi]
      have h16m : (16 : UInt32).toNat % 32 = 16 := by decide
      rw [h16m, decide_eq_false (by omega)]; rfl
    have hb1 : (if hf = true then (0x00000010 : UInt32) else 0).toBitVec.getLsbD i = false := by
      cases hf <;> exact hlo _ (by simp)
    have hb2 : (if hl = true then (0x00000020 : UInt32) else 0).toBitVec.getLsbD i = false := by
      cases hl <;> exact hlo _ (by simp)
    have hb3 : (if hlp = true then (0x00000040 : UInt32) else 0).toBitVec.getLsbD i = false := by
      cases hlp <;> exact hlo _ (by simp)
    have hb4 : (if hp = true then (0x00000080 : UInt32) else 0).toBitVec.getLsbD i = false := by
      cases hp <;> exact hlo _ (by simp)
    rw [hm, hb1, hb2, hb3, hb4, hsh8, hsh16]; simp
  · have hm : (0x0F : UInt32).toBitVec.getLsbD i = false := by
      have hv : (0x0F : UInt32).toNat = 2 ^ 4 - 1 := by decide
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false h4
    have he : etag.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show etag.toNat < 2 ^ 4 by omega)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hm, he]; exact Bool.and_false _

/-- Structural well-formedness of the per-pass DAG memoization table inside `ScratchExprSoA`. -/
def SubstMemoSoAOk (s : ScratchExprSoA) : Prop :=
  s.substMemo.WellFormed ∧ s.substMemo.StampsBounded s.substEpoch ∧ s.substEpoch ≠ (0 : UInt32)

/-- Monotonicity relation for `ScratchExprSoA`: all existing slots `< exprCount` are preserved. -/
structure ScratchExprExt (s s' : ScratchExprSoA) : Prop where
  exprCap_eq     : s'.exprCap = s.exprCap
  exprCount_le   : s.exprCount.toNat ≤ s'.exprCount.toNat
  extraCount_le  : s.extraCount.toNat ≤ s'.extraCount.toNat
  lvlSlice_le    : s.lvlSliceCount.toNat ≤ s'.lvlSliceCount.toNat
  natCount_le    : s.natCount.toNat ≤ s'.natCount.toNat
  strOff_le      : s.strOffCount.toNat ≤ s'.strOffCount.toNat
  strByte_le     : s.strByteCount.toNat ≤ s'.strByteCount.toNat
  info_agree     : ∀ i < s.exprCount.toNat, s'.infoAt i = s.infoAt i
  arg0_agree     : ∀ i < s.exprCount.toNat, s'.arg0At i = s.arg0At i
  arg1_agree     : ∀ i < s.exprCount.toNat, s'.arg1At i = s.arg1At i
  maskLo_agree   : ∀ i < s.exprCount.toNat, s'.maskLoAt i = s.maskLoAt i
  maskHi_agree   : ∀ i < s.exprCount.toNat, s'.maskHiAt i = s.maskHiAt i
  extra0_agree   : ∀ i < s.extraCount.toNat, s'.extra0.getD i 0 = s.extra0.getD i 0
  extra1_agree   : ∀ i < s.extraCount.toNat, s'.extra1.getD i 0 = s.extra1.getD i 0
  lvl_agree      : ∀ i < s.lvlSliceCount.toNat, s'.lvlSlices.getD i 0 = s.lvlSlices.getD i 0
  nat_agree      : ∀ i < s.natCount.toNat, s'.natPool.getD i 0 = s.natPool.getD i 0
  strOff_agree   : ∀ i < s.strOffCount.toNat, s'.strOff.getD i 0 = s.strOff.getD i 0
  strByte_agree  : ∀ i < s.strByteCount.toNat, s'.strBytes.getD i 0 = s.strBytes.getD i 0
  substMemo_pres : SubstMemoSoAOk s → SubstMemoSoAOk s'

theorem ScratchExprExt.refl (s : ScratchExprSoA) : ScratchExprExt s s :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩

theorem ScratchExprExt.trans {s₁ s₂ s₃ : ScratchExprSoA}
    (h12 : ScratchExprExt s₁ s₂) (h23 : ScratchExprExt s₂ s₃) : ScratchExprExt s₁ s₃ :=
  ⟨h23.exprCap_eq.trans h12.exprCap_eq,
   Nat.le_trans h12.exprCount_le h23.exprCount_le,
   Nat.le_trans h12.extraCount_le h23.extraCount_le,
   Nat.le_trans h12.lvlSlice_le h23.lvlSlice_le,
   Nat.le_trans h12.natCount_le h23.natCount_le,
   Nat.le_trans h12.strOff_le h23.strOff_le,
   Nat.le_trans h12.strByte_le h23.strByte_le,
   fun i hi => (h23.info_agree i (Nat.lt_of_lt_of_le hi h12.exprCount_le)).trans (h12.info_agree i hi),
   fun i hi => (h23.arg0_agree i (Nat.lt_of_lt_of_le hi h12.exprCount_le)).trans (h12.arg0_agree i hi),
   fun i hi => (h23.arg1_agree i (Nat.lt_of_lt_of_le hi h12.exprCount_le)).trans (h12.arg1_agree i hi),
   fun i hi => (h23.maskLo_agree i (Nat.lt_of_lt_of_le hi h12.exprCount_le)).trans (h12.maskLo_agree i hi),
   fun i hi => (h23.maskHi_agree i (Nat.lt_of_lt_of_le hi h12.exprCount_le)).trans (h12.maskHi_agree i hi),
   fun i hi => (h23.extra0_agree i (Nat.lt_of_lt_of_le hi h12.extraCount_le)).trans (h12.extra0_agree i hi),
   fun i hi => (h23.extra1_agree i (Nat.lt_of_lt_of_le hi h12.extraCount_le)).trans (h12.extra1_agree i hi),
   fun i hi => (h23.lvl_agree i (Nat.lt_of_lt_of_le hi h12.lvlSlice_le)).trans (h12.lvl_agree i hi),
   fun i hi => (h23.nat_agree i (Nat.lt_of_lt_of_le hi h12.natCount_le)).trans (h12.nat_agree i hi),
   fun i hi => (h23.strOff_agree i (Nat.lt_of_lt_of_le hi h12.strOff_le)).trans (h12.strOff_agree i hi),
   fun i hi => (h23.strByte_agree i (Nat.lt_of_lt_of_le hi h12.strByte_le)).trans (h12.strByte_agree i hi),
   fun h => h23.substMemo_pres (h12.substMemo_pres h)⟩

/-- Structural column-size invariant of `ScratchExprSoA` (maintained by all allocators). -/
def ScratchExprSizesOk (s : ScratchExprSoA) : Prop :=
  s.exprCap.toNat < 2 ^ 29 ∧
  s.exprCount.toNat ≤ s.exprCap.toNat ∧
  s.info.size = s.exprCap.toNat ∧
  s.arg0.size = s.exprCap.toNat ∧
  s.arg1.size = s.exprCap.toNat ∧
  s.hash32.size = s.exprCap.toNat ∧
  s.bvarMaskLo.size = s.exprCap.toNat ∧
  s.bvarMaskHi.size = s.exprCap.toNat ∧
  s.extraCap.toNat < 2 ^ 29 ∧
  s.extraCount.toNat ≤ s.extraCap.toNat ∧
  s.extra0.size = s.extraCap.toNat ∧
  s.extra1.size = s.extraCap.toNat ∧
  s.lvlSliceCount.toNat ≤ s.lvlSliceCap.toNat ∧
  s.lvlSlices.size = s.lvlSliceCap.toNat ∧
  s.natCap.toNat < 2 ^ 29 ∧
  s.natCount.toNat ≤ s.natCap.toNat ∧
  s.natPool.size = s.natCap.toNat ∧
  s.strOffCap.toNat < 2 ^ 29 ∧
  s.strOffCount.toNat ≤ s.strOffCap.toNat ∧
  s.strOff.size = s.strOffCap.toNat ∧
  s.strByteCount.toNat ≤ s.strByteCap.toNat ∧
  s.strBytes.size = s.strByteCap.toNat

/-- Full arena-level mask invariant: every live handle in `a` satisfies `BVarMaskInv`
with respect to `toExpr lvlFuel f a e` for all `f ≤ fuel`, and every live handle's children
are live handles (closure under sub-handles). -/
structure ArenaMaskInv (a : ConIxArena) (lvlFuel fuel : Nat) : Prop where
  envMax   : a.env.exprs.totalSize.toNat < maxPhaseAHandles
  sizesOk  : ScratchExprSizesOk a.scratchExprs
  maskOk   : ∀ f ≤ fuel, ∀ e : ExprId, LiveExprHandle a e →
    BVarMaskInv (a.toExpr lvlFuel f e) (a.exprMaskLo e) (a.exprMaskHi e)

theorem allocNode_spec (s : ScratchExprSoA) (info a0 a1 h mLo mHi : UInt32)
    (hsz : ScratchExprSizesOk s) (hcount : s.exprCount.toNat < s.exprCap.toNat) :
    let (s', id) := s.allocNode info a0 a1 h mLo mHi
    id = mkScratchHandle s.exprCount.toNat ∧
    s'.exprCount.toNat = s.exprCount.toNat + 1 ∧
    ScratchExprSizesOk s' ∧
    ScratchExprExt s s' ∧
    s'.infoAt (scratchIndex id) = info ∧
    s'.arg0At (scratchIndex id) = a0 ∧
    s'.arg1At (scratchIndex id) = a1 ∧
    s'.maskLoAt (scratchIndex id) = mLo ∧
    s'.maskHiAt (scratchIndex id) = mHi := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
  dsimp only [ScratchExprSizesOk] at hsz
  dsimp only at hcount
  obtain ⟨hcap, _, hinf, ha0, ha1, hhs, hlo, hhi, hrest⟩ := hsz
  have hnotLe : u32Le ecap ec = false := by
    cases hb : u32Le ecap ec with
    | false => rfl
    | true => have := (u32Le_eq_true _ _).mp hb; omega
  unfold ScratchExprSoA.allocNode
  simp only [hnotLe, Bool.false_eq_true, ↓reduceIte]
  dsimp only [ScratchExprSizesOk, ScratchExprExt]
  have hadd : (ec + (1 : UInt32)).toNat = ec.toNat + 1 := by
    rw [UInt32.toNat_add]
    have : (1 : UInt32).toNat = 1 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hsi : scratchIndex (mkScratchHandle ec.toNat) = ec.toNat :=
    scratchIndex_mkScratchHandle (by omega)
  refine ⟨trivial, hadd,
    ⟨hcap, by rw [hadd]; omega, by simp [hinf], by simp [ha0], by simp [ha1], by simp [hhs],
     by simp [hlo], by simp [hhi], hrest⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, by dsimp only; rw [hadd]; omega, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, id⟩
    · intro i hi0; dsimp only at hi0 ⊢
      unfold ScratchExprSoA.infoAt
      rw [array_getD_eq_getElem! _ i _ (by simp [hinf]; omega),
          array_getD_eq_getElem! _ i _ (by rw [hinf]; omega),
          array_setIfInBounds_getElem! inf ec.toNat i _ (by rw [hinf]; omega)]
      simp [Nat.ne_of_lt hi0]
    · intro i hi0; dsimp only at hi0 ⊢
      unfold ScratchExprSoA.arg0At
      rw [array_getD_eq_getElem! _ i _ (by simp [ha0]; omega),
          array_getD_eq_getElem! _ i _ (by rw [ha0]; omega),
          array_setIfInBounds_getElem! x0 ec.toNat i _ (by rw [ha0]; omega)]
      simp [Nat.ne_of_lt hi0]
    · intro i hi0; dsimp only at hi0 ⊢
      unfold ScratchExprSoA.arg1At
      rw [array_getD_eq_getElem! _ i _ (by simp [ha1]; omega),
          array_getD_eq_getElem! _ i _ (by rw [ha1]; omega),
          array_setIfInBounds_getElem! x1 ec.toNat i _ (by rw [ha1]; omega)]
      simp [Nat.ne_of_lt hi0]
    · intro i hi0; dsimp only at hi0 ⊢
      unfold ScratchExprSoA.maskLoAt
      rw [array_getD_eq_getElem! _ i _ (by simp [hlo]; omega),
          array_getD_eq_getElem! _ i _ (by rw [hlo]; omega),
          array_setIfInBounds_getElem! lo ec.toNat i _ (by rw [hlo]; omega)]
      simp [Nat.ne_of_lt hi0]
    · intro i hi0; dsimp only at hi0 ⊢
      unfold ScratchExprSoA.maskHiAt
      rw [array_getD_eq_getElem! _ i _ (by simp [hhi]; omega),
          array_getD_eq_getElem! _ i _ (by rw [hhi]; omega),
          array_setIfInBounds_getElem! hi ec.toNat i _ (by rw [hhi]; omega)]
      simp [Nat.ne_of_lt hi0]
  · rw [hsi]; unfold ScratchExprSoA.infoAt
    rw [array_getD_eq_getElem! _ _ _ (by simp [hinf]; omega),
        array_setIfInBounds_getElem! inf _ _ _ (by rw [hinf]; omega)]; simp
  · rw [hsi]; unfold ScratchExprSoA.arg0At
    rw [array_getD_eq_getElem! _ _ _ (by simp [ha0]; omega),
        array_setIfInBounds_getElem! x0 _ _ _ (by rw [ha0]; omega)]; simp
  · rw [hsi]; unfold ScratchExprSoA.arg1At
    rw [array_getD_eq_getElem! _ _ _ (by simp [ha1]; omega),
        array_setIfInBounds_getElem! x1 _ _ _ (by rw [ha1]; omega)]; simp
  · rw [hsi]; unfold ScratchExprSoA.maskLoAt
    rw [array_getD_eq_getElem! _ _ _ (by simp [hlo]; omega),
        array_setIfInBounds_getElem! lo _ _ _ (by rw [hlo]; omega)]; simp
  · rw [hsi]; unfold ScratchExprSoA.maskHiAt
    rw [array_getD_eq_getElem! _ _ _ (by simp [hhi]; omega),
        array_setIfInBounds_getElem! hi _ _ _ (by rw [hhi]; omega)]; simp

theorem allocExtra_spec (s : ScratchExprSoA) (v0 v1 : UInt32)
    (hsz : ScratchExprSizesOk s) :
    let (s', h) := s.allocExtra v0 v1
    isSentinel32 h = false →
    h = mkScratchHandle s.extraCount.toNat ∧
    ScratchExprSizesOk s' ∧
    ScratchExprExt s s' ∧
    s'.extra0.getD (scratchIndex h) 0 = v0 ∧
    s'.extra1.getD (scratchIndex h) 0 = v1 := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
  unfold ScratchExprSoA.allocExtra
  by_cases hfull : u32Le excap exc = true
  · simp only [hfull, ↓reduceIte, isSentinel32_fallback]; intro h; exact Bool.noConfusion h
  · have hnf : u32Le excap exc = false := by
      cases hb : u32Le excap exc with
      | false => rfl
      | true => exact absurd hb hfull
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [ScratchExprSizesOk, ScratchExprExt]
    intro _
    dsimp only [ScratchExprSizesOk] at hsz
    obtain ⟨hcap, hcnt, hinf, ha0, ha1, hhs, hlo, hhi, hxcap, hxcnt, hx0, hx1, hrest⟩ := hsz
    have hxlt : exc.toNat < excap.toNat := by
      by_cases hlt : exc.toNat < excap.toNat
      · exact hlt
      · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
    have hadd : (exc + (1 : UInt32)).toNat = exc.toNat + 1 := by
      rw [UInt32.toNat_add]
      have : (1 : UInt32).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hsi : scratchIndex (mkScratchHandle exc.toNat) = exc.toNat :=
      scratchIndex_mkScratchHandle (by omega)
    refine ⟨trivial,
      ⟨hcap, hcnt, hinf, ha0, ha1, hhs, hlo, hhi, hxcap, by rw [hadd]; omega,
       by simp [hx0], by simp [hx1], hrest⟩,
      ⟨rfl, Nat.le_refl _, by dsimp only; rw [hadd]; omega, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
       fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
       ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩,
      ?_, ?_⟩
    · intro i hi0; dsimp only at hi0 ⊢
      rw [array_getD_eq_getElem! _ i _ (by simp [hx0]; omega),
          array_getD_eq_getElem! _ i _ (by rw [hx0]; omega),
          array_setIfInBounds_getElem! e0 exc.toNat i _ (by rw [hx0]; omega)]
      simp [Nat.ne_of_lt hi0]
    · intro i hi0; dsimp only at hi0 ⊢
      rw [array_getD_eq_getElem! _ i _ (by simp [hx1]; omega),
          array_getD_eq_getElem! _ i _ (by rw [hx1]; omega),
          array_setIfInBounds_getElem! e1 exc.toNat i _ (by rw [hx1]; omega)]
      simp [Nat.ne_of_lt hi0]
    · rw [hsi, array_getD_eq_getElem! _ _ _ (by simp [hx0]; omega),
          array_setIfInBounds_getElem! e0 _ _ _ (by rw [hx0]; omega)]; simp
    · rw [hsi, array_getD_eq_getElem! _ _ _ (by simp [hx1]; omega),
          array_setIfInBounds_getElem! e1 _ _ _ (by rw [hx1]; omega)]; simp

/-- **Master `mkScratchExpr2` specification (axiom-free, zero `sorry`):**
Whenever `mkScratchExpr2` returns a non-sentinel handle `(a', id)`, either:
* `a' = a` and `id` is an already-live handle in `a` (PhaseA or scratch hash-cons hit), OR
* `a'` monotonically extends `a` by one fresh scratch slot `id = mkScratchHandle a.scratchExprs.exprCount.toNat`
  holding exact `(info, a0, a1, mLo, mHi)`. -/
theorem mkScratchExpr2_spec (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32)
    (hmax : a.env.exprs.totalSize.toNat < maxPhaseAHandles)
    (hsz : ScratchExprSizesOk a.scratchExprs) :
    let (a', id) := a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch
    isSentinel32 id = false →
    a'.envBox = a.envBox ∧ a'.scratchLvls = a.scratchLvls ∧
    ScratchExprSizesOk a'.scratchExprs ∧
    ScratchExprExt a.scratchExprs a'.scratchExprs ∧
    LiveExprHandle a' id ∧
    a'.exprInfo id = info ∧ a'.exprArg0 id = a0 ∧ a'.exprArg1 id = a1 ∧
    ((a' = a ∧ LiveExprHandle a id) ∨
     (a'.exprMaskLo id = mLo ∧ a'.exprMaskHi id = mHi ∧
      id = mkScratchHandle a.scratchExprs.exprCount.toNat ∧
      a'.scratchExprs.exprCount.toNat = a.scratchExprs.exprCount.toNat + 1)) := by
  have hAlloc : ∀ (hcWrap : ScratchExprSoA → ExprId → ScratchExprSoA),
      (∀ s' id', (hcWrap s' id').info = s'.info ∧ (hcWrap s' id').arg0 = s'.arg0 ∧
        (hcWrap s' id').arg1 = s'.arg1 ∧ (hcWrap s' id').hash32 = s'.hash32 ∧
        (hcWrap s' id').bvarMaskLo = s'.bvarMaskLo ∧ (hcWrap s' id').bvarMaskHi = s'.bvarMaskHi ∧
        (hcWrap s' id').lvlSlices = s'.lvlSlices ∧ (hcWrap s' id').extra0 = s'.extra0 ∧
        (hcWrap s' id').extra1 = s'.extra1 ∧ (hcWrap s' id').natPool = s'.natPool ∧
        (hcWrap s' id').strOff = s'.strOff ∧ (hcWrap s' id').strBytes = s'.strBytes ∧
        (hcWrap s' id').exprCount = s'.exprCount ∧ (hcWrap s' id').exprCap = s'.exprCap ∧
        (hcWrap s' id').lvlSliceCount = s'.lvlSliceCount ∧ (hcWrap s' id').lvlSliceCap = s'.lvlSliceCap ∧
        (hcWrap s' id').extraCount = s'.extraCount ∧ (hcWrap s' id').extraCap = s'.extraCap ∧
        (hcWrap s' id').natCount = s'.natCount ∧ (hcWrap s' id').natCap = s'.natCap ∧
        (hcWrap s' id').strOffCount = s'.strOffCount ∧ (hcWrap s' id').strOffCap = s'.strOffCap ∧
        (hcWrap s' id').strByteCount = s'.strByteCount ∧ (hcWrap s' id').strByteCap = s'.strByteCap ∧
        (hcWrap s' id').substMemo = s'.substMemo ∧ (hcWrap s' id').substEpoch = s'.substEpoch) →
      let (se1, id) := a.scratchExprs.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi
      let a' : ConIxArena := ⟨a.envBox, a.scratchLvls, hcWrap se1 id⟩
      isSentinel32 id = false →
      a'.envBox = a.envBox ∧ a'.scratchLvls = a.scratchLvls ∧
      ScratchExprSizesOk a'.scratchExprs ∧
      ScratchExprExt a.scratchExprs a'.scratchExprs ∧
      LiveExprHandle a' id ∧
      a'.exprInfo id = info ∧ a'.exprArg0 id = a0 ∧ a'.exprArg1 id = a1 ∧
      ((a' = a ∧ LiveExprHandle a id) ∨
       (a'.exprMaskLo id = mLo ∧ a'.exprMaskHi id = mHi ∧
        id = mkScratchHandle a.scratchExprs.exprCount.toNat ∧
        a'.scratchExprs.exprCount.toNat = a.scratchExprs.exprCount.toNat + 1)) := by
    intro hcWrap hkeep
    dsimp only
    intro hns
    have hlt : a.scratchExprs.exprCount.toNat < a.scratchExprs.exprCap.toNat := by
      by_cases hlt0 : a.scratchExprs.exprCount.toNat < a.scratchExprs.exprCap.toNat
      · exact hlt0
      · exfalso
        have hle : u32Le a.scratchExprs.exprCap a.scratchExprs.exprCount = true :=
          (u32Le_eq_true _ _).mpr (by omega)
        simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte, isSentinel32_fallback] at hns
        exact Bool.noConfusion hns
    have hsp := allocNode_spec a.scratchExprs info a0 a1 (nonZeroHash32 h) mLo mHi hsz hlt
    rcases hal : a.scratchExprs.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with ⟨se1, id⟩
    simp only [hal] at hsp ⊢
    obtain ⟨hid, hcnt, hsz1, hext1, hiEq, ha0Eq, ha1Eq, hloEq, hhiEq⟩ := hsp
    have ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16,
          k17, k18, k19, k20, k21, k22, k23, k24, k25, k26⟩ := hkeep se1 id
    have hscr : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
    have hsi : scratchIndex id = a.scratchExprs.exprCount.toNat :=
      hid ▸ scratchIndex_mkScratchHandle (by have := hsz.1; omega)
    have hszW : ScratchExprSizesOk (hcWrap se1 id) := by
      unfold ScratchExprSizesOk at hsz1 ⊢
      rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16,
          k17, k18, k19, k20, k21, k22, k23, k24]
      exact hsz1
    have hextW : ScratchExprExt a.scratchExprs (hcWrap se1 id) := by
      refine ⟨k14 ▸ hext1.exprCap_eq, k13 ▸ hext1.exprCount_le, k17 ▸ hext1.extraCount_le,
        k15 ▸ hext1.lvlSlice_le, k19 ▸ hext1.natCount_le, k21 ▸ hext1.strOff_le,
        k23 ▸ hext1.strByte_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; unfold ScratchExprSoA.infoAt; rw [k1]; exact hext1.info_agree i hi
      · intro i hi; unfold ScratchExprSoA.arg0At; rw [k2]; exact hext1.arg0_agree i hi
      · intro i hi; unfold ScratchExprSoA.arg1At; rw [k3]; exact hext1.arg1_agree i hi
      · intro i hi; unfold ScratchExprSoA.maskLoAt; rw [k5]; exact hext1.maskLo_agree i hi
      · intro i hi; unfold ScratchExprSoA.maskHiAt; rw [k6]; exact hext1.maskHi_agree i hi
      · intro i hi; rw [k8]; exact hext1.extra0_agree i hi
      · intro i hi; rw [k9]; exact hext1.extra1_agree i hi
      · intro i hi; rw [k7]; exact hext1.lvl_agree i hi
      · intro i hi; rw [k10]; exact hext1.nat_agree i hi
      · intro i hi; rw [k11]; exact hext1.strOff_agree i hi
      · intro i hi; rw [k12]; exact hext1.strByte_agree i hi
      · intro hsm; unfold SubstMemoSoAOk; rw [k25, k26]; exact hext1.substMemo_pres hsm
    have hlive : LiveExprHandle ⟨a.envBox, a.scratchLvls, hcWrap se1 id⟩ id := by
      unfold LiveExprHandle
      simp only [hscr, ↓reduceIte, k13, hsi, hcnt]; omega
    refine ⟨trivial, trivial, hszW, hextW, hlive, ?_, ?_, ?_, Or.inr ⟨?_, ?_, hid, k13 ▸ hcnt⟩⟩
    · unfold ConIxArena.exprInfo; simp only [hscr, ↓reduceIte, u32_or_zero]; unfold ScratchExprSoA.infoAt at hiEq ⊢; rw [k1]; exact hiEq
    · unfold ConIxArena.exprArg0; simp only [hscr, ↓reduceIte, u32_or_zero]; unfold ScratchExprSoA.arg0At at ha0Eq ⊢; rw [k2]; exact ha0Eq
    · unfold ConIxArena.exprArg1; simp only [hscr, ↓reduceIte, u32_or_zero]; unfold ScratchExprSoA.arg1At at ha1Eq ⊢; rw [k3]; exact ha1Eq
    · unfold ConIxArena.exprMaskLo; simp only [hscr, ↓reduceIte, u32_or_zero]; unfold ScratchExprSoA.maskLoAt at hloEq ⊢; rw [k5]; exact hloEq
    · unfold ConIxArena.exprMaskHi; simp only [hscr, ↓reduceIte, u32_or_zero]; unfold ScratchExprSoA.maskHiAt at hhiEq ⊢; rw [k6]; exact hhiEq
  unfold ConIxArena.mkScratchExpr2
  dsimp only
  split
  · -- canEnvProbe = true
    split
    · -- envHit valid
      rename_i hcond
      intro _
      simp only [Bool.and_eq_true, bneU32_eq_true, u32Lt_eq_true] at hcond
      obtain ⟨⟨⟨⟨_, hlt⟩, hinfo⟩, ha0'⟩, ha1'⟩ := hcond
      have hinfo' := (beqU32_eq_true _ _).mp hinfo
      have ha0'' := (beqU32_eq_true _ _).mp ha0'
      have ha1'' := (beqU32_eq_true _ _).mp ha1'
      have hscr : isScratchHandle (a.env.exprs.hc.getRaw (packTagPair29 etag.toUInt8 (a0 &&& scratchIdxMask32) (a1 &&& scratchIdxMask32))) = false :=
        isScratchHandle_false_of_lt_maxPhaseA (Nat.lt_trans hlt hmax)
      have hlive : LiveExprHandle a (a.env.exprs.hc.getRaw (packTagPair29 etag.toUInt8 (a0 &&& scratchIdxMask32) (a1 &&& scratchIdxMask32))) := by
        unfold LiveExprHandle; simp [hscr, hlt]
      exact ⟨rfl, rfl, hsz, ScratchExprExt.refl _, hlive,
        by simp [ConIxArena.exprInfo, hscr, hinfo'],
        by simp [ConIxArena.exprArg0, hscr, ha0''],
        by simp [ConIxArena.exprArg1, hscr, ha1''],
        Or.inl ⟨rfl, hlive⟩⟩
    · -- envHit miss, try locHit
      split
      · split
        · rename_i hloc1 hloc2
          intro _
          simp only [Bool.and_eq_true, bneU32_eq_true] at hloc1
          simp only [Bool.and_eq_true, nat_blt_eq_true] at hloc2
          obtain ⟨⟨⟨hlt, hinfo⟩, ha0'⟩, ha1'⟩ := hloc2
          have hinfo' := (beqU32_eq_true _ _).mp hinfo
          have ha0'' := (beqU32_eq_true _ _).mp ha0'
          have ha1'' := (beqU32_eq_true _ _).mp ha1'
          have hlive : LiveExprHandle a (a.scratchExprs.hc.getSessionRaw (packTagHash58 etag.toUInt8 (mix58 (packPair30 a0 a1) info.toUInt64)) epoch) := by
            unfold LiveExprHandle; simp [hloc1.2, hlt]
          exact ⟨rfl, rfl, hsz, ScratchExprExt.refl _, hlive,
            by simp [ConIxArena.exprInfo, hloc1.2, hinfo'],
            by simp [ConIxArena.exprArg0, hloc1.2, ha0''],
            by simp [ConIxArena.exprArg1, hloc1.2, ha1''],
            Or.inl ⟨rfl, hlive⟩⟩
        · exact hAlloc (fun s' _ => s') (fun _ _ => by simp)
      · split
        · intro hns; simp [‹isSentinel32 _ = true›] at hns
        · exact hAlloc (fun s' id' => { s' with hc := s'.hc.insertSession _ id' epoch })
            (fun _ _ => by simp)
  · -- canEnvProbe = false
    split
    · split
      · rename_i hloc1 hloc2
        intro _
        simp only [Bool.and_eq_true, bneU32_eq_true] at hloc1
        simp only [Bool.and_eq_true, nat_blt_eq_true] at hloc2
        obtain ⟨⟨⟨hlt, hinfo⟩, ha0'⟩, ha1'⟩ := hloc2
        have hinfo' := (beqU32_eq_true _ _).mp hinfo
        have ha0'' := (beqU32_eq_true _ _).mp ha0'
        have ha1'' := (beqU32_eq_true _ _).mp ha1'
        have hlive : LiveExprHandle a (a.scratchExprs.hc.getSessionRaw (packTagHash58 etag.toUInt8 (mix58 (packPair30 a0 a1) info.toUInt64)) epoch) := by
          unfold LiveExprHandle; simp [hloc1.2, hlt]
        exact ⟨rfl, rfl, hsz, ScratchExprExt.refl _, hlive,
          by simp [ConIxArena.exprInfo, hloc1.2, hinfo'],
          by simp [ConIxArena.exprArg0, hloc1.2, ha0''],
          by simp [ConIxArena.exprArg1, hloc1.2, ha1''],
          Or.inl ⟨rfl, hlive⟩⟩
      · exact hAlloc (fun s' _ => s') (fun _ _ => by simp)
    · split
      · intro hns; simp [‹isSentinel32 _ = true›] at hns
      · exact hAlloc (fun s' id' => { s' with hc := s'.hc.insertSession _ id' epoch })
          (fun _ _ => by simp)

private theorem mkScratchExpr2_maskInv_of {a : ConIxArena} {etag a0 a1 info mLo mHi epoch : UInt32}
    {lvlFuel fuel : Nat} (hinv : ArenaMaskInv a lvlFuel (fuel + 1))
    (hstep : ∀ (a' : ConIxArena) (id : ExprId),
      a'.envBox = a.envBox → a'.scratchLvls = a.scratchLvls →
      ScratchExprExt a.scratchExprs a'.scratchExprs →
      a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprMaskLo id = mLo → a'.exprMaskHi id = mHi →
      BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) mLo mHi) :
    let (a', id) := a.mkScratchExpr2 etag a0 a1 info (0 : UInt32) mLo mHi epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  have hsp := mkScratchExpr2_spec a etag a0 a1 info (0 : UInt32) mLo mHi epoch hinv.envMax hinv.sizesOk
  rcases hres : a.mkScratchExpr2 etag a0 a1 info (0 : UInt32) mLo mHi epoch with ⟨a', id⟩
  simp only [hres] at hsp ⊢
  intro hns
  obtain ⟨heb, hsl, _, hext, _, hinfo, ha0, ha1, hcases⟩ := hsp hns
  rcases hcases with ⟨rfl, hlive⟩ | ⟨hlo, hhi, _, _⟩
  · exact hinv.maskOk (fuel + 1) (Nat.le_refl _) id hlive
  · rw [hlo, hhi]; exact hstep a' id heb hsl hext hinfo ha0 ha1 hlo hhi

/-! ## Exact tag-decoding lemmas for `ConIxArena.toExpr` -/

theorem toExpr_bvar (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagBVar) :
    a.toExpr lvlFuel (fuel + 1) e = .bvar (a.exprArg0 e).toNat := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte]

theorem toExpr_fvar (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagFVar) :
    a.toExpr lvlFuel (fuel + 1) e = .fvar (a.exprArg0 e).toNat (a.toExpr lvlFuel fuel (a.exprArg1 e)) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagFVar == etagBVar) = false by decide,
    show (etagFVar == etagFVar) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_sort (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagSort) :
    a.toExpr lvlFuel (fuel + 1) e = .sort (a.toLevel lvlFuel (a.exprArg0 e)) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagSort == etagBVar) = false by decide,
    show (etagSort == etagFVar) = false by decide,
    show (etagSort == etagSort) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_const0 (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagConst0) :
    a.toExpr lvlFuel (fuel + 1) e = .const (a.env.keyOfCid (a.exprArg0 e)) (a.toConstLevels lvlFuel e) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagConst0 == etagBVar) = false by decide,
    show (etagConst0 == etagFVar) = false by decide,
    show (etagConst0 == etagSort) = false by decide,
    show isConstTag etagConst0 = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_const1 (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagConst1) :
    a.toExpr lvlFuel (fuel + 1) e = .const (a.env.keyOfCid (a.exprArg0 e)) (a.toConstLevels lvlFuel e) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagConst1 == etagBVar) = false by decide,
    show (etagConst1 == etagFVar) = false by decide,
    show (etagConst1 == etagSort) = false by decide,
    show isConstTag etagConst1 = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_const (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagConst) :
    a.toExpr lvlFuel (fuel + 1) e = .const (a.env.keyOfCid (a.exprArg0 e)) (a.toConstLevels lvlFuel e) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagConst == etagBVar) = false by decide,
    show (etagConst == etagFVar) = false by decide,
    show (etagConst == etagSort) = false by decide,
    show isConstTag etagConst = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_app (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagApp) :
    a.toExpr lvlFuel (fuel + 1) e = .app (a.toExpr lvlFuel fuel (a.exprArg0 e)) (a.toExpr lvlFuel fuel (a.exprArg1 e)) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagApp == etagBVar) = false by decide,
    show (etagApp == etagFVar) = false by decide,
    show (etagApp == etagSort) = false by decide,
    show isConstTag etagApp = false by decide,
    show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_lam (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagLam) :
    a.toExpr lvlFuel (fuel + 1) e =
      .lam (a.toExpr lvlFuel fuel (a.exprArg0 e)) (a.toExpr lvlFuel fuel (a.exprArg1 e))
        { pw := decodePwCode8 (a.exprPwCode e) } := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagLam == etagBVar) = false by decide,
    show (etagLam == etagFVar) = false by decide,
    show (etagLam == etagSort) = false by decide,
    show isConstTag etagLam = false by decide,
    show (etagLam == etagApp) = false by decide,
    show (etagLam == etagLam) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_forallE (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagForallE) :
    a.toExpr lvlFuel (fuel + 1) e =
      .forallE (a.toExpr lvlFuel fuel (a.exprArg0 e)) (a.toExpr lvlFuel fuel (a.exprArg1 e))
        { pw := decodePwCode8 (a.exprPwCode e) } := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagForallE == etagBVar) = false by decide,
    show (etagForallE == etagFVar) = false by decide,
    show (etagForallE == etagSort) = false by decide,
    show isConstTag etagForallE = false by decide,
    show (etagForallE == etagApp) = false by decide,
    show (etagForallE == etagLam) = false by decide,
    show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_letE (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagLetE) :
    a.toExpr lvlFuel (fuel + 1) e =
      .letE (a.toExpr lvlFuel fuel (a.exprArg0 e))
        (a.toExpr lvlFuel fuel (a.extra0At (a.exprArg1 e)))
        (a.toExpr lvlFuel fuel (a.extra1At (a.exprArg1 e)))
        { nonDep := false } := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagLetE == etagBVar) = false by decide,
    show (etagLetE == etagFVar) = false by decide,
    show (etagLetE == etagSort) = false by decide,
    show isConstTag etagLetE = false by decide,
    show (etagLetE == etagApp) = false by decide,
    show (etagLetE == etagLam) = false by decide,
    show (etagLetE == etagForallE) = false by decide,
    show (etagLetE == etagLetE) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_natImm (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagNatImm) :
    a.toExpr lvlFuel (fuel + 1) e = .lit (.natVal (a.exprNatVal e)) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagNatImm == etagBVar) = false by decide,
    show (etagNatImm == etagFVar) = false by decide,
    show (etagNatImm == etagSort) = false by decide,
    show isConstTag etagNatImm = false by decide,
    show (etagNatImm == etagApp) = false by decide,
    show (etagNatImm == etagLam) = false by decide,
    show (etagNatImm == etagForallE) = false by decide,
    show (etagNatImm == etagLetE) = false by decide,
    show isNatTag etagNatImm = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_natBig (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagNatBig) :
    a.toExpr lvlFuel (fuel + 1) e = .lit (.natVal (a.exprNatVal e)) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagNatBig == etagBVar) = false by decide,
    show (etagNatBig == etagFVar) = false by decide,
    show (etagNatBig == etagSort) = false by decide,
    show isConstTag etagNatBig = false by decide,
    show (etagNatBig == etagApp) = false by decide,
    show (etagNatBig == etagLam) = false by decide,
    show (etagNatBig == etagForallE) = false by decide,
    show (etagNatBig == etagLetE) = false by decide,
    show isNatTag etagNatBig = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_strLit (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagStrLit) :
    a.toExpr lvlFuel (fuel + 1) e = .lit (.strVal (a.strLitToString e)) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagStrLit == etagBVar) = false by decide,
    show (etagStrLit == etagFVar) = false by decide,
    show (etagStrLit == etagSort) = false by decide,
    show isConstTag etagStrLit = false by decide,
    show (etagStrLit == etagApp) = false by decide,
    show (etagStrLit == etagLam) = false by decide,
    show (etagStrLit == etagForallE) = false by decide,
    show (etagStrLit == etagLetE) = false by decide,
    show isNatTag etagStrLit = false by decide,
    show (etagStrLit == etagStrLit) = true by decide, Bool.false_eq_true, ↓reduceIte]

theorem toExpr_proj (a : ConIxArena) (lvlFuel fuel : Nat) (e : ExprId) (ht : a.exprTag e = etagProj) :
    a.toExpr lvlFuel (fuel + 1) e =
      .proj (a.env.keyOfCid (a.exprArg0 e)) (a.extra0At (a.exprArg1 e)).toNat
        (a.toExpr lvlFuel fuel (a.extra1At (a.exprArg1 e))) := by
  conv => lhs; unfold ConIxArena.toExpr
  rw [ht]; dsimp only
  simp only [show (etagProj == etagBVar) = false by decide,
    show (etagProj == etagFVar) = false by decide,
    show (etagProj == etagSort) = false by decide,
    show isConstTag etagProj = false by decide,
    show (etagProj == etagApp) = false by decide,
    show (etagProj == etagLam) = false by decide,
    show (etagProj == etagForallE) = false by decide,
    show (etagProj == etagLetE) = false by decide,
    show isNatTag etagProj = false by decide,
    show (etagProj == etagStrLit) = false by decide,
    show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]

private theorem allocNode_closed_leaf_maskInv {eb : ConIxEnvBox} {sl : ScratchLevelSoA}
    {se : ScratchExprSoA} {info a0 a1 : UInt32} {lvlFuel fuel : Nat}
    (hsz : ScratchExprSizesOk se)
    (hclosed : ∀ (a' : ConIxArena) (id : ExprId),
      a'.exprInfo id = info →
      BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (0 : UInt32) (0 : UInt32)) :
    let (se', id) := se.allocNode info a0 a1 (0 : UInt32) (0 : UInt32) (0 : UInt32)
    let a' : ConIxArena := ⟨eb, sl, se'⟩
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  dsimp only
  intro hns
  have hlt : se.exprCount.toNat < se.exprCap.toNat := by
    by_cases hlt0 : se.exprCount.toNat < se.exprCap.toNat
    · exact hlt0
    · exfalso
      have hle : u32Le se.exprCap se.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
      simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte, isSentinel32_fallback] at hns
      exact Bool.noConfusion hns
  have hsp := allocNode_spec se info a0 a1 (0 : UInt32) (0 : UInt32) (0 : UInt32) hsz hlt
  rcases hal : se.allocNode info a0 a1 (0 : UInt32) (0 : UInt32) (0 : UInt32) with ⟨se', id⟩
  simp only [hal] at hsp ⊢
  obtain ⟨hid, _, _, _, hiEq, _, _, hloEq, hhiEq⟩ := hsp
  have hscr : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
  let a' : ConIxArena := ⟨eb, sl, se'⟩
  have hinfo : a'.exprInfo id = info := by
    unfold ConIxArena.exprInfo; simp only [a', hscr, ↓reduceIte, u32_or_zero]; exact hiEq
  have hlo : a'.exprMaskLo id = (0 : UInt32) := by
    unfold ConIxArena.exprMaskLo; simp only [a', hscr, ↓reduceIte, u32_or_zero]; exact hloEq
  have hhi : a'.exprMaskHi id = (0 : UInt32) := by
    unfold ConIxArena.exprMaskHi; simp only [a', hscr, ↓reduceIte, u32_or_zero]; exact hhiEq
  rw [hlo, hhi]
  exact hclosed a' id hinfo

/-- Helper: every `ConIxArena` leaf/constructor preserves `BVarMaskInv` on the freshly returned
node `id` whenever `mkScratchExpr2` (or `allocNode`) succeeds! -/
theorem mkBVar_maskInv (a : ConIxArena) (idx epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkBVar idx epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkBVar
  exact mkScratchExpr2_maskInv_of hinv fun a' id _ _ _ hinfo ha0 _ _ _ => by
    have htag : a'.exprTag id = etagBVar := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    rw [toExpr_bvar a' lvlFuel fuel id htag, ha0]
    exact bVarMaskInv_bvar idx.toNat

theorem mkFVar_maskInv (a : ConIxArena) (fvarId domTy epoch : UInt32) (isPrf : Bool)
    (lvlFuel fuel : Nat) (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkFVar fvarId domTy epoch isPrf
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkFVar
  exact mkScratchExpr2_maskInv_of hinv fun a' id _ _ _ hinfo _ _ _ _ => by
    have htag : a'.exprTag id = etagFVar := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    rw [toExpr_fvar a' lvlFuel fuel id htag]
    exact bVarMaskInv_fvar _ _

theorem mkSort_maskInv (a : ConIxArena) (u epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkSort u epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkSort
  exact mkScratchExpr2_maskInv_of hinv fun a' id _ _ _ hinfo _ _ _ _ => by
    have htag : a'.exprTag id = etagSort := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    rw [toExpr_sort a' lvlFuel fuel id htag]
    exact bVarMaskInv_sort _

theorem mkConst0_maskInv (a : ConIxArena) (cid epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkConst0 cid epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkConst0
  exact mkScratchExpr2_maskInv_of hinv fun a' id _ _ _ hinfo _ _ _ _ => by
    have htag : a'.exprTag id = etagConst0 := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    rw [toExpr_const0 a' lvlFuel fuel id htag]
    exact bVarMaskInv_const _ _

theorem mkConst1_maskInv (a : ConIxArena) (cid u epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkConst1 cid u epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkConst1
  exact mkScratchExpr2_maskInv_of hinv fun a' id _ _ _ hinfo _ _ _ _ => by
    have htag : a'.exprTag id = etagConst1 := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    rw [toExpr_const1 a' lvlFuel fuel id htag]
    exact bVarMaskInv_const _ _

theorem mkConst_maskInv (a : ConIxArena) (cid : ConstId) (us : Array LevelId) (epoch : UInt32)
    (lvlFuel fuel : Nat) (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkConst cid us epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkConst
  by_cases h0 : Nat.beq us.size 0 = true
  · simp only [h0, ↓reduceIte]; exact mkConst0_maskInv a cid epoch lvlFuel fuel hinv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : Nat.beq us.size 1 = true
    · simp only [h1, ↓reduceIte]
      exact mkConst1_maskInv a cid (us.getD 0 (0 : UInt32)) epoch lvlFuel fuel hinv
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rcases halS : a.scratchExprs.allocLvlSlice us with ⟨se1, packed⟩
      dsimp only
      by_cases hsp : isSentinel32 packed = true
      · simp only [hsp, ↓reduceIte]; intro hns; exact Bool.noConfusion hns
      · have hnsf : isSentinel32 packed = false := by
          cases hb : isSentinel32 packed with | false => rfl | true => exact absurd hb hsp
        simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
        have hwsSize : ∀ (src : Array UInt32) (base rem i : Nat) (dst : Array UInt32),
            (ScratchExprSoA.writeSliceLoop src base rem i dst).size = dst.size := by
          intro src base rem
          induction rem with
          | zero => intro _ dst; rfl
          | succ rem ih =>
            intro i dst
            unfold ScratchExprSoA.writeSliceLoop
            split
            · rfl
            · rw [ih, Array.size_setIfInBounds]
        have hsz1 : ScratchExprSizesOk se1 := by
          rcases hse : a.scratchExprs with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
            ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
          rw [hse] at halS
          unfold ScratchExprSoA.allocLvlSlice at halS
          by_cases h1c : (!Nat.ble (slc.toNat + us.size) slcap.toNat || !Nat.blt us.size 64) = true
          · simp only [h1c, ↓reduceIte, Prod.mk.injEq] at halS
            rw [← halS.2, isSentinel32_fallback] at hnsf; exact Bool.noConfusion hnsf
          · simp only [h1c, Bool.false_eq_true, ↓reduceIte] at halS
            by_cases h2c : (!Nat.blt slc.toNat 0x02000000) = true
            · simp only [h2c, ↓reduceIte, Prod.mk.injEq] at halS
              rw [← halS.2, isSentinel32_fallback] at hnsf; exact Bool.noConfusion hnsf
            · simp only [h2c, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at halS
              have hle : slc.toNat + us.size ≤ slcap.toNat := by
                cases hb : Nat.ble (slc.toNat + us.size) slcap.toNat with
                | true => exact (nat_ble_eq_true _ _).mp hb
                | false => simp [hb] at h1c
              have hszA := hinv.sizesOk
              rw [hse] at hszA
              dsimp only [ScratchExprSizesOk] at hszA
              obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, krest⟩ := hszA
              have hltCap : slcap.toNat < 2 ^ 32 := slcap.toBitVec.isLt
              have hadd : (slc + UInt32.ofNat us.size).toNat ≤ slcap.toNat := by
                rw [UInt32.toNat_add, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                exact hle
              rw [← halS.1]
              exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hadd, by rw [hwsSize, k14], krest⟩
        exact allocNode_closed_leaf_maskInv hsz1 fun a' id hinfo => by
          have htag : a'.exprTag id = etagConst := by
            unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
          rw [toExpr_const a' lvlFuel fuel id htag]
          exact bVarMaskInv_const _ _

theorem mkApp_maskInv (a : ConIxArena) (fn arg epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1))
    (hfn : LiveExprHandle a fn) (harg : LiveExprHandle a arg)
    (hExtToExpr : ∀ a' : ConIxArena, a'.envBox = a.envBox → a'.scratchLvls = a.scratchLvls →
      ScratchExprExt a.scratchExprs a'.scratchExprs →
      a'.toExpr lvlFuel fuel fn = a.toExpr lvlFuel fuel fn ∧
      a'.toExpr lvlFuel fuel arg = a.toExpr lvlFuel fuel arg) :
    let (a', id) := a.mkApp fn arg epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkApp
  exact mkScratchExpr2_maskInv_of hinv fun a' id heb hsl hext hinfo ha0 ha1 _ _ => by
    have htag : a'.exprTag id = etagApp := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have ⟨heqFn, heqArg⟩ := hExtToExpr a' heb hsl hext
    rw [toExpr_app a' lvlFuel fuel id htag, ha0, ha1, heqFn, heqArg]
    exact bVarMaskInv_app (hinv.maskOk fuel (by omega) fn hfn) (hinv.maskOk fuel (by omega) arg harg)

theorem mkLam_maskInv (a : ConIxArena) (domTy body pwCode epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1))
    (hdom : LiveExprHandle a domTy) (hbody : LiveExprHandle a body)
    (hExtToExpr : ∀ a' : ConIxArena, a'.envBox = a.envBox → a'.scratchLvls = a.scratchLvls →
      ScratchExprExt a.scratchExprs a'.scratchExprs →
      a'.toExpr lvlFuel fuel domTy = a.toExpr lvlFuel fuel domTy ∧
      a'.toExpr lvlFuel fuel body = a.toExpr lvlFuel fuel body) :
    let (a', id) := a.mkLam domTy body pwCode epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkLam
  exact mkScratchExpr2_maskInv_of hinv fun a' id heb hsl hext hinfo ha0 ha1 _ _ => by
    have htag : a'.exprTag id = etagLam := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have ⟨heqDom, heqBody⟩ := hExtToExpr a' heb hsl hext
    rw [toExpr_lam a' lvlFuel fuel id htag, ha0, ha1, heqDom, heqBody]
    exact bVarMaskInv_lam (hinv.maskOk fuel (by omega) domTy hdom)
      (hinv.maskOk fuel (by omega) body hbody)

theorem mkForallE_maskInv (a : ConIxArena) (domTy body pwCode epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1))
    (hdom : LiveExprHandle a domTy) (hbody : LiveExprHandle a body)
    (hExtToExpr : ∀ a' : ConIxArena, a'.envBox = a.envBox → a'.scratchLvls = a.scratchLvls →
      ScratchExprExt a.scratchExprs a'.scratchExprs →
      a'.toExpr lvlFuel fuel domTy = a.toExpr lvlFuel fuel domTy ∧
      a'.toExpr lvlFuel fuel body = a.toExpr lvlFuel fuel body) :
    let (a', id) := a.mkForallE domTy body pwCode epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkForallE
  exact mkScratchExpr2_maskInv_of hinv fun a' id heb hsl hext hinfo ha0 ha1 _ _ => by
    have htag : a'.exprTag id = etagForallE := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have ⟨heqDom, heqBody⟩ := hExtToExpr a' heb hsl hext
    rw [toExpr_forallE a' lvlFuel fuel id htag, ha0, ha1, heqDom, heqBody]
    exact bVarMaskInv_forallE (hinv.maskOk fuel (by omega) domTy hdom)
      (hinv.maskOk fuel (by omega) body hbody)

private theorem allocExtra_live_eq {s se1 : ScratchExprSoA} {v0 v1 ex : UInt32}
    (hal : s.allocExtra v0 v1 = (se1, ex)) :
    se1.exprCount = s.exprCount := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
  unfold ScratchExprSoA.allocExtra at hal
  split at hal <;> (simp only [Prod.mk.injEq] at hal; rw [← hal.1])

private theorem allocExtra_extraCount_succ {s se1 : ScratchExprSoA} {v0 v1 ex : UInt32}
    (hsz : ScratchExprSizesOk s) (hal : s.allocExtra v0 v1 = (se1, ex))
    (hnsEx : isSentinel32 ex = false) :
    se1.extraCount.toNat = s.extraCount.toNat + 1 := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
  unfold ScratchExprSoA.allocExtra at hal
  by_cases hfull : u32Le excap exc = true
  · simp only [hfull, ↓reduceIte, Prod.mk.injEq] at hal
    rw [← hal.2, isSentinel32_fallback] at hnsEx; exact Bool.noConfusion hnsEx
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hal
    have hlt : exc.toNat < excap.toNat := by
      by_cases h0 : exc.toNat < excap.toNat
      · exact h0
      · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
    dsimp only [ScratchExprSizesOk] at hsz
    have hxc := hsz.2.2.2.2.2.2.2.2.1
    rw [← hal.1, UInt32.toNat_add]
    have : (1 : UInt32).toNat = 1 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]

theorem mkLetE_maskInv (a : ConIxArena) (ty val body epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1))
    (hty : LiveExprHandle a ty) (hval : LiveExprHandle a val) (hbody : LiveExprHandle a body)
    (hExtToExpr : ∀ a' : ConIxArena, a'.envBox = a.envBox → a'.scratchLvls = a.scratchLvls →
      ScratchExprExt a.scratchExprs a'.scratchExprs →
      ∀ f ≤ fuel + 1, ∀ e, LiveExprHandle a e → a'.toExpr lvlFuel f e = a.toExpr lvlFuel f e) :
    let (a', id) := a.mkLetE ty val body epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkLetE
  dsimp only
  have hex := allocExtra_spec a.scratchExprs val body hinv.sizesOk
  rcases hal : a.scratchExprs.allocExtra val body with ⟨se1, ex⟩
  simp only [hal] at hex ⊢
  by_cases hsent : isSentinel32 ex = true
  · simp only [hsent, ↓reduceIte]; intro hns; exact Bool.noConfusion hns
  · have hnsEx : isSentinel32 ex = false := by
      cases hb : isSentinel32 ex with | false => rfl | true => exact absurd hb hsent
    simp only [hnsEx, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hexMk, hsz1, hext1, hex0, hex1⟩ := hex hnsEx
    let a1 : ConIxArena := ⟨a.envBox, a.scratchLvls, se1⟩
    have hcntEq : se1.exprCount = a.scratchExprs.exprCount := allocExtra_live_eq hal
    have hMaskAgree : ∀ e, LiveExprHandle a e →
        a1.exprMaskLo e = a.exprMaskLo e ∧ a1.exprMaskHi e = a.exprMaskHi e := by
      intro e he
      unfold LiveExprHandle at he
      unfold ConIxArena.exprMaskLo ConIxArena.exprMaskHi
      split at he
      · rename_i hs; simp [hs, a1, hext1.maskLo_agree _ he, hext1.maskHi_agree _ he]
      · rename_i hs; simp only [hs]; exact ⟨rfl, rfl⟩
    have hinv1 : ArenaMaskInv a1 lvlFuel (fuel + 1) := by
      refine ⟨hinv.envMax, hsz1, fun f hf e he => ?_⟩
      have hliveA : LiveExprHandle a e := by
        unfold LiveExprHandle at he ⊢
        split at he
        · rename_i hs; simp only [hs, ↓reduceIte]; dsimp only [a1] at he; rwa [hcntEq] at he
        · rename_i hs; simp only [hs]; exact he
      have hml := hMaskAgree e hliveA
      rw [hml.1, hml.2, hExtToExpr a1 rfl rfl hext1 f hf e hliveA]
      exact hinv.maskOk f hf e hliveA
    exact mkScratchExpr2_maskInv_of hinv1 fun a' id heb hsl hext2 hinfo ha0 ha1 _ _ => by
      have htag : a'.exprTag id = etagLetE := by
        unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      have hext12 : ScratchExprExt a.scratchExprs a'.scratchExprs := hext1.trans hext2
      have hscrEx : isScratchHandle ex = true := hexMk ▸ isScratchHandle_mkScratchHandle _
      have hsiEx : scratchIndex ex < se1.extraCount.toNat := by
        have hadd := allocExtra_extraCount_succ hinv.sizesOk hal hnsEx
        have hxc := hinv.sizesOk.2.2.2.2.2.2.2.2.1
        have hxcnt := hinv.sizesOk.2.2.2.2.2.2.2.2.2.1
        rw [hexMk, scratchIndex_mkScratchHandle (by omega), hadd]; omega
      have hex0' : a'.extra0At ex = val := by
        unfold ConIxArena.extra0At
        simp only [hscrEx, ↓reduceIte, hext2.extra0_agree _ hsiEx, hex0, u32_or_zero]
      have hex1' : a'.extra1At ex = body := by
        unfold ConIxArena.extra1At
        simp only [hscrEx, ↓reduceIte, hext2.extra1_agree _ hsiEx, hex1, u32_or_zero]
      have heqTy := hExtToExpr a' heb hsl hext12 fuel (by omega) ty hty
      have heqVal := hExtToExpr a' heb hsl hext12 fuel (by omega) val hval
      have heqBody := hExtToExpr a' heb hsl hext12 fuel (by omega) body hbody
      have ⟨mTlo, mThi⟩ := hMaskAgree ty hty
      have ⟨mVlo, mVhi⟩ := hMaskAgree val hval
      have ⟨mBlo, mBhi⟩ := hMaskAgree body hbody
      rw [toExpr_letE a' lvlFuel fuel id htag, ha0, ha1, hex0', hex1', heqTy, heqVal, heqBody,
          mTlo, mThi, mVlo, mVhi, mBlo, mBhi]
      exact bVarMaskInv_letE (hinv.maskOk fuel (by omega) ty hty)
        (hinv.maskOk fuel (by omega) val hval)
        (hinv.maskOk fuel (by omega) body hbody)

theorem mkNatLit_maskInv (a : ConIxArena) (n : Nat) (epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkNatLit n epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkNatLit
  by_cases hsmall : Nat.blt n 0x10000000000000000 = true
  · simp only [hsmall, ↓reduceIte]
    exact mkScratchExpr2_maskInv_of hinv fun a' id _ _ _ hinfo _ _ _ _ => by
      have htag : a'.exprTag id = etagNatImm := by
        unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      rw [toExpr_natImm a' lvlFuel fuel id htag]; exact bVarMaskInv_lit _
  · have hnf : Nat.blt n 0x10000000000000000 = false := by
      cases hb : Nat.blt n 0x10000000000000000 with
      | false => rfl
      | true => exact absurd hb hsmall
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    rcases halN : a.scratchExprs.allocNat n with ⟨se1, ph⟩
    dsimp only
    by_cases hsp : isSentinel32 ph = true
    · simp only [hsp, ↓reduceIte]; intro hns; exact Bool.noConfusion hns
    · have hnsf : isSentinel32 ph = false := by
        cases hb : isSentinel32 ph with | false => rfl | true => exact absurd hb hsp
      simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
      have hsz1 : ScratchExprSizesOk se1 := by
        rcases hse : a.scratchExprs with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
          ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
        rw [hse] at halN
        unfold ScratchExprSoA.allocNat at halN
        by_cases hfull : u32Le ncap nc = true
        · simp only [hfull, ↓reduceIte, Prod.mk.injEq] at halN
          rw [← halN.2, isSentinel32_fallback] at hnsf; exact Bool.noConfusion hnsf
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at halN
          have hszA := hinv.sizesOk; rw [hse] at hszA
          dsimp only [ScratchExprSizesOk] at hszA
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hrest⟩ := hszA
          have hnlt : nc.toNat < ncap.toNat := by
            by_cases hlt0 : nc.toNat < ncap.toNat
            · exact hlt0
            · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
          have hadd : (nc + (1 : UInt32)).toNat = nc.toNat + 1 := by
            rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [← halN.1]
          dsimp only [ScratchExprSizesOk]
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, by rw [hadd]; omega,
            by simp [h17], hrest⟩
      exact allocNode_closed_leaf_maskInv hsz1 fun a' id hinfo => by
        have htag : a'.exprTag id = etagNatBig := by
          unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
        rw [toExpr_natBig a' lvlFuel fuel id htag]; exact bVarMaskInv_lit _

theorem mkStrLit_maskInv (a : ConIxArena) (bs : Array UInt8) (epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1)) :
    let (a', id) := a.mkStrLit bs epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkStrLit
  dsimp only
  by_cases hfull : (u32Le a.scratchExprs.strOffCap a.scratchExprs.strOffCount ||
      !Nat.ble (a.scratchExprs.strByteCount.toNat + bs.size) a.scratchExprs.strByteCap.toNat) = true
  · simp only [hfull, ↓reduceIte, isSentinel32_fallback]; intro hns; exact Bool.noConfusion hns
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
    have hnotOr : u32Le a.scratchExprs.strOffCap a.scratchExprs.strOffCount = false ∧
        Nat.ble (a.scratchExprs.strByteCount.toNat + bs.size) a.scratchExprs.strByteCap.toNat = true := by
      cases hb1 : u32Le a.scratchExprs.strOffCap a.scratchExprs.strOffCount <;>
        cases hb2 : Nat.ble (a.scratchExprs.strByteCount.toNat + bs.size) a.scratchExprs.strByteCap.toNat <;>
        simp_all
    have hwbSize : ∀ (src : Array UInt8) (base rem i : Nat) (dst : Array UInt8),
        (ConIxArena.writeScratchBytesLoop src base rem i dst).size = dst.size := by
      intro src base rem
      induction rem with
      | zero => intro _ dst; rfl
      | succ rem ih =>
        intro i dst
        unfold ConIxArena.writeScratchBytesLoop
        split
        · rfl
        · rw [ih, Array.size_setIfInBounds]
    have hsz1 : ScratchExprSizesOk
        { a.scratchExprs with
          strOff := a.scratchExprs.strOff.setIfInBounds a.scratchExprs.strOffCount.toNat
            (UInt32.ofNat a.scratchExprs.strByteCount.toNat)
          strBytes := ConIxArena.writeScratchBytesLoop bs a.scratchExprs.strByteCount.toNat bs.size 0 a.scratchExprs.strBytes
          strOffCount := a.scratchExprs.strOffCount + (1 : UInt32)
          strByteCount := a.scratchExprs.strByteCount + UInt32.ofNat bs.size } := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
              h18, h19, h20, h21, h22⟩ := hinv.sizesOk
      have hltOff : a.scratchExprs.strOffCount.toNat < a.scratchExprs.strOffCap.toNat := by
        by_cases hlt0 : a.scratchExprs.strOffCount.toNat < a.scratchExprs.strOffCap.toNat
        · exact hlt0
        · exfalso
          have : u32Le a.scratchExprs.strOffCap a.scratchExprs.strOffCount = true :=
            (u32Le_eq_true _ _).mpr (by omega)
          rw [this] at hnotOr; exact Bool.noConfusion hnotOr.1
      have hleB : a.scratchExprs.strByteCount.toNat + bs.size ≤ a.scratchExprs.strByteCap.toNat :=
        (nat_ble_eq_true _ _).mp hnotOr.2
      have hadd1 : (a.scratchExprs.strOffCount + (1 : UInt32)).toNat = a.scratchExprs.strOffCount.toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
      have hadd2 : (a.scratchExprs.strByteCount + UInt32.ofNat bs.size).toNat ≤ a.scratchExprs.strByteCap.toNat := by
        have hltCap : a.scratchExprs.strByteCap.toNat < 2 ^ 32 := a.scratchExprs.strByteCap.toBitVec.isLt
        rw [UInt32.toNat_add, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hleB
      dsimp only [ScratchExprSizesOk]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, by rw [hadd1]; omega, by simp [h20], hadd2, by rw [hwbSize, h22]⟩
    exact allocNode_closed_leaf_maskInv hsz1 fun a' id hinfo => by
      have htag : a'.exprTag id = etagStrLit := by
        unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      rw [toExpr_strLit a' lvlFuel fuel id htag]; exact bVarMaskInv_lit _

theorem mkProj_maskInv (a : ConIxArena) (structCid fieldIdx sub epoch : UInt32) (lvlFuel fuel : Nat)
    (hinv : ArenaMaskInv a lvlFuel (fuel + 1))
    (hsub : LiveExprHandle a sub)
    (hExtToExpr : ∀ a' : ConIxArena, a'.envBox = a.envBox → a'.scratchLvls = a.scratchLvls →
      ScratchExprExt a.scratchExprs a'.scratchExprs →
      ∀ f ≤ fuel + 1, ∀ e, LiveExprHandle a e → a'.toExpr lvlFuel f e = a.toExpr lvlFuel f e) :
    let (a', id) := a.mkProj structCid fieldIdx sub epoch
    isSentinel32 id = false →
    BVarMaskInv (a'.toExpr lvlFuel (fuel + 1) id) (a'.exprMaskLo id) (a'.exprMaskHi id) := by
  unfold ConIxArena.mkProj
  dsimp only
  split
  · rename_i hhit
    intro _
    simp only [Bool.and_eq_true, bneU32_eq_true, nat_blt_eq_true] at hhit
    obtain ⟨⟨⟨⟨⟨⟨_, hscr⟩, hlt⟩, _⟩, _⟩, _⟩, _⟩ := hhit
    have hlive : LiveExprHandle a (a.scratchExprs.hc.getSessionRaw
        (packTagHash58 etagProj.toUInt8 (mix58 (packPair30 structCid sub) fieldIdx.toUInt64)) epoch) := by
      unfold LiveExprHandle; simp [hscr, hlt]
    exact hinv.maskOk (fuel + 1) (Nat.le_refl _) _ hlive
  · have hex := allocExtra_spec a.scratchExprs fieldIdx sub hinv.sizesOk
    rcases hal : a.scratchExprs.allocExtra fieldIdx sub with ⟨se1, ex⟩
    simp only [hal] at hex ⊢
    by_cases hsent : isSentinel32 ex = true
    · simp only [hsent, ↓reduceIte]; intro hns; exact Bool.noConfusion hns
    · have hnsEx : isSentinel32 ex = false := by
        cases hb : isSentinel32 ex with | false => rfl | true => exact absurd hb hsent
      simp only [hnsEx, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hexMk, hsz1, hext1, hex0, hex1⟩ := hex hnsEx
      have hcntEq : se1.exprCount = a.scratchExprs.exprCount := allocExtra_live_eq hal
      by_cases hltN : se1.exprCount.toNat < se1.exprCap.toNat
      · have halN := allocNode_spec se1
          (packInfo etagProj (infoHasFVar (a.exprInfo sub)) (infoHasLP (a.exprInfo sub)) true false pwCodeUnknown
            (infoBVarBound (a.exprInfo sub)))
          structCid ex (1 : UInt32) (a.exprMaskLo sub) (a.exprMaskHi sub) hsz1 hltN
        rcases hn : se1.allocNode
          (packInfo etagProj (infoHasFVar (a.exprInfo sub)) (infoHasLP (a.exprInfo sub)) true false pwCodeUnknown
            (infoBVarBound (a.exprInfo sub)))
          structCid ex (1 : UInt32) (a.exprMaskLo sub) (a.exprMaskHi sub) with ⟨se2, id⟩
        simp only [hn] at halN ⊢
        obtain ⟨hid, hcnt2, hsz2, hext2, hiEq, ha0Eq, ha1Eq, hloEq, hhiEq⟩ := halN
        by_cases hsn : isSentinel32 id = true
        · simp only [hsn, ↓reduceIte]; intro hns; exact Bool.noConfusion hns
        · have hnsId : isSentinel32 id = false := by
            cases hb : isSentinel32 id with | false => rfl | true => exact absurd hb hsn
          simp only [hnsId, Bool.false_eq_true, ↓reduceIte]
          intro _
          let pKey := packTagHash58 etagProj.toUInt8 (mix58 (packPair30 structCid sub) fieldIdx.toUInt64)
          let se3 : ScratchExprSoA := { se2 with hc := se2.hc.insertSession pKey id epoch }
          let a' : ConIxArena := ⟨a.envBox, a.scratchLvls, se3⟩
          have hscr : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
          have hsi : scratchIndex id = se1.exprCount.toNat :=
            hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
          have htag : a'.exprTag id = etagProj := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo
            simp only [hscr, ↓reduceIte, u32_or_zero, a', se3, ScratchExprSoA.infoAt] at hiEq ⊢
            rw [hiEq]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
          have ha1' : a'.exprArg1 id = ex := by
            unfold ConIxArena.exprArg1
            simp only [hscr, ↓reduceIte, u32_or_zero, a', se3, ScratchExprSoA.arg1At] at ha1Eq ⊢
            exact ha1Eq
          have hlo' : a'.exprMaskLo id = a.exprMaskLo sub := by
            conv => lhs; unfold ConIxArena.exprMaskLo
            simp only [hscr, ↓reduceIte, u32_or_zero, a', se3, ScratchExprSoA.maskLoAt] at hloEq ⊢
            exact hloEq
          have hhi' : a'.exprMaskHi id = a.exprMaskHi sub := by
            conv => lhs; unfold ConIxArena.exprMaskHi
            simp only [hscr, ↓reduceIte, u32_or_zero, a', se3, ScratchExprSoA.maskHiAt] at hhiEq ⊢
            exact hhiEq
          have hext23 : ScratchExprExt se2 se3 :=
            ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
             fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
             fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
             fun _ _ => rfl, fun h => h⟩
          have hext13 : ScratchExprExt a.scratchExprs se3 := (hext1.trans hext2).trans hext23
          have hscrEx : isScratchHandle ex = true := hexMk ▸ isScratchHandle_mkScratchHandle _
          have hsiEx : scratchIndex ex < se1.extraCount.toNat := by
            have hadd := allocExtra_extraCount_succ hinv.sizesOk hal hnsEx
            have hxc := hinv.sizesOk.2.2.2.2.2.2.2.2.1
            have hxcnt := hinv.sizesOk.2.2.2.2.2.2.2.2.2.1
            rw [hexMk, scratchIndex_mkScratchHandle (by omega), hadd]; omega
          have hex1' : a'.extra1At ex = sub := by
            unfold ConIxArena.extra1At
            simp only [hscrEx, ↓reduceIte, a', se3, hext2.extra1_agree _ hsiEx, hex1, u32_or_zero]
          have heqSub := hExtToExpr a' rfl rfl hext13 fuel (by omega) sub hsub
          rw [toExpr_proj a' lvlFuel fuel id htag, ha1', hex1', heqSub, hlo', hhi']
          exact bVarMaskInv_proj (hinv.maskOk fuel (by omega) sub hsub)
      · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
        simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte, isSentinel32_fallback]
        intro hns; exact Bool.noConfusion hns

end Ix.ConIx.Verify
