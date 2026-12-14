import IxMP.Word

/-! # Hardware 64-bit Limb Primitives (`IxCC.BigNat.LimbOps`)

The five 64-bit limb primitives used by `IxCC.BigNat`, with their specifications over `Nat`:

1. `addCarry64 (a b : UInt64) (c : Bool) : UInt64 × Bool` — 64-bit add with carry (`adc`)
2. `subBorrow64 (a b : UInt64) (bIn : Bool) : UInt64 × Bool` — 64-bit subtract with borrow (`sbb`)
3. `mulWide64 (a b : UInt64) : UInt64 × UInt64` — full 64×64 → 128-bit product returning `(lo, hi)` (`mul`)
4. `divWide64 (hi lo d : UInt64) (h : hi < d) : UInt64 × UInt64` — 128/64 division returning `(q, r)` (`div`)
5. `clz64 (x : UInt64) : UInt64` — count leading zeros, `clz64 0 = 64` (`lzcnt` / `bsr`)

## Conventions

- **Pair order:** `mulWide64` returns `(lo, hi)` (little-endian, matching `(lo, carry)`
  in `addCarry64`, `(lo, borrow)` in `subBorrow64`, little-endian limb arrays, and
  x86-64 `mul` `(RAX = lo, RDX = hi)`). `divWide64` returns `(q, r)` (matching x86-64
  `div r/m64` `(RAX = q, RDX = r)`).
- **Word-only bodies:** each primitive is written with the one-word functions of `IxMP.Word`,
  which use only `UInt64` operations. No body applies a `Nat` operation to a limb, so a compiled
  primitive never computes a `Nat` at or above `2^64`, which would leave the compiler's tagged
  `Nat` range. The carry, borrow and high-product components (`IxMP.Word.addCarryLo/Out`,
  `subBorrowLo/Out`, `mulWideHi`) are pinned to `adc`, `sbb` and `mul` by their statement
  theorems; `divWideQ/R` (a 64-step long division) and `clz` (a six-step search) run their
  `UInt64` bodies. The `Nat` formulas of the five primitives are theorems
  (`addCarry64_eq_nat`, …).
- **Pairs:** every pair result is destructured at its call site; the primitives are small and
  non-recursive, so the compiler inlines them and the pair is never built.
- **Ownership contract:** All arguments are raw scalar words (`UInt64` / `Bool`), requiring
  no heap allocation or reference-count operations.

## References

- Donald E. Knuth, *The Art of Computer Programming*, Vol. 2: *Seminumerical Algorithms*,
  §4.3.1 (Multiple-Precision Arithmetic).
- Alfred J. Menezes, Paul C. van Oorschot, Scott A. Vanstone, *Handbook of Applied Cryptography*,
  Ch. 14 (Efficient Implementation).
- Richard P. Brent and Paul Zimmermann, *Modern Computer Arithmetic*, §1.3–1.4.
- `IxCC/docs/bignum-design.md` (Scope, Representation, Proof obligation Layer 1).
-/

namespace IxCC.BigNat

/-- The limb radix `2 ^ 64`, used only in specifications and proofs (never in runtime code). -/
abbrev BASE : Nat := 2 ^ 64

/-- All-ones 64-bit word (`2^64 - 1`), constructed without any `Nat` literal `≥ 2^63`. -/
@[inline] def maxWord64 : UInt64 := (0 : UInt64) - 1

/-- The carry word (`0` or `1`) of a carry flag. -/
@[inline] def carryWord (c : Bool) : UInt64 := if c then 1 else 0

/-- 64-bit unsigned addition with carry-in, returning `(lo, carryOut)`.
Intended x86-64 lowering: `adc`. -/
@[inline] def addCarry64 (a b : UInt64) (c : Bool) : UInt64 × Bool :=
  (IxMP.Word.addCarryLo a b (carryWord c), decide (0 < IxMP.Word.addCarryOut a b (carryWord c)))

/-- 64-bit unsigned subtraction with borrow-in, returning `(lo, borrowOut)`.
`borrowOut = true` iff `a < b + bIn`. Intended x86-64 lowering: `sbb`. -/
@[inline] def subBorrow64 (a b : UInt64) (bIn : Bool) : UInt64 × Bool :=
  (IxMP.Word.subBorrowLo a b (carryWord bIn),
    decide (0 < IxMP.Word.subBorrowOut a b (carryWord bIn)))

/-- Full 64×64 → 128-bit unsigned multiplication returning `(lo, hi)` (little-endian:
`lo` is bits `[0..63]`, `hi` is bits `[64..127]`, matching x86-64 `mul` `(RAX, RDX)`). -/
@[inline] def mulWide64 (a b : UInt64) : UInt64 × UInt64 :=
  (a * b, IxMP.Word.mulWideHi a b)

/-- 128-by-64 unsigned division `(hi * 2^64 + lo) / d` returning `(q, r)` under the
no-overflow precondition `hi < d` (which ensures `0 < d` and `q < 2^64`, matching
x86-64 `div r/m64` `(RAX = q, RDX = r)`). Irreducible for elaboration: its components are 64-step
loops on a literal fuel, which `simp` and `ac_rfl` would otherwise unfold on concrete
arguments; proofs use `divWide64_fst`, `divWide64_snd` and `divWide64_spec`. -/
@[inline, irreducible] def divWide64 (hi lo d : UInt64) (h : hi < d) : UInt64 × UInt64 :=
  (IxMP.Word.divWideQ hi lo d h, IxMP.Word.divWideR hi lo d h)

/-- Count leading zeros in a 64-bit unsigned word, with `clz64 0 = 64`.
Intended x86-64 lowering: `lzcnt` (or `bsr` with zero guard). -/
@[inline] def clz64 (x : UInt64) : UInt64 := IxMP.Word.clz x

/-- Derived runtime helper: compute `a * b + acc + carry` as `(lo, hi)` using only
`mulWide64`, `addCarry64 _ _ false`, and raw 64-bit word additions (zero `Nat` arithmetic
and zero intermediate `Prod` allocations under ANF shrinking). Since
`(2^64 - 1)^2 + 2*(2^64 - 1) = 2^128 - 1 < 2^128`, the high word never overflows. -/
@[inline] def mulAddCarry64 (a b acc carry : UInt64) : UInt64 × UInt64 :=
  let p := mulWide64 a b
  let r1 := addCarry64 p.1 acc false
  let r2 := addCarry64 r1.1 carry false
  let c1 : UInt64 := if r1.2 then 1 else 0
  let c2 : UInt64 := if r2.2 then 1 else 0
  (r2.1, p.2 + c1 + c2)

/-! ### Exact Algebraic Specifications -/

theorem uint64_toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

theorem maxWord64_toNat : maxWord64.toNat = 2 ^ 64 - 1 := by
  unfold maxWord64
  rw [UInt64.toNat_sub]
  rfl

theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem carryOf_carryWord (c : Bool) : IxMP.Spec.carryOf (carryWord c).toNat = c.toNat := by
  cases c <;> rfl

/-- A `0`/`1` word read as a flag (`0 < w`) has the word's value. -/
theorem decide_pos_toNat {w : UInt64} (h : w.toNat ≤ 1) : (decide (0 < w)).toNat = w.toNat := by
  have hiff : (0 < w) ↔ 0 < w.toNat := UInt64.lt_iff_toNat_lt
  by_cases hw : 0 < w.toNat
  · rw [decide_eq_true (hiff.mpr hw), Bool.toNat_true]
    exact (Nat.le_antisymm h hw).symm
  · rw [decide_eq_false (fun h' => hw (hiff.mp h')), Bool.toNat_false]
    exact (Nat.eq_zero_of_not_pos hw).symm

theorem addCarry64_spec (a b : UInt64) (c : Bool) :
    (addCarry64 a b c).1.toNat + (addCarry64 a b c).2.toNat * 2 ^ 64 =
      a.toNat + b.toNat + c.toNat := by
  have h := IxMP.Word.addCarry_spec a b (carryWord c)
  rw [carryOf_carryWord] at h
  show (IxMP.Word.addCarryLo a b (carryWord c)).toNat +
      (decide (0 < IxMP.Word.addCarryOut a b (carryWord c))).toNat * 2 ^ 64 = _
  rw [decide_pos_toNat (IxMP.Word.addCarryOut_le_one a b (carryWord c))]
  exact h

theorem subBorrow64_spec (a b : UInt64) (bIn : Bool) :
    (subBorrow64 a b bIn).1.toNat + b.toNat + bIn.toNat =
      a.toNat + (subBorrow64 a b bIn).2.toNat * 2 ^ 64 := by
  have h := IxMP.Word.subBorrow_spec a b (carryWord bIn)
  have hle := IxMP.Word.subBorrowOut_le_one a b (carryWord bIn)
  rw [carryOf_carryWord] at h
  show (IxMP.Word.subBorrowLo a b (carryWord bIn)).toNat + b.toNat + bIn.toNat =
      a.toNat + (decide (0 < IxMP.Word.subBorrowOut a b (carryWord bIn))).toNat * 2 ^ 64
  rw [decide_pos_toNat hle]
  exact h

theorem mulWide64_spec (a b : UInt64) :
    (mulWide64 a b).1.toNat + (mulWide64 a b).2.toNat * 2 ^ 64 = a.toNat * b.toNat :=
  IxMP.Word.mulWide_spec a b

theorem divWide64_div_lt (hi lo d : UInt64) (h : hi < d) :
    (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat < 2 ^ 64 := by
  have hlt : hi.toNat < d.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hd : 0 < d.toNat := by omega
  have hlo : lo.toNat < 2 ^ 64 := uint64_toNat_lt lo
  rw [Nat.div_lt_iff_lt_mul hd]
  have hle : hi.toNat + 1 ≤ d.toNat := hlt
  have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ d.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hle
  omega

theorem divWide64_fst (hi lo d : UInt64) (h : hi < d) :
    (divWide64 hi lo d h).1.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat :=
  by unfold divWide64; exact IxMP.Word.divWideQ_toNat hi lo d h

theorem divWide64_snd (hi lo d : UInt64) (h : hi < d) :
    (divWide64 hi lo d h).2.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat :=
  by unfold divWide64; exact IxMP.Word.divWideR_toNat hi lo d h

theorem divWide64_snd_lt (hi lo d : UInt64) (h : hi < d) :
    (divWide64 hi lo d h).2 < d := by
  rw [UInt64.lt_iff_toNat_lt, divWide64_snd]
  have hlt : hi.toNat < d.toNat := UInt64.lt_iff_toNat_lt.mp h
  exact Nat.mod_lt _ (by omega)

theorem divWide64_spec (hi lo d : UInt64) (h : hi < d) :
    (divWide64 hi lo d h).1.toNat * d.toNat + (divWide64 hi lo d h).2.toNat =
      hi.toNat * 2 ^ 64 + lo.toNat ∧
    (divWide64 hi lo d h).2.toNat < d.toNat :=
  by unfold divWide64; exact IxMP.Word.divWide_spec hi lo d h

theorem clz64_zero : clz64 0 = 64 := rfl

theorem clz64_toNat_of_ne_zero (x : UInt64) (hx : x ≠ 0) :
    (clz64 x).toNat = 63 - Nat.log2 x.toNat := by
  have hx0 : x.toNat ≠ 0 := fun h0 => hx (UInt64.toNat_inj.mp (h0.trans UInt64.toNat_zero.symm))
  have h := IxMP.Word.clz_toNat x
  rw [ite_eq_right hx0] at h
  exact h

theorem clz64_lt_64 (x : UInt64) (hx : x ≠ 0) : (clz64 x).toNat < 64 := by
  rw [clz64_toNat_of_ne_zero x hx]
  omega

theorem clz64_le_64 (x : UInt64) : (clz64 x).toNat ≤ 64 := by
  by_cases hx : x = 0
  · subst hx; decide
  · exact Nat.le_of_lt (clz64_lt_64 x hx)

/-- A leading-zero count fits in a byte, so narrowing it to `UInt8` keeps its value. -/
theorem clz64_toUInt8_toNat (x : UInt64) : (clz64 x).toUInt8.toNat = (clz64 x).toNat := by
  have := clz64_le_64 x
  rw [UInt64.toNat_toUInt8]
  omega

theorem log2_uint64_lt_64 (x : UInt64) : Nat.log2 x.toNat < 64 := by
  by_cases hx : x.toNat = 0
  · rw [hx]; decide
  · exact (Nat.log2_lt hx).mpr (uint64_toNat_lt x)

theorem clz64_spec (x : UInt64) (hx : x ≠ 0) :
    2 ^ (63 - (clz64 x).toNat) ≤ x.toNat ∧ x.toNat < 2 ^ (64 - (clz64 x).toNat) := by
  have hx0 : x.toNat ≠ 0 := by
    intro h0
    apply hx
    exact UInt64.toNat_inj.mp (by simpa using h0)
  have hlog : Nat.log2 x.toNat < 64 := log2_uint64_lt_64 x
  have hclz : (clz64 x).toNat = 63 - Nat.log2 x.toNat := clz64_toNat_of_ne_zero x hx
  have h1 : 63 - (clz64 x).toNat = Nat.log2 x.toNat := by omega
  have h2 : 64 - (clz64 x).toNat = Nat.log2 x.toNat + 1 := by omega
  rw [h1, h2]
  constructor
  · exact (Nat.le_log2 hx0).mp (Nat.le_refl _)
  · exact (Nat.log2_lt hx0).mp (Nat.lt_succ_self _)

theorem clz64_shift_norm (x : UInt64) (hx : x ≠ 0) :
    2 ^ 63 ≤ x.toNat * 2 ^ (clz64 x).toNat ∧ x.toNat * 2 ^ (clz64 x).toNat < 2 ^ 64 := by
  have ⟨hlo, hhi⟩ := clz64_spec x hx
  have hlt : (clz64 x).toNat < 64 := clz64_lt_64 x hx
  have hpos : 0 < 2 ^ (clz64 x).toNat := Nat.two_pow_pos _
  constructor
  · have h1 := Nat.mul_le_mul_right (2 ^ (clz64 x).toNat) hlo
    rw [← Nat.pow_add] at h1
    have heq : 63 - (clz64 x).toNat + (clz64 x).toNat = 63 := by omega
    rw [heq] at h1
    exact h1
  · have h2 := Nat.mul_lt_mul_of_pos_right hhi hpos
    rw [← Nat.pow_add] at h2
    have heq : 64 - (clz64 x).toNat + (clz64 x).toNat = 64 := by omega
    rw [heq] at h2
    exact h2

private theorem mulAddCarry64_hi_lt {B a b acc carry pLo pHi s1 c1 s2 c2 : Nat}
    (hbound : a * b + acc + carry < B * B)
    (hmul : pLo + pHi * B = a * b)
    (hs1 : s1 + c1 * B = pLo + acc)
    (hs2 : s2 + c2 * B = s1 + carry) :
    s2 + (pHi + c1 + c2) * B = a * b + acc + carry ∧ pHi + c1 + c2 < B := by
  have htot : s2 + (pHi + c1 + c2) * B = a * b + acc + carry := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hlt : (pHi + c1 + c2) * B < B * B := by omega
  have hhi : pHi + c1 + c2 < B :=
    match Nat.lt_or_ge (pHi + c1 + c2) B with
    | Or.inl h => h
    | Or.inr h => False.elim ((Nat.not_le_of_gt hlt) (Nat.mul_le_mul_right B h))
  exact ⟨htot, hhi⟩

theorem mulAddCarry64_spec (a b acc carry : UInt64) :
    (mulAddCarry64 a b acc carry).1.toNat + (mulAddCarry64 a b acc carry).2.toNat * 2 ^ 64 =
      a.toNat * b.toNat + acc.toNat + carry.toNat := by
  unfold mulAddCarry64
  dsimp only
  have ha : a.toNat < 2 ^ 64 := uint64_toNat_lt a
  have hb : b.toNat < 2 ^ 64 := uint64_toNat_lt b
  have hacc : acc.toNat < 2 ^ 64 := uint64_toNat_lt acc
  have hcar : carry.toNat < 2 ^ 64 := uint64_toNat_lt carry
  have hbound : a.toNat * b.toNat + acc.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hprod : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul := mulWide64_spec a b
  have hs1 := addCarry64_spec (mulWide64 a b).1 acc false
  have hs2 := addCarry64_spec (addCarry64 (mulWide64 a b).1 acc false).1 carry false
  have hf : false.toNat = 0 := rfl
  rw [hf, Nat.add_zero] at hs1 hs2
  have ⟨htot, hlt⟩ := mulAddCarry64_hi_lt hbound hmul hs1 hs2
  have hc : ∀ x : Bool, (if x then (1 : UInt64) else 0).toNat = x.toNat := by
    intro x; cases x <;> rfl
  have hc1 := hc (addCarry64 (mulWide64 a b).1 acc false).2
  have hc2 := hc (addCarry64 (addCarry64 (mulWide64 a b).1 acc false).1 carry false).2
  have hadd : ∀ (x y : UInt64), x.toNat + y.toNat < 2 ^ 64 → (x + y).toNat = x.toNat + y.toNat := by
    intro x y hxy
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hxy
  have h1 := hadd (mulWide64 a b).2 (if (addCarry64 (mulWide64 a b).1 acc false).2 then 1 else 0)
    (by rw [hc1]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have h2 := hadd ((mulWide64 a b).2 + if (addCarry64 (mulWide64 a b).1 acc false).2 then 1 else 0)
    (if (addCarry64 (addCarry64 (mulWide64 a b).1 acc false).1 carry false).2 then 1 else 0)
    (by rw [h1, hc1, hc2]; exact hlt)
  rw [h2, h1, hc1, hc2]
  exact htot

/-! ### The primitives as `Nat` formulas -/

theorem addCarry64_eq_nat (a b : UInt64) (c : Bool) :
    addCarry64 a b c =
      (UInt64.ofNat (a.toNat + b.toNat + c.toNat),
        decide (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat)) := by
  have hs := addCarry64_spec a b c
  have hl := uint64_toNat_lt (addCarry64 a b c).1
  cases h2 : (addCarry64 a b c).2 with
  | false =>
    rw [h2, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hs
    refine Prod.ext (UInt64.toNat_inj.mp ?_) ?_
    · rw [UInt64.toNat_ofNat', ← hs, Nat.mod_eq_of_lt hl]
    · exact h2.trans (decide_eq_false (Nat.not_le.mpr (by rw [← hs]; exact hl))).symm
  | true =>
    rw [h2, Bool.toNat_true, Nat.one_mul] at hs
    refine Prod.ext (UInt64.toNat_inj.mp ?_) ?_
    · rw [UInt64.toNat_ofNat', ← hs, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
    · exact h2.trans (decide_eq_true (by rw [← hs]; exact Nat.le_add_left _ _)).symm

theorem subBorrow64_eq_nat (a b : UInt64) (bIn : Bool) :
    subBorrow64 a b bIn =
      (UInt64.ofNat (if a.toNat < b.toNat + bIn.toNat then 2 ^ 64 + a.toNat - (b.toNat + bIn.toNat)
        else a.toNat - (b.toNat + bIn.toNat)), decide (a.toNat < b.toNat + bIn.toNat)) := by
  have hs := subBorrow64_spec a b bIn
  have hl := uint64_toNat_lt (subBorrow64 a b bIn).1
  cases h2 : (subBorrow64 a b bIn).2 with
  | false =>
    rw [h2, Bool.toNat_false, Nat.zero_mul, Nat.add_zero, Nat.add_assoc] at hs
    have hge : ¬ a.toNat < b.toNat + bIn.toNat :=
      Nat.not_lt_of_le (by rw [← hs]; exact Nat.le_add_left _ _)
    refine Prod.ext (UInt64.toNat_inj.mp ?_) ?_
    · rw [ite_eq_right hge, UInt64.toNat_ofNat', Nat.sub_eq_of_eq_add hs.symm, Nat.mod_eq_of_lt hl]
    · exact h2.trans (decide_eq_false hge).symm
  | true =>
    rw [h2, Bool.toNat_true, Nat.one_mul, Nat.add_assoc] at hs
    have hlt : a.toNat < b.toNat + bIn.toNat := Nat.not_le.mp fun hle => by
      have h3 : 2 ^ 64 + (b.toNat + bIn.toNat) ≤
          (subBorrow64 a b bIn).1.toNat + (b.toNat + bIn.toNat) := by
        rw [hs, Nat.add_comm a.toNat]
        exact Nat.add_le_add_left hle _
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl (Nat.le_of_add_le_add_right h3))
    refine Prod.ext (UInt64.toNat_inj.mp ?_) ?_
    · rw [ite_eq_left hlt, UInt64.toNat_ofNat',
        Nat.sub_eq_of_eq_add ((Nat.add_comm (2 ^ 64) a.toNat).trans hs.symm), Nat.mod_eq_of_lt hl]
    · exact h2.trans (decide_eq_true hlt).symm

theorem mulWide64_eq_nat (a b : UInt64) :
    mulWide64 a b =
      (UInt64.ofNat (a.toNat * b.toNat % 2 ^ 64), UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)) := by
  have hs := mulWide64_spec a b
  have hl := uint64_toNat_lt (mulWide64 a b).1
  have hh := uint64_toNat_lt (mulWide64 a b).2
  refine Prod.ext (UInt64.toNat_inj.mp ?_) (UInt64.toNat_inj.mp ?_)
  · rw [UInt64.toNat_ofNat', Nat.mod_mod, ← hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  · rw [UInt64.toNat_ofNat', ← hs, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
      Nat.div_eq_of_lt hl, Nat.zero_add, Nat.mod_eq_of_lt hh]

theorem divWide64_eq_nat (hi lo d : UInt64) (h : hi < d) :
    divWide64 hi lo d h =
      (UInt64.ofNat ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat),
        UInt64.ofNat ((hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat)) := by
  have hq := uint64_toNat_lt (divWide64 hi lo d h).1
  have hr := uint64_toNat_lt (divWide64 hi lo d h).2
  refine Prod.ext (UInt64.toNat_inj.mp ?_) (UInt64.toNat_inj.mp ?_)
  · rw [UInt64.toNat_ofNat', ← divWide64_fst hi lo d h, Nat.mod_eq_of_lt hq]
  · rw [UInt64.toNat_ofNat', ← divWide64_snd hi lo d h, Nat.mod_eq_of_lt hr]

theorem clz64_eq_nat (x : UInt64) :
    clz64 x = if x == 0 then 64 else UInt64.ofNat (63 - Nat.log2 x.toNat) := by
  by_cases hx : x = 0
  · subst hx
    exact clz64_zero
  · have hb : (x == 0) = false := beq_false_of_ne hx
    rw [hb, ite_eq_right Bool.false_ne_true]
    apply UInt64.toNat_inj.mp
    rw [clz64_toNat_of_ne_zero x hx, UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by omega)).symm

end IxCC.BigNat
