import Aiur.Mutable.EvalCorrectness
import Aiur.Library.U32.Goldilocks
import IxCC.Lam.Syntax
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Pure Unmemoized 64-Bit `Nat` & Stage-W1 Word Primitives for Mutable Aiur (`IxCCAiur.Mutable.PrimSpec`)

Defines compact precommitted lookup tables (max height `65,536`, matching `<RANGE16>`, with
`u8_pair_range` and `u8_bitops` sharing the single `65,536`-row input table `u8_pair_in`) and
47 pure (`isMutable := false`) `Aiur.Mutable.MutFunction Nat` helpers under global
`primProgram.noMemoize := true` (zero `QueryMap` hashmaps, zero timestamps):

- **Precommitted tables & maps (max height `65,536`)**:
  - `u8_range(x) -> ()` (`0..255`, 256 rows)
  - `u7_range(x) -> ()` (`0..127`, 128 rows)
  - `u8_pair_range(b0, b1) -> ()` (`[0..255] × [0..255]`, 65,536 rows, sharing `u8_pair_in`)
  - `u8_bitops(a, b) -> (a &&& b, a ||| b, a ^^^ b)` (`[0..255] × [0..255]`, 65,536 rows, sharing `u8_pair_in`)
  - `pow2_u32(k) -> 2^k` (`0..31`, 32 rows)
- **Canonical 64-bit representation (`U64Val`)**:
  Full 64-bit `Nat` and Stage-W1 fixed-width words (`UInt8`/`UInt16`/`UInt32`/`UInt64`) are
  carried as 32-bit limb pairs `(lo, hi)` with `lo, hi < 2^32`, while single-`Field` runtime
  quantities (`rc`, array `len`/`cap`/indices) are bounded by `rcLimit := 2^31` and public
  Goldilocks `Field` inputs/outputs at `entryE` are bounded by `castBound := 2^63`.
  Every intermediate field expression in every helper is strictly below `castBound := 2^63`,
  preventing modular wraparound in Goldilocks (`p = 2^64 - 2^32 + 1`).

Main results:
- `primFunctions_allPure` & `primProgram_noMemoize`: all helpers are pure and `primProgram`
  has global `noMemoize = true`.
- `primTables_check`, `primTables_check_toField`, `primTables_check_eq`, `primProgram_typecheck`,
  `primProgram_toField_typecheck`, `primProgram_goldilocks_typecheck`: symbolic table and
  typecheck proofs over both `Nat` and any `SmallCast F` field.
- Exact backward `EvalFn` soundness theorems for all 5 maps and all 47 helper functions
  (including fast 32-bit `p_land32`/`p_lor32`/`p_xor32` and direct `pow2_u32`-backed shifts
  `p_u64_shr_k`/`p_u64_shl_k`), preserving both immutable heap and mutable RAM, parameterized by
  `HasPrims prog`.
- Executable `MutHintProvider` (`primDispatcherWith`, `primHintsWith`, `primHints`) and
  completeness certificate (`primHints_valid`) covering all 47 functions and all active hint
  channels.
-/

namespace IxCCAiur.Mutable.PrimSpec

open Aiur.Mutable

/-! ## Field Bounds, `SmallCast`, `U64Val`, and Bitwise Arithmetic Lemmas -/

/-- Exclusive upper bound (`2^64`) for 64-bit `Nat` and fixed-width word values. -/
def natLimit : Nat := 2 ^ 64

/-- Exclusive upper bound (`2^32`) for each 32-bit limb of a 64-bit value. -/
def limbLimit : Nat := 2 ^ 32

/-- Exclusive upper bound (`2^31`) for single-`Field` runtime quantities (refcounts,
array lengths/capacities, and indices). -/
def rcLimit : Nat := 2 ^ 31

/-- Injectivity bound (`2^63`) for `Nat.cast : Nat → F`. Every intermediate field arithmetic
value in every helper stays strictly below `castBound < Goldilocks.modulus`. -/
def castBound : Nat := 2 ^ 63

/-- Goldilocks prime field (`p = 2 ^ 64 - 2 ^ 32 + 1`). -/
abbrev GF := Aiur.Library.U32.Goldilocks.F

/-- Natural casts into `F` are injective below `2 ^ 63`. -/
def SmallCast (F : Type) [NatCast F] : Prop :=
  Set.InjOn (Nat.cast : Nat → F) (Set.Iio castBound)

theorem SmallCast.of_charP (F : Type) [AddGroupWithOne F] (p : Nat) [CharP F p]
    (large : castBound ≤ p) : SmallCast F := by
  intro a ha b hb equal
  exact CharP.natCast_injOn_Iio F p (lt_of_lt_of_le ha large) (lt_of_lt_of_le hb large) equal

theorem SmallCast.of_charZero (F : Type) [AddMonoidWithOne F] [CharZero F] : SmallCast F := by
  intro a _ b _ equal
  exact Nat.cast_injective equal

theorem goldilocks_smallCast : SmallCast GF :=
  SmallCast.of_charP GF Aiur.Library.U32.Goldilocks.modulus (by decide)

theorem SmallCast.inj {F : Type} [NatCast F] (sc : SmallCast F) {a b : Nat}
    (ha : a < castBound) (hb : b < castBound) (h : (a : F) = (b : F)) : a = b :=
  sc ha hb h

/-- Canonical encoding of a `Bool` as `0` (`false`) or `1` (`true`). -/
def boolToNat (b : Bool) : Nat := if b then 1 else 0

theorem boolToNat_lt_rcLimit (b : Bool) : boolToNat b < rcLimit := by
  cases b <;> simp [boolToNat, rcLimit]

theorem boolToNat_lt_natLimit (b : Bool) : boolToNat b < natLimit := by
  cases b <;> simp [boolToNat, natLimit]

/-- Canonical 64-bit `(lo, hi)` limb representation of `n < 2 ^ 64`. -/
def U64Val {F : Type} [NatCast F] (lo hi : F) (n : Nat) : Prop :=
  n < 2 ^ 64 ∧ lo = ((n % 2 ^ 32 : Nat) : F) ∧ hi = ((n / 2 ^ 32 : Nat) : F)

theorem U64Val.lt {F : Type} [NatCast F] {lo hi : F} {n : Nat}
    (h : U64Val lo hi n) : n < 2 ^ 64 := h.1

theorem U64Val.lo_lt {F : Type} [NatCast F] {lo hi : F} {n : Nat}
    (_ : U64Val lo hi n) : n % 2 ^ 32 < 2 ^ 32 :=
  Nat.mod_lt n (by decide)

theorem U64Val.hi_lt {F : Type} [NatCast F] {lo hi : F} {n : Nat}
    (h : U64Val lo hi n) : n / 2 ^ 32 < 2 ^ 32 := by
  have := h.1
  omega

theorem U64Val.eq_of_eq {F : Type} [NatCast F] (sc : SmallCast F) {lo hi : F} {n₁ n₂ : Nat}
    (h₁ : U64Val lo hi n₁) (h₂ : U64Val lo hi n₂) : n₁ = n₂ := by
  have hlo : n₁ % 2 ^ 32 = n₂ % 2 ^ 32 :=
    sc.inj (by have := h₁.lo_lt; unfold castBound; omega)
      (by have := h₂.lo_lt; unfold castBound; omega) (h₁.2.1.symm.trans h₂.2.1)
  have hhi : n₁ / 2 ^ 32 = n₂ / 2 ^ 32 :=
    sc.inj (by have := h₁.hi_lt; unfold castBound; omega)
      (by have := h₂.hi_lt; unfold castBound; omega) (h₁.2.2.symm.trans h₂.2.2)
  omega

theorem U64Val.recombine {F : Type} [NatCast F] {loN hiN : Nat}
    (hlo : loN < 2 ^ 32) (hhi : hiN < 2 ^ 32) :
    U64Val (loN : F) (hiN : F) (loN + 2 ^ 32 * hiN) := by
  refine ⟨by omega, ?_, ?_⟩
  · congr 1
    omega
  · congr 1
    omega

theorem U64Val.of_lt_limb {F : Type} [NatCast F] {n : Nat} (hn : n < 2 ^ 32) :
    U64Val (n : F) ((0 : Nat) : F) n := by
  simpa using U64Val.recombine (F := F) hn (by decide : 0 < 2 ^ 32)

theorem U64Val.of_lt_natLimit {F : Type} [NatCast F] {n : Nat} (hn : n < natLimit) :
    U64Val ((n % 2 ^ 32 : Nat) : F) ((n / 2 ^ 32 : Nat) : F) n :=
  ⟨hn, rfl, rfl⟩

theorem U64Val.zero {F : Type} [NatCast F] :
    U64Val ((0 : Nat) : F) ((0 : Nat) : F) 0 :=
  U64Val.of_lt_limb (by decide)

theorem U64Val.lo_hi_eq_iff {F : Type} [NatCast F] (sc : SmallCast F)
    {lo₁ hi₁ lo₂ hi₂ : F} {n₁ n₂ : Nat}
    (h₁ : U64Val lo₁ hi₁ n₁) (h₂ : U64Val lo₂ hi₂ n₂) :
    (lo₁ = lo₂ ∧ hi₁ = hi₂) ↔ n₁ = n₂ := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact U64Val.eq_of_eq sc h₁ h₂
  · rintro rfl
    exact ⟨h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩

/-! ### Bitwise Limb Recombination Lemmas -/

private theorem testBit_add_two_pow_mul {w a b k : Nat} (ha : a < 2 ^ w) :
    (a + 2 ^ w * b).testBit k = if k < w then a.testBit k else b.testBit (k - w) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hk
  · have hpow : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hmul : a + 2 ^ w * b = a + 2 ^ k * (2 ^ (w - k) * b) := by rw [hpow, Nat.mul_assoc]
    have hdiv : (a + 2 ^ w * b) / 2 ^ k = a / 2 ^ k + 2 ^ (w - k) * b := by
      rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    have heven : 2 ∣ 2 ^ (w - k) := by
      have h1 : 1 ≤ w - k := by omega
      rw [show w - k = 1 + (w - k - 1) by omega, Nat.pow_add, Nat.pow_one]
      exact Nat.dvd_mul_right 2 _
    obtain ⟨m, hm⟩ := heven
    rw [hdiv, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hpow : 2 ^ k = 2 ^ w * 2 ^ (k - w) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a + 2 ^ w * b) / 2 ^ k = b / 2 ^ (k - w) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

theorem land_limb_combine {w a0 a1 b0 b1 : Nat} (ha0 : a0 < 2 ^ w) (hb0 : b0 < 2 ^ w) :
    (a0 + 2 ^ w * a1) &&& (b0 + 2 ^ w * b1) = (a0 &&& b0) + 2 ^ w * (a1 &&& b1) := by
  have hlo : a0 &&& b0 < 2 ^ w := lt_of_le_of_lt Nat.and_le_left ha0
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_add_two_pow_mul ha0, testBit_add_two_pow_mul hb0,
    testBit_add_two_pow_mul hlo]
  split_ifs <;> simp [Nat.testBit_and]

theorem lor_limb_combine {w a0 a1 b0 b1 : Nat} (ha0 : a0 < 2 ^ w) (hb0 : b0 < 2 ^ w) :
    (a0 + 2 ^ w * a1) ||| (b0 + 2 ^ w * b1) = (a0 ||| b0) + 2 ^ w * (a1 ||| b1) := by
  have hlo : a0 ||| b0 < 2 ^ w := Nat.or_lt_two_pow ha0 hb0
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, testBit_add_two_pow_mul ha0, testBit_add_two_pow_mul hb0,
    testBit_add_two_pow_mul hlo]
  split_ifs <;> simp [Nat.testBit_or]

theorem xor_limb_combine {w a0 a1 b0 b1 : Nat} (ha0 : a0 < 2 ^ w) (hb0 : b0 < 2 ^ w) :
    (a0 + 2 ^ w * a1) ^^^ (b0 + 2 ^ w * b1) = (a0 ^^^ b0) + 2 ^ w * (a1 ^^^ b1) := by
  have hlo : a0 ^^^ b0 < 2 ^ w := Nat.xor_lt_two_pow ha0 hb0
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_add_two_pow_mul ha0, testBit_add_two_pow_mul hb0,
    testBit_add_two_pow_mul hlo]
  split_ifs <;> simp [Nat.testBit_xor]

theorem mod_limb_and_bits_sub_one (w : IxCC.Src.Width) (b : Nat) :
    (b % 2 ^ 32) &&& (w.bits - 1) = b % w.bits := by
  cases w
  · change (b % 2 ^ 32) &&& (2 ^ 3 - 1) = b % 2 ^ 3
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  · change (b % 2 ^ 32) &&& (2 ^ 4 - 1) = b % 2 ^ 4
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  · change (b % 2 ^ 32) &&& (2 ^ 5 - 1) = b % 2 ^ 5
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  · change (b % 2 ^ 32) &&& (2 ^ 6 - 1) = b % 2 ^ 6
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

theorem natShr_eval2_eq_div (a b : Nat) :
    (if a.log2 < b then 0 else a / 2 ^ b) = a / 2 ^ b := by
  split_ifs with h
  · symm
    apply Nat.div_eq_of_lt
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact Nat.two_pow_pos b
    · exact (Nat.log2_lt (by omega)).mp h
  · rfl

/-! ## Precommitted Tables and Maps (Max Height `65,536`, Shared `u8_pair_in`) -/

/-- Map constants inside a `MutTable`, matching `MutProgram.map`. -/
def mapTable {α β : Type} (f : α → β) (table : MutTable α) : MutTable β :=
  { table with rows := table.rows.map (MutConstant.map f) }

/-- Input rows `[0 .. n - 1]` for a 1-argument field lookup map. -/
def rangeInRows (n : Nat) : List (MutConstant Nat) :=
  (List.range n).map fun i => .tuple [.field i]

/-- Output rows (unit `()`) for a range-check lookup map of length `n`. -/
def rangeOutRows (n : Nat) : List (MutConstant Nat) :=
  List.replicate n (.tuple [])

/-- Canonical `(a, b) ∈ [0..255] × [0..255]` pair list (`65,536` rows), constructed via
nested `List.range 256` (matching `Aiur.Library.U8.StaticTables.pairInputs`) so kernel WHNF
never recurses deeper than 256. -/
def u8Pairs : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

/-- Input rows `(a, b) ∈ [0..255] × [0..255]` (`65,536` rows), shared by both
`u8_pair_range` and `u8_bitops` so the STARK backend deduplicates the input columns. -/
def u8PairInRows : List (MutConstant Nat) :=
  u8Pairs.map fun p => .tuple [.field p.1, .field p.2]

/-- Unit output rows `()` for `(a, b) ∈ [0..255] × [0..255]` (`65,536` rows). -/
def u8PairUnitOutRows : List (MutConstant Nat) :=
  u8Pairs.map fun _ => .tuple []

/-- Output rows `(a &&& b, a ||| b, a ^^^ b)` for `(a, b) ∈ [0..255] × [0..255]` (`65,536` rows). -/
def u8BitopsOutRows : List (MutConstant Nat) :=
  u8Pairs.map fun p => .tuple [.field (p.1 &&& p.2), .field (p.1 ||| p.2), .field (p.1 ^^^ p.2)]

/-- Output rows `2^k` for `k ∈ 0..31`. -/
def pow2U32OutRows : List (MutConstant Nat) :=
  (List.range 32).map fun k => .field (2 ^ k)

def u8RangeInTable : MutTable Nat :=
  { name := "u8_range_in", rowType := .tuple [.field], rows := rangeInRows 256 }

def u8RangeOutTable : MutTable Nat :=
  { name := "u8_range_out", rowType := .tuple [], rows := rangeOutRows 256 }

def u7RangeInTable : MutTable Nat :=
  { name := "u7_range_in", rowType := .tuple [.field], rows := rangeInRows 128 }

def u7RangeOutTable : MutTable Nat :=
  { name := "u7_range_out", rowType := .tuple [], rows := rangeOutRows 128 }

def u8PairInTable : MutTable Nat :=
  { name := "u8_pair_in", rowType := .tuple [.field, .field], rows := u8PairInRows }

def u8PairUnitOutTable : MutTable Nat :=
  { name := "u8_pair_unit_out", rowType := .tuple [], rows := u8PairUnitOutRows }

def u8BitopsOutTable : MutTable Nat :=
  { name := "u8_bitops_out", rowType := .tuple [.field, .field, .field],
    rows := u8BitopsOutRows }

def pow2U32InTable : MutTable Nat :=
  { name := "pow2_u32_in", rowType := .tuple [.field], rows := rangeInRows 32 }

def pow2U32OutTable : MutTable Nat :=
  { name := "pow2_u32_out", rowType := .field, rows := pow2U32OutRows }

def u8RangeMap : MutMapDecl :=
  { name := "u8_range"
    params := [("x", .field)]
    result := .tuple []
    input := "u8_range_in"
    output := "u8_range_out" }

def u7RangeMap : MutMapDecl :=
  { name := "u7_range"
    params := [("x", .field)]
    result := .tuple []
    input := "u7_range_in"
    output := "u7_range_out" }

def u8PairRangeMap : MutMapDecl :=
  { name := "u8_pair_range"
    params := [("b0", .field), ("b1", .field)]
    result := .tuple []
    input := "u8_pair_in"
    output := "u8_pair_unit_out" }

def u8BitopsMap : MutMapDecl :=
  { name := "u8_bitops"
    params := [("a", .field), ("b", .field)]
    result := .tuple [.field, .field, .field]
    input := "u8_pair_in"
    output := "u8_bitops_out" }

def pow2U32Map : MutMapDecl :=
  { name := "pow2_u32"
    params := [("k", .field)]
    result := .field
    input := "pow2_u32_in"
    output := "pow2_u32_out" }

/-- Precommitted tables supporting `u8_range` (256), `u7_range` (128),
`u8_pair_range` (65,536, sharing `u8_pair_in`), `u8_bitops` (65,536, sharing `u8_pair_in`),
and `pow2_u32` (32) — max height `65,536` matching `<RANGE16>`. -/
def primTables : List (MutTable Nat) :=
  [u8RangeInTable, u8RangeOutTable, u7RangeInTable, u7RangeOutTable,
   u8PairInTable, u8PairUnitOutTable, u8BitopsOutTable,
   pow2U32InTable, pow2U32OutTable]

/-- Precommitted lookup maps (`u8_range`, `u7_range`, `u8_pair_range`, `u8_bitops`, `pow2_u32`). -/
def primMaps : List MutMapDecl :=
  [u8RangeMap, u7RangeMap, u8PairRangeMap, u8BitopsMap, pow2U32Map]

/-! ## Pure Helper Functions (`isMutable := false`, Global `noMemoize := true`) -/

private abbrev eVar (s : String) : MutExpr Nat := .var s
private abbrev eLit (n : Nat) : MutExpr Nat := .literal n
private abbrev eAdd (l r : MutExpr Nat) : MutExpr Nat := .binary .add l r
private abbrev eSub (l r : MutExpr Nat) : MutExpr Nat := .binary .sub l r
private abbrev eMul (l r : MutExpr Nat) : MutExpr Nat := .binary .mul l r
private abbrev eSeq (e body : MutExpr Nat) : MutExpr Nat := .letValue .wildcard e body
private abbrev eAssertEq (msg : String) (l r : MutExpr Nat) : MutExpr Nat :=
  .assertEq { message := some msg, runtimeCheck := true } l r
private abbrev ty2 : MutTy := .tuple [.field, .field]
private abbrev ty3 : MutTy := .tuple [.field, .field, .field]
private abbrev ty4 : MutTy := .tuple [.field, .field, .field, .field]
private abbrev ty5 : MutTy := .tuple [.field, .field, .field, .field, .field]
private abbrev ty8 : MutTy :=
  .tuple [.field, .field, .field, .field, .field, .field, .field, .field]

/-! ### Group A: Range & 31-Bit Single-`Field` Runtime Helpers -/

/-- Pure helper checking `x < 2^16` via one `u8_pair_range` lookup. -/
def range16 : MutFunction Nat :=
  { name := "p_range16"
    params := [("x", .field)]
    result := .tuple []
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1"])
        (.hint ty2 (eVar "x") "prim.range16")
        (eSeq (.call "u8_pair_range" [eVar "b0", eVar "b1"])
          (eAssertEq "p_range16" (eVar "x")
            (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1"))))) }

/-- Pure helper splitting a 32-bit `Field` into `(lo16, hi16)` with `lo16, hi16 < 2^16`
using two direct `u8_pair_range` lookups (zero sub-calls, reusing `"prim.range32"`). -/
def pSplit16 : MutFunction Nat :=
  { name := "p_split16"
    params := [("x", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "x") "prim.range32")
        (eSeq (.call "u8_pair_range" [eVar "b0", eVar "b1"])
          (eSeq (.call "u8_pair_range" [eVar "b2", eVar "b3"])
            (.letValue (.bind "lo16") (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
              (.letValue (.bind "hi16") (eAdd (eVar "b2") (eMul (eLit 256) (eVar "b3")))
                (eSeq (eAssertEq "p_split16" (eVar "x")
                    (eAdd (eVar "lo16") (eMul (eLit 65536) (eVar "hi16"))))
                  (.tuple [eVar "lo16", eVar "hi16"])))))) }

/-- Pure helper checking `x < 2^31` via `u8_pair_range(b0, b1)` + `u8_range(b2)` + `u7_range(b3)`
(3 lookups). -/
def range31 : MutFunction Nat :=
  { name := "p_range31"
    params := [("x", .field)]
    result := .tuple []
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "x") "prim.range31")
        (eSeq (.call "u8_pair_range" [eVar "b0", eVar "b1"])
          (eSeq (.call "u8_range" [eVar "b2"])
            (eSeq (.call "u7_range" [eVar "b3"])
              (eAssertEq "p_range31" (eVar "x")
                (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                            (eMul (eLit 65536) (eVar "b2")))
                      (eMul (eLit 16777216) (eVar "b3"))))))) }

/-- Pure helper checking `x < 2^32` via two `u8_pair_range` lookups. -/
def range32 : MutFunction Nat :=
  { name := "p_range32"
    params := [("x", .field)]
    result := .tuple []
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "x") "prim.range32")
        (eSeq (.call "u8_pair_range" [eVar "b0", eVar "b1"])
          (eSeq (.call "u8_pair_range" [eVar "b2", eVar "b3"])
            (eAssertEq "p_range32" (eVar "x")
              (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                          (eMul (eLit 65536) (eVar "b2")))
                    (eMul (eLit 16777216) (eVar "b3")))))) }

/-- Pure 31-bit single-`Field` addition checking `a + b < 2^31`. -/
def pAdd31 : MutFunction Nat :=
  { name := "p_add31"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.bind "s") (eAdd (eVar "a") (eVar "b"))
        (eSeq (.call "p_range31" [eVar "s"]) (eVar "s")) }

/-- Pure 31-bit single-`Field` saturating subtraction `a - b`. -/
def pSub31 : MutFunction Nat :=
  { name := "p_sub31"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.tuple [.bind "lt", .bind "diff"])
        (.hint ty2 (.tuple [eVar "a", eVar "b"]) "prim.sub31")
        (eSeq (.call "p_range31" [eVar "diff"])
          (.matchValue (eVar "lt")
            [ (.literal 0, eSeq (eAssertEq "p_sub31_ge" (eVar "a") (eAdd (eVar "b") (eVar "diff")))
                (eVar "diff")),
              (.literal 1, eSeq (eAssertEq "p_sub31_lt" (eVar "b")
                (eAdd (eAdd (eVar "a") (eLit 1)) (eVar "diff"))) (eLit 0)) ])) }

/-- Pure 31-bit single-`Field` strict `<` comparison returning `1` iff `a < b`. -/
def pBlt31 : MutFunction Nat :=
  { name := "p_blt31"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.tuple [.bind "lt", .bind "diff"])
        (.hint ty2 (.tuple [eVar "a", eVar "b"]) "prim.blt31")
        (eSeq (.call "p_range31" [eVar "diff"])
          (.matchValue (eVar "lt")
            [ (.literal 0, eSeq (eAssertEq "p_blt31_ge" (eVar "a") (eAdd (eVar "b") (eVar "diff")))
                (eLit 0)),
              (.literal 1, eSeq (eAssertEq "p_blt31_lt" (eVar "b")
                (eAdd (eAdd (eVar "a") (eLit 1)) (eVar "diff"))) (eLit 1)) ])) }

/-- Pure 31-bit single-`Field` `≤` comparison returning `1` iff `a ≤ b`. -/
def pBle31 : MutFunction Nat :=
  { name := "p_ble31"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.bind "gt") (.call "p_blt31" [eVar "b", eVar "a"])
        (eSub (eLit 1) (eVar "gt")) }

/-- Pure helper splitting a single `Field` `x < 2^63` into `(lo < 2^32, hi < 2^31)`. -/
def pU64OfField : MutFunction Nat :=
  { name := "p_u64_of_field"
    params := [("x", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "lo", .bind "hi"])
        (.hint ty2 (eVar "x") "prim.u64_of_field")
        (eSeq (.call "p_range32" [eVar "lo"])
          (eSeq (.call "p_range31" [eVar "hi"])
            (eSeq (eAssertEq "p_u64_of_field" (eVar "x")
                (eAdd (eVar "lo") (eMul (eLit 4294967296) (eVar "hi"))))
              (.tuple [eVar "lo", eVar "hi"])))) }

/-- Pure helper packing `(lo, hi)` into a single `Field` `< 2^63` (checking `hi < 2^31`). -/
def pFieldOfU64 : MutFunction Nat :=
  { name := "p_field_of_u64"
    params := [("lo", .field), ("hi", .field)]
    result := .field
    isMutable := false
    body :=
      eSeq (.call "p_range31" [eVar "hi"])
        (eAdd (eVar "lo") (eMul (eLit 4294967296) (eVar "hi"))) }

/-! ### Group B: Core 64-Bit `(lo, hi)` Primitives -/

/-- Pure 64-bit addition with carry-out: returns `(r_lo, r_hi, carry)` where
`a + b = r + carry * 2^64` and `carry ∈ {0, 1}`. Fast-paths 32-bit operands
(`a_hi == 0 ∧ b_hi == 0`) with a single `p_range32`. -/
def pU64AddC : MutFunction Nat :=
  { name := "p_u64_add_c"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty3
    isMutable := false
    body :=
      .matchValue (.tuple [eVar "a_hi", eVar "b_hi"])
        [ (.tuple [.literal 0, .literal 0],
            .letValue (.tuple [.bind "r_lo", .bind "c_lo", .wildcard, .wildcard])
              (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"]) "prim.u64_add_c")
              (eSeq (.call "p_range32" [eVar "r_lo"])
                (eSeq (eAssertEq "p_add_c_lo_bool" (eMul (eVar "c_lo") (eVar "c_lo")) (eVar "c_lo"))
                  (eSeq (eAssertEq "p_add_c_lo" (eAdd (eVar "a_lo") (eVar "b_lo"))
                      (eAdd (eVar "r_lo") (eMul (eLit 4294967296) (eVar "c_lo"))))
                    (.tuple [eVar "r_lo", eVar "c_lo", eLit 0]))))),
          (.wildcard,
            .letValue (.tuple [.bind "r_lo", .bind "c_lo", .bind "r_hi", .bind "c_hi"])
              (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"]) "prim.u64_add_c")
              (eSeq (.call "p_range32" [eVar "r_lo"])
                (eSeq (.call "p_range32" [eVar "r_hi"])
                  (eSeq (eAssertEq "p_add_c_lo_bool" (eMul (eVar "c_lo") (eVar "c_lo")) (eVar "c_lo"))
                    (eSeq (eAssertEq "p_add_c_hi_bool" (eMul (eVar "c_hi") (eVar "c_hi")) (eVar "c_hi"))
                      (eSeq (eAssertEq "p_add_c_lo" (eAdd (eVar "a_lo") (eVar "b_lo"))
                          (eAdd (eVar "r_lo") (eMul (eLit 4294967296) (eVar "c_lo"))))
                        (eSeq (eAssertEq "p_add_c_hi"
                            (eAdd (eAdd (eVar "a_hi") (eVar "b_hi")) (eVar "c_lo"))
                            (eAdd (eVar "r_hi") (eMul (eLit 4294967296) (eVar "c_hi"))))
                          (.tuple [eVar "r_lo", eVar "r_hi", eVar "c_hi"])))))))) ] }

/-- Pure 64-bit `Nat` addition checking `a + b < 2^64`. -/
def pAdd : MutFunction Nat :=
  { name := "p_add"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "r_lo", .bind "r_hi", .bind "carry"])
        (.call "p_u64_add_c" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (eSeq (eAssertEq "p_add_ovf" (eVar "carry") (eLit 0))
          (.tuple [eVar "r_lo", eVar "r_hi"])) }

/-- Pure 64-bit subtraction with borrow-out: returns `(r_lo, r_hi, borrow)` where
`borrow = 0 ∧ r = a - b` when `b ≤ a`, and `borrow = 1 ∧ r = 2^64 + a - b` when `a < b`.
Fast-paths 32-bit operands (`a_hi == 0 ∧ b_hi == 0`) with a single `p_range32`. -/
def pU64SubB : MutFunction Nat :=
  { name := "p_u64_sub_b"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty3
    isMutable := false
    body :=
      .matchValue (.tuple [eVar "a_hi", eVar "b_hi"])
        [ (.tuple [.literal 0, .literal 0],
            .letValue (.tuple [.bind "r_lo", .bind "br0", .wildcard, .wildcard])
              (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"]) "prim.u64_sub_b")
              (eSeq (.call "p_range32" [eVar "r_lo"])
                (eSeq (eAssertEq "p_sub_br0_bool" (eMul (eVar "br0") (eVar "br0")) (eVar "br0"))
                  (eSeq (eAssertEq "p_sub_b_lo"
                      (eAdd (eVar "a_lo") (eMul (eLit 4294967296) (eVar "br0")))
                      (eAdd (eVar "b_lo") (eVar "r_lo")))
                    (.tuple [eVar "r_lo", eMul (eVar "br0") (eLit 4294967295), eVar "br0"]))))),
          (.wildcard,
            .letValue (.tuple [.bind "r_lo", .bind "br0", .bind "r_hi", .bind "br1"])
              (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"]) "prim.u64_sub_b")
              (eSeq (.call "p_range32" [eVar "r_lo"])
                (eSeq (.call "p_range32" [eVar "r_hi"])
                  (eSeq (eAssertEq "p_sub_br0_bool" (eMul (eVar "br0") (eVar "br0")) (eVar "br0"))
                    (eSeq (eAssertEq "p_sub_br1_bool" (eMul (eVar "br1") (eVar "br1")) (eVar "br1"))
                      (eSeq (eAssertEq "p_sub_b_lo"
                          (eAdd (eVar "a_lo") (eMul (eLit 4294967296) (eVar "br0")))
                          (eAdd (eVar "b_lo") (eVar "r_lo")))
                        (eSeq (eAssertEq "p_sub_b_hi"
                            (eAdd (eVar "a_hi") (eMul (eLit 4294967296) (eVar "br1")))
                            (eAdd (eAdd (eVar "b_hi") (eVar "br0")) (eVar "r_hi")))
                          (.tuple [eVar "r_lo", eVar "r_hi", eVar "br1"])))))))) ] }

/-- Pure 64-bit saturating `Nat` subtraction. -/
def pSub : MutFunction Nat :=
  { name := "p_sub"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "r_lo", .bind "r_hi", .bind "borrow"])
        (.call "p_u64_sub_b" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (.matchValue (eVar "borrow")
          [ (.literal 0, .tuple [eVar "r_lo", eVar "r_hi"]),
            (.literal 1, .tuple [eLit 0, eLit 0]) ]) }

/-- Pure 64-bit 4×16-bit schoolbook multiplication returning `(r_lo, r_hi, ovf)` where
`r_lo + 2^32 * r_hi = (a * b) % 2^64` and `ovf = 0 ↔ a * b < 2^64`.
Fast-paths 32×32 multiplication (`a_hi == 0 ∧ b_hi == 0`) with 2 `p_split16` calls and 4 muls.
Every intermediate arithmetic sum is strictly below `2^63`. -/
def pU64MulW : MutFunction Nat :=
  { name := "p_u64_mul_w"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty3
    isMutable := false
    body :=
      .matchValue (.tuple [eVar "a_hi", eVar "b_hi"])
        [ (.tuple [.literal 0, .literal 0],
            .letValue (.tuple [.bind "a0", .bind "a1"]) (.call "p_split16" [eVar "a_lo"])
              (.letValue (.tuple [.bind "b0", .bind "b1"]) (.call "p_split16" [eVar "b_lo"])
                (.letValue (.tuple [.bind "r_lo", .bind "k1", .wildcard, .wildcard])
                  (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
                    "prim.u64_mul_w")
                  (eSeq (.call "p_range32" [eVar "r_lo"])
                    (eSeq (.call "p_range31" [eVar "k1"])
                      (.letValue (.bind "d0") (eMul (eVar "a0") (eVar "b0"))
                        (.letValue (.bind "d1")
                          (eAdd (eMul (eVar "a0") (eVar "b1")) (eMul (eVar "a1") (eVar "b0")))
                          (.letValue (.bind "d2") (eMul (eVar "a1") (eVar "b1"))
                            (eSeq (eAssertEq "p_mul_c0"
                                (eAdd (eVar "d0") (eMul (eLit 65536) (eVar "d1")))
                                (eAdd (eVar "r_lo") (eMul (eLit 4294967296) (eVar "k1"))))
                              (.tuple [eVar "r_lo", eAdd (eVar "k1") (eVar "d2"), eLit 0])))))))))),
          (.wildcard,
            .letValue (.tuple [.bind "a0", .bind "a1"]) (.call "p_split16" [eVar "a_lo"])
              (.letValue (.tuple [.bind "a2", .bind "a3"]) (.call "p_split16" [eVar "a_hi"])
                (.letValue (.tuple [.bind "b0", .bind "b1"]) (.call "p_split16" [eVar "b_lo"])
                  (.letValue (.tuple [.bind "b2", .bind "b3"]) (.call "p_split16" [eVar "b_hi"])
                    (.letValue (.tuple [.bind "r_lo", .bind "k1", .bind "r_hi", .bind "k2"])
                      (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
                        "prim.u64_mul_w")
                      (eSeq (.call "p_range32" [eVar "r_lo"])
                        (eSeq (.call "p_range31" [eVar "k1"])
                          (eSeq (.call "p_range32" [eVar "r_hi"])
                            (eSeq (.call "p_range31" [eVar "k2"])
                              (.letValue (.bind "d0") (eMul (eVar "a0") (eVar "b0"))
                                (.letValue (.bind "d1")
                                  (eAdd (eMul (eVar "a0") (eVar "b1")) (eMul (eVar "a1") (eVar "b0")))
                                  (.letValue (.bind "d2")
                                    (eAdd (eAdd (eMul (eVar "a0") (eVar "b2"))
                                                (eMul (eVar "a1") (eVar "b1")))
                                          (eMul (eVar "a2") (eVar "b0")))
                                    (.letValue (.bind "d3")
                                      (eAdd (eAdd (eAdd (eMul (eVar "a0") (eVar "b3"))
                                                        (eMul (eVar "a1") (eVar "b2")))
                                                  (eMul (eVar "a2") (eVar "b1")))
                                            (eMul (eVar "a3") (eVar "b0")))
                                      (eSeq (eAssertEq "p_mul_c0"
                                          (eAdd (eVar "d0") (eMul (eLit 65536) (eVar "d1")))
                                          (eAdd (eVar "r_lo") (eMul (eLit 4294967296) (eVar "k1"))))
                                        (eSeq (eAssertEq "p_mul_c1"
                                            (eAdd (eAdd (eVar "k1") (eVar "d2"))
                                                  (eMul (eLit 65536) (eVar "d3")))
                                            (eAdd (eVar "r_hi") (eMul (eLit 4294967296) (eVar "k2"))))
                                          (.letValue (.bind "d4")
                                            (eAdd (eAdd (eMul (eVar "a1") (eVar "b3"))
                                                        (eMul (eVar "a2") (eVar "b2")))
                                                  (eMul (eVar "a3") (eVar "b1")))
                                            (.letValue (.bind "d5")
                                              (eAdd (eMul (eVar "a2") (eVar "b3"))
                                                    (eMul (eVar "a3") (eVar "b2")))
                                              (.letValue (.bind "d6") (eMul (eVar "a3") (eVar "b3"))
                                                (.matchValue
                                                  (eAdd (eAdd (eAdd (eVar "k2") (eVar "d4")) (eVar "d5"))
                                                        (eVar "d6"))
                                                  [ (.literal 0, .tuple [eVar "r_lo", eVar "r_hi", eLit 0]),
                                                    (.wildcard, .tuple [eVar "r_lo", eVar "r_hi", eLit 1])
                                                  ]))))))))))))))))))) ] }

/-- Pure 64-bit `Nat` multiplication checking `a * b < 2^64`. -/
def pMul : MutFunction Nat :=
  { name := "p_mul"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "r_lo", .bind "r_hi", .bind "ovf"])
        (.call "p_u64_mul_w" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (eSeq (eAssertEq "p_mul_ovf" (eVar "ovf") (eLit 0))
          (.tuple [eVar "r_lo", eVar "r_hi"])) }

/-- Pure 64-bit saturating predecessor `a - 1` (0 hints, 0 tables). -/
def pPred : MutFunction Nat :=
  { name := "p_pred"
    params := [("a_lo", .field), ("a_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .matchValue (eVar "a_lo")
        [ (.literal 0,
            .matchValue (eVar "a_hi")
              [ (.literal 0, .tuple [eLit 0, eLit 0]),
                (.wildcard, .tuple [eLit 4294967295, eSub (eVar "a_hi") (eLit 1)]) ]),
          (.wildcard, .tuple [eSub (eVar "a_lo") (eLit 1), eVar "a_hi"]) ] }

/-- Pure 64-bit equality test returning `1` iff `a = b`, `0` otherwise (0 hints, 0 tables). -/
def pBeq : MutFunction Nat :=
  { name := "p_beq"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := .field
    isMutable := false
    body :=
      .matchValue (eSub (eVar "a_lo") (eVar "b_lo"))
        [ (.literal 0,
            .matchValue (eSub (eVar "a_hi") (eVar "b_hi"))
              [ (.literal 0, eLit 1),
                (.wildcard, eLit 0) ]),
          (.wildcard, eLit 0) ] }

/-- Pure 64-bit `<` comparison returning `1` iff `a < b`, `0` otherwise. -/
def pBlt : MutFunction Nat :=
  { name := "p_blt"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .wildcard, .bind "borrow"])
        (.call "p_u64_sub_b" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (eVar "borrow") }

/-- Pure 64-bit `≤` comparison returning `1` iff `a ≤ b`, `0` otherwise. -/
def pBle : MutFunction Nat :=
  { name := "p_ble"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .wildcard, .bind "gt"])
        (.call "p_u64_sub_b" [eVar "b_lo", eVar "b_hi", eVar "a_lo", eVar "a_hi"])
        (eSub (eLit 1) (eVar "gt")) }

/-- Pure 64-bit Euclidean division and remainder (`a / 0 = 0`, `a % 0 = a`). -/
def pU64DivMod : MutFunction Nat :=
  { name := "p_u64_divmod"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty4
    isMutable := false
    body :=
      .letValue (.bind "is_zero") (.call "p_beq" [eVar "b_lo", eVar "b_hi", eLit 0, eLit 0])
        (.matchValue (eVar "is_zero")
          [ (.literal 1, .tuple [eLit 0, eLit 0, eVar "a_lo", eVar "a_hi"]),
            (.wildcard,
              .letValue (.tuple [.bind "q_lo", .bind "q_hi", .bind "r_lo", .bind "r_hi"])
                (.hint ty4 (.tuple [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
                  "prim.u64_divmod")
                (eSeq (.call "p_range32" [eVar "q_lo"])
                  (eSeq (.call "p_range32" [eVar "q_hi"])
                    (eSeq (.call "p_range32" [eVar "r_lo"])
                      (eSeq (.call "p_range32" [eVar "r_hi"])
                        (.letValue (.bind "lt")
                          (.call "p_blt" [eVar "r_lo", eVar "r_hi", eVar "b_lo", eVar "b_hi"])
                          (eSeq (eAssertEq "p_divmod_r_lt" (eVar "lt") (eLit 1))
                            (.letValue (.tuple [.bind "p_lo", .bind "p_hi", .bind "ovf"])
                              (.call "p_u64_mul_w"
                                [eVar "q_lo", eVar "q_hi", eVar "b_lo", eVar "b_hi"])
                              (eSeq (eAssertEq "p_divmod_mul_ovf" (eVar "ovf") (eLit 0))
                                (.letValue (.tuple [.bind "s_lo", .bind "s_hi", .bind "c"])
                                  (.call "p_u64_add_c"
                                    [eVar "p_lo", eVar "p_hi", eVar "r_lo", eVar "r_hi"])
                                  (eSeq (eAssertEq "p_divmod_add_c" (eVar "c") (eLit 0))
                                    (eSeq (eAssertEq "p_divmod_lo" (eVar "s_lo") (eVar "a_lo"))
                                      (eSeq (eAssertEq "p_divmod_hi" (eVar "s_hi") (eVar "a_hi"))
                                        (.tuple [eVar "q_lo", eVar "q_hi",
                                                 eVar "r_lo", eVar "r_hi"])))))))))))))) ]) }

/-- Pure 64-bit Euclidean division (`a / 0 = 0`). -/
def pDiv : MutFunction Nat :=
  { name := "p_div"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "q_lo", .bind "q_hi", .wildcard, .wildcard])
        (.call "p_u64_divmod" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (.tuple [eVar "q_lo", eVar "q_hi"]) }

/-- Pure 64-bit Euclidean remainder (`a % 0 = a`). -/
def pMod : MutFunction Nat :=
  { name := "p_mod"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .wildcard, .bind "r_lo", .bind "r_hi"])
        (.call "p_u64_divmod" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (.tuple [eVar "r_lo", eVar "r_hi"]) }

/-- Pure 8-bit bitwise `(and, or, xor)` via a single direct `u8_bitops` table lookup (0 hints). -/
def pU8Bitops : MutFunction Nat :=
  { name := "p_u8_bitops"
    params := [("a", .field), ("b", .field)]
    result := ty3
    isMutable := false
    body := .call "u8_bitops" [eVar "a", eVar "b"] }

/-- Pure 32-bit bitwise `(and, or, xor)` via four direct `u8_bitops` table lookups (0 sub-calls). -/
def pU32Bitops : MutFunction Nat :=
  { name := "p_u32_bitops"
    params := [("a", .field), ("b", .field)]
    result := ty3
    isMutable := false
    body :=
      .letValue (.tuple [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                         .bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty8 (.tuple [eVar "a", eVar "b"]) "prim.u32_bitops")
        (.letValue (.tuple [.bind "and0", .bind "or0", .bind "xor0"])
          (.call "u8_bitops" [eVar "a0", eVar "b0"])
          (.letValue (.tuple [.bind "and1", .bind "or1", .bind "xor1"])
            (.call "u8_bitops" [eVar "a1", eVar "b1"])
            (.letValue (.tuple [.bind "and2", .bind "or2", .bind "xor2"])
              (.call "u8_bitops" [eVar "a2", eVar "b2"])
              (.letValue (.tuple [.bind "and3", .bind "or3", .bind "xor3"])
                (.call "u8_bitops" [eVar "a3", eVar "b3"])
                (eSeq (eAssertEq "p_u32_bitops_a" (eVar "a")
                    (eAdd (eAdd (eAdd (eVar "a0") (eMul (eLit 256) (eVar "a1")))
                                (eMul (eLit 65536) (eVar "a2")))
                          (eMul (eLit 16777216) (eVar "a3"))))
                  (eSeq (eAssertEq "p_u32_bitops_b" (eVar "b")
                      (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                  (eMul (eLit 65536) (eVar "b2")))
                            (eMul (eLit 16777216) (eVar "b3"))))
                    (.tuple
                      [ eAdd (eAdd (eAdd (eVar "and0") (eMul (eLit 256) (eVar "and1")))
                                   (eMul (eLit 65536) (eVar "and2")))
                             (eMul (eLit 16777216) (eVar "and3")),
                        eAdd (eAdd (eAdd (eVar "or0") (eMul (eLit 256) (eVar "or1")))
                                   (eMul (eLit 65536) (eVar "or2")))
                             (eMul (eLit 16777216) (eVar "or3")),
                        eAdd (eAdd (eAdd (eVar "xor0") (eMul (eLit 256) (eVar "xor1")))
                                   (eMul (eLit 65536) (eVar "xor2")))
                             (eMul (eLit 16777216) (eVar "xor3")) ]))))))) }

/-- Pure fast 32-bit bitwise AND (`a &&& b` returning a single `Field`), skipping lookups when
either operand is zero and using four direct `u8_bitops` lookups otherwise. -/
def pLand32 : MutFunction Nat :=
  { name := "p_land32"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .matchValue (eVar "a")
        [ (.literal 0, eLit 0),
          (.wildcard,
            .matchValue (eVar "b")
              [ (.literal 0, eLit 0),
                (.wildcard,
                  .letValue (.tuple [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                                     .bind "b0", .bind "b1", .bind "b2", .bind "b3"])
                    (.hint ty8 (.tuple [eVar "a", eVar "b"]) "prim.u32_bitops")
                    (.letValue (.tuple [.bind "r0", .wildcard, .wildcard])
                      (.call "u8_bitops" [eVar "a0", eVar "b0"])
                      (.letValue (.tuple [.bind "r1", .wildcard, .wildcard])
                        (.call "u8_bitops" [eVar "a1", eVar "b1"])
                        (.letValue (.tuple [.bind "r2", .wildcard, .wildcard])
                          (.call "u8_bitops" [eVar "a2", eVar "b2"])
                          (.letValue (.tuple [.bind "r3", .wildcard, .wildcard])
                            (.call "u8_bitops" [eVar "a3", eVar "b3"])
                            (eSeq (eAssertEq "p_land32_a" (eVar "a")
                                (eAdd (eAdd (eAdd (eVar "a0") (eMul (eLit 256) (eVar "a1")))
                                            (eMul (eLit 65536) (eVar "a2")))
                                      (eMul (eLit 16777216) (eVar "a3"))))
                              (eSeq (eAssertEq "p_land32_b" (eVar "b")
                                  (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                              (eMul (eLit 65536) (eVar "b2")))
                                        (eMul (eLit 16777216) (eVar "b3"))))
                                (eAdd (eAdd (eAdd (eVar "r0") (eMul (eLit 256) (eVar "r1")))
                                            (eMul (eLit 65536) (eVar "r2")))
                                      (eMul (eLit 16777216) (eVar "r3")))))))))) ]) ] }

/-- Pure fast 32-bit bitwise OR (`a ||| b` returning a single `Field`), skipping lookups when
either operand is zero and using four direct `u8_bitops` lookups otherwise. -/
def pLor32 : MutFunction Nat :=
  { name := "p_lor32"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .matchValue (eVar "a")
        [ (.literal 0, eVar "b"),
          (.wildcard,
            .matchValue (eVar "b")
              [ (.literal 0, eVar "a"),
                (.wildcard,
                  .letValue (.tuple [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                                     .bind "b0", .bind "b1", .bind "b2", .bind "b3"])
                    (.hint ty8 (.tuple [eVar "a", eVar "b"]) "prim.u32_bitops")
                    (.letValue (.tuple [.wildcard, .bind "r0", .wildcard])
                      (.call "u8_bitops" [eVar "a0", eVar "b0"])
                      (.letValue (.tuple [.wildcard, .bind "r1", .wildcard])
                        (.call "u8_bitops" [eVar "a1", eVar "b1"])
                        (.letValue (.tuple [.wildcard, .bind "r2", .wildcard])
                          (.call "u8_bitops" [eVar "a2", eVar "b2"])
                          (.letValue (.tuple [.wildcard, .bind "r3", .wildcard])
                            (.call "u8_bitops" [eVar "a3", eVar "b3"])
                            (eSeq (eAssertEq "p_lor32_a" (eVar "a")
                                (eAdd (eAdd (eAdd (eVar "a0") (eMul (eLit 256) (eVar "a1")))
                                            (eMul (eLit 65536) (eVar "a2")))
                                      (eMul (eLit 16777216) (eVar "a3"))))
                              (eSeq (eAssertEq "p_lor32_b" (eVar "b")
                                  (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                              (eMul (eLit 65536) (eVar "b2")))
                                        (eMul (eLit 16777216) (eVar "b3"))))
                                (eAdd (eAdd (eAdd (eVar "r0") (eMul (eLit 256) (eVar "r1")))
                                            (eMul (eLit 65536) (eVar "r2")))
                                      (eMul (eLit 16777216) (eVar "r3")))))))))) ]) ] }

/-- Pure fast 32-bit bitwise XOR (`a ^^^ b` returning a single `Field`), skipping lookups when
either operand is zero and using four direct `u8_bitops` lookups otherwise. -/
def pXor32 : MutFunction Nat :=
  { name := "p_xor32"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    body :=
      .matchValue (eVar "a")
        [ (.literal 0, eVar "b"),
          (.wildcard,
            .matchValue (eVar "b")
              [ (.literal 0, eVar "a"),
                (.wildcard,
                  .letValue (.tuple [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                                     .bind "b0", .bind "b1", .bind "b2", .bind "b3"])
                    (.hint ty8 (.tuple [eVar "a", eVar "b"]) "prim.u32_bitops")
                    (.letValue (.tuple [.wildcard, .wildcard, .bind "r0"])
                      (.call "u8_bitops" [eVar "a0", eVar "b0"])
                      (.letValue (.tuple [.wildcard, .wildcard, .bind "r1"])
                        (.call "u8_bitops" [eVar "a1", eVar "b1"])
                        (.letValue (.tuple [.wildcard, .wildcard, .bind "r2"])
                          (.call "u8_bitops" [eVar "a2", eVar "b2"])
                          (.letValue (.tuple [.wildcard, .wildcard, .bind "r3"])
                            (.call "u8_bitops" [eVar "a3", eVar "b3"])
                            (eSeq (eAssertEq "p_xor32_a" (eVar "a")
                                (eAdd (eAdd (eAdd (eVar "a0") (eMul (eLit 256) (eVar "a1")))
                                            (eMul (eLit 65536) (eVar "a2")))
                                      (eMul (eLit 16777216) (eVar "a3"))))
                              (eSeq (eAssertEq "p_xor32_b" (eVar "b")
                                  (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                              (eMul (eLit 65536) (eVar "b2")))
                                        (eMul (eLit 16777216) (eVar "b3"))))
                                (eAdd (eAdd (eAdd (eVar "r0") (eMul (eLit 256) (eVar "r1")))
                                            (eMul (eLit 65536) (eVar "r2")))
                                      (eMul (eLit 16777216) (eVar "r3")))))))))) ]) ] }

/-- Pure 64-bit bitwise AND (`a &&& b`), skipping the high-limb call when `a_hi == 0 ∨ b_hi == 0`. -/
def pLand : MutFunction Nat :=
  { name := "p_land"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.bind "r_lo") (.call "p_land32" [eVar "a_lo", eVar "b_lo"])
        (.letValue (.bind "r_hi")
          (.matchValue (eVar "a_hi")
            [ (.literal 0, eLit 0),
              (.wildcard,
                .matchValue (eVar "b_hi")
                  [ (.literal 0, eLit 0),
                    (.wildcard, .call "p_land32" [eVar "a_hi", eVar "b_hi"]) ]) ])
          (.tuple [eVar "r_lo", eVar "r_hi"])) }

/-- Pure 64-bit bitwise OR (`a ||| b`), skipping the high-limb call when `a_hi == 0 ∨ b_hi == 0`. -/
def pLor : MutFunction Nat :=
  { name := "p_lor"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.bind "r_lo") (.call "p_lor32" [eVar "a_lo", eVar "b_lo"])
        (.letValue (.bind "r_hi")
          (.matchValue (eVar "a_hi")
            [ (.literal 0, eVar "b_hi"),
              (.wildcard,
                .matchValue (eVar "b_hi")
                  [ (.literal 0, eVar "a_hi"),
                    (.wildcard, .call "p_lor32" [eVar "a_hi", eVar "b_hi"]) ]) ])
          (.tuple [eVar "r_lo", eVar "r_hi"])) }

/-- Pure 64-bit bitwise XOR (`a ^^^ b`), skipping the high-limb call when `a_hi == 0 ∨ b_hi == 0`. -/
def pXor : MutFunction Nat :=
  { name := "p_xor"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.bind "r_lo") (.call "p_xor32" [eVar "a_lo", eVar "b_lo"])
        (.letValue (.bind "r_hi")
          (.matchValue (eVar "a_hi")
            [ (.literal 0, eVar "b_hi"),
              (.wildcard,
                .matchValue (eVar "b_hi")
                  [ (.literal 0, eVar "a_hi"),
                    (.wildcard, .call "p_xor32" [eVar "a_hi", eVar "b_hi"]) ]) ])
          (.tuple [eVar "r_lo", eVar "r_hi"])) }

/-- Pure 64-bit power of two `2^k` for `k < 64` using one `pow2_u32` lookup. -/
def pU64Pow2 : MutFunction Nat :=
  { name := "p_u64_pow2"
    params := [("k", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.bind "hi_half") (.hint .field (eVar "k") "prim.u64_pow2")
        (.matchValue (eVar "hi_half")
          [ (.literal 0, .tuple [.call "pow2_u32" [eVar "k"], eLit 0]),
            (.literal 1, .tuple [eLit 0, .call "pow2_u32" [eSub (eVar "k") (eLit 32)]]) ]) }

/-- Pure direct 64-bit right shift `a / 2^k` for `k < 64` (NO `p_u64_divmod`), with O(1)
fast paths for `k = 0`, `k = 16`, `k = 32`, and `a_hi = 0`. -/
def pU64ShrK : MutFunction Nat :=
  { name := "p_u64_shr_k"
    params := [("a_lo", .field), ("a_hi", .field), ("k", .field)]
    result := ty2
    isMutable := false
    body :=
      .matchValue (eVar "k")
        [ (.literal 0, .tuple [eVar "a_lo", eVar "a_hi"]),
          (.literal 16,
            .letValue (.tuple [.wildcard, .bind "q0"]) (.call "p_split16" [eVar "a_lo"])
              (.matchValue (eVar "a_hi")
                [ (.literal 0, .tuple [eVar "q0", eLit 0]),
                  (.wildcard,
                    .letValue (.tuple [.bind "r1", .bind "q1"]) (.call "p_split16" [eVar "a_hi"])
                      (.tuple [eAdd (eVar "q0") (eMul (eLit 65536) (eVar "r1")), eVar "q1"])) ])),
          (.literal 32, .tuple [eVar "a_hi", eLit 0]),
          (.wildcard,
            .letValue (.tuple [.bind "hi_half", .bind "q0", .bind "r0", .bind "q1", .bind "r1"])
              (.hint ty5 (.tuple [eVar "a_lo", eVar "a_hi", eVar "k"]) "prim.u64_shr_k")
              (.matchValue (eVar "hi_half")
                [ (.literal 0,
                    .letValue (.bind "p") (.call "pow2_u32" [eVar "k"])
                      (eSeq (.call "p_range32" [eVar "r0"])
                        (eSeq (.call "p_range32" [eSub (eSub (eVar "p") (eLit 1)) (eVar "r0")])
                          (eSeq (.call "p_range32" [eVar "q0"])
                            (eSeq (eAssertEq "p_shr_k_lo" (eVar "a_lo")
                                (eAdd (eVar "r0") (eMul (eVar "q0") (eVar "p"))))
                              (.matchValue (eVar "a_hi")
                                [ (.literal 0, .tuple [eVar "q0", eLit 0]),
                                  (.wildcard,
                                    .letValue (.bind "p_comp")
                                      (.call "pow2_u32" [eSub (eLit 32) (eVar "k")])
                                      (eSeq (.call "p_range32" [eVar "r1"])
                                        (eSeq (.call "p_range32" [eSub (eSub (eVar "p") (eLit 1)) (eVar "r1")])
                                          (eSeq (.call "p_range32" [eVar "q1"])
                                            (eSeq (eAssertEq "p_shr_k_hi" (eVar "a_hi")
                                                (eAdd (eVar "r1") (eMul (eVar "q1") (eVar "p"))))
                                              (.tuple [eAdd (eVar "q0") (eMul (eVar "r1") (eVar "p_comp")),
                                                       eVar "q1"])))))) ])))))),
                  (.literal 1,
                    .letValue (.bind "p") (.call "pow2_u32" [eSub (eVar "k") (eLit 32)])
                      (.matchValue (eVar "a_hi")
                        [ (.literal 0, .tuple [eLit 0, eLit 0]),
                          (.wildcard,
                            eSeq (.call "p_range32" [eVar "r1"])
                              (eSeq (.call "p_range32" [eSub (eSub (eVar "p") (eLit 1)) (eVar "r1")])
                                (eSeq (.call "p_range32" [eVar "q1"])
                                  (eSeq (eAssertEq "p_shr_k_hi2" (eVar "a_hi")
                                      (eAdd (eVar "r1") (eMul (eVar "q1") (eVar "p"))))
                                    (.tuple [eVar "q1", eLit 0]))))) ])) ])) ] }

/-- Pure direct 64-bit left shift returning `(r_lo, r_hi, ovf)` for `k < 64` where
`r = (a * 2^k) % 2^64` and `ovf = 0 ↔ a * 2^k < 2^64` (NO 64-bit multiplication), with O(1)
fast paths for `k = 0`, `k = 16`, `k = 32`, and `a_hi = 0`. -/
def pU64ShlK : MutFunction Nat :=
  { name := "p_u64_shl_k"
    params := [("a_lo", .field), ("a_hi", .field), ("k", .field)]
    result := ty3
    isMutable := false
    body :=
      .matchValue (eVar "k")
        [ (.literal 0, .tuple [eVar "a_lo", eVar "a_hi", eLit 0]),
          (.literal 16,
            .letValue (.tuple [.bind "lo_keep", .bind "lo_carry"]) (.call "p_split16" [eVar "a_lo"])
              (.letValue (.bind "r_lo") (eMul (eVar "lo_keep") (eLit 65536))
                (.matchValue (eVar "a_hi")
                  [ (.literal 0, .tuple [eVar "r_lo", eVar "lo_carry", eLit 0]),
                    (.wildcard,
                      .letValue (.tuple [.bind "hi_keep", .bind "hi_ovf"]) (.call "p_split16" [eVar "a_hi"])
                        (.letValue (.bind "r_hi") (eAdd (eVar "lo_carry") (eMul (eVar "hi_keep") (eLit 65536)))
                          (.matchValue (eVar "hi_ovf")
                            [ (.literal 0, .tuple [eVar "r_lo", eVar "r_hi", eLit 0]),
                              (.wildcard, .tuple [eVar "r_lo", eVar "r_hi", eLit 1]) ]))) ]))),
          (.literal 32,
            .matchValue (eVar "a_hi")
              [ (.literal 0, .tuple [eLit 0, eVar "a_lo", eLit 0]),
                (.wildcard, .tuple [eLit 0, eVar "a_lo", eLit 1]) ]),
          (.wildcard,
            .letValue (.tuple [.bind "hi_half", .bind "lo_keep", .bind "lo_carry",
                               .bind "hi_keep", .bind "hi_ovf"])
              (.hint ty5 (.tuple [eVar "a_lo", eVar "a_hi", eVar "k"]) "prim.u64_shl_k")
              (.matchValue (eVar "hi_half")
                [ (.literal 0,
                    .letValue (.bind "p") (.call "pow2_u32" [eVar "k"])
                      (.letValue (.bind "p_comp") (.call "pow2_u32" [eSub (eLit 32) (eVar "k")])
                        (eSeq (.call "p_range32" [eVar "lo_keep"])
                          (eSeq (.call "p_range32" [eSub (eSub (eVar "p_comp") (eLit 1)) (eVar "lo_keep")])
                            (eSeq (.call "p_range32" [eVar "lo_carry"])
                              (eSeq (eAssertEq "p_shl_k_lo" (eVar "a_lo")
                                  (eAdd (eVar "lo_keep") (eMul (eVar "lo_carry") (eVar "p_comp"))))
                                (.letValue (.bind "r_lo") (eMul (eVar "lo_keep") (eVar "p"))
                                  (.matchValue (eVar "a_hi")
                                    [ (.literal 0, .tuple [eVar "r_lo", eVar "lo_carry", eLit 0]),
                                      (.wildcard,
                                        eSeq (.call "p_range32" [eVar "hi_keep"])
                                          (eSeq (.call "p_range32" [eSub (eSub (eVar "p_comp") (eLit 1)) (eVar "hi_keep")])
                                            (eSeq (.call "p_range32" [eVar "hi_ovf"])
                                              (eSeq (eAssertEq "p_shl_k_hi" (eVar "a_hi")
                                                  (eAdd (eVar "hi_keep") (eMul (eVar "hi_ovf") (eVar "p_comp"))))
                                                (.letValue (.bind "r_hi")
                                                  (eAdd (eVar "lo_carry") (eMul (eVar "hi_keep") (eVar "p")))
                                                  (.matchValue (eVar "hi_ovf")
                                                    [ (.literal 0, .tuple [eVar "r_lo", eVar "r_hi", eLit 0]),
                                                      (.wildcard, .tuple [eVar "r_lo", eVar "r_hi", eLit 1]) ])))))) ])))))))),
                  (.literal 1,
                    .letValue (.bind "p") (.call "pow2_u32" [eSub (eVar "k") (eLit 32)])
                      (.letValue (.bind "p_comp") (.call "pow2_u32" [eSub (eLit 64) (eVar "k")])
                        (eSeq (.call "p_range32" [eVar "lo_keep"])
                          (eSeq (.call "p_range32" [eSub (eSub (eVar "p_comp") (eLit 1)) (eVar "lo_keep")])
                            (eSeq (.call "p_range32" [eVar "lo_carry"])
                              (eSeq (eAssertEq "p_shl_k_lo2" (eVar "a_lo")
                                  (eAdd (eVar "lo_keep") (eMul (eVar "lo_carry") (eVar "p_comp"))))
                                (.letValue (.bind "r_hi") (eMul (eVar "lo_keep") (eVar "p"))
                                  (.matchValue (eAdd (eVar "lo_carry") (eVar "a_hi"))
                                    [ (.literal 0, .tuple [eLit 0, eVar "r_hi", eLit 0]),
                                      (.wildcard, .tuple [eLit 0, eVar "r_hi", eLit 1]) ])))))))) ])) ] }

/-- Pure 64-bit `Nat` right shift `a / 2^b` (`0` when `b ≥ 64`) via direct `p_u64_shr_k`
(NO `p_blt`, NO `p_u64_divmod`). -/
def pShr : MutFunction Nat :=
  { name := "p_shr"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .matchValue (eVar "b_hi")
        [ (.literal 0,
            .letValue (.bind "ge64") (.hint .field (eVar "b_lo") "prim.u32_ge64")
              (.matchValue (eVar "ge64")
                [ (.literal 0, .call "p_u64_shr_k" [eVar "a_lo", eVar "a_hi", eVar "b_lo"]),
                  (.literal 1,
                    eSeq (.call "p_range32" [eSub (eVar "b_lo") (eLit 64)])
                      (.tuple [eLit 0, eLit 0])) ])),
          (.wildcard, .tuple [eLit 0, eLit 0]) ] }

/-- Pure 64-bit `Nat` left shift `a * 2^b`, trapping on overflow (`≥ 2^64`), via direct
`p_u64_shl_k` (NO `p_blt`, NO `p_mul`). -/
def pShl : MutFunction Nat :=
  { name := "p_shl"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .matchValue (.tuple [eVar "a_lo", eVar "a_hi"])
        [ (.tuple [.literal 0, .literal 0], .tuple [eLit 0, eLit 0]),
          (.wildcard,
            eSeq (eAssertEq "p_shl_b_hi" (eVar "b_hi") (eLit 0))
              (.letValue (.tuple [.bind "r_lo", .bind "r_hi", .bind "ovf"])
                (.call "p_u64_shl_k" [eVar "a_lo", eVar "a_hi", eVar "b_lo"])
                (eSeq (eAssertEq "p_shl_ovf" (eVar "ovf") (eLit 0))
                  (.tuple [eVar "r_lo", eVar "r_hi"])))) ] }

/-! ### Group C: Stage-W1 Word Masking, Width-Checking, and Wrapping Helpers -/

/-- Pure mask to 8 bits: returns `(lo % 256, 0)` via two `u8_pair_range` lookups
(reusing hint channel `"prim.range32"`). -/
def pMask8 : MutFunction Nat :=
  { name := "p_mask8"
    params := [("lo", .field), ("hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "lo") "prim.range32")
        (eSeq (.call "u8_pair_range" [eVar "b0", eVar "b1"])
          (eSeq (.call "u8_pair_range" [eVar "b2", eVar "b3"])
            (eSeq (eAssertEq "p_mask8" (eVar "lo")
                (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                            (eMul (eLit 65536) (eVar "b2")))
                      (eMul (eLit 16777216) (eVar "b3"))))
              (.tuple [eVar "b0", eLit 0])))) }

/-- Pure mask to 16 bits: returns `(lo % 65536, 0)`. -/
def pMask16 : MutFunction Nat :=
  { name := "p_mask16"
    params := [("lo", .field), ("hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "lo16", .wildcard]) (.call "p_split16" [eVar "lo"])
        (.tuple [eVar "lo16", eLit 0]) }

/-- Pure mask to 32 bits: returns `(lo, 0)`. -/
def pMask32 : MutFunction Nat :=
  { name := "p_mask32"
    params := [("lo", .field), ("hi", .field)]
    result := ty2
    isMutable := false
    body := .tuple [eVar "lo", eLit 0] }

/-- Pure range check verifying `hi == 0 ∧ lo < 2^8`. -/
def pCheckW8 : MutFunction Nat :=
  { name := "p_check_w8"
    params := [("lo", .field), ("hi", .field)]
    result := .tuple []
    isMutable := false
    body :=
      eSeq (eAssertEq "p_check_w8_hi" (eVar "hi") (eLit 0))
        (.call "u8_range" [eVar "lo"]) }

/-- Pure range check verifying `hi == 0 ∧ lo < 2^16`. -/
def pCheckW16 : MutFunction Nat :=
  { name := "p_check_w16"
    params := [("lo", .field), ("hi", .field)]
    result := .tuple []
    isMutable := false
    body :=
      eSeq (eAssertEq "p_check_w16_hi" (eVar "hi") (eLit 0))
        (.call "p_range16" [eVar "lo"]) }

/-- Pure range check verifying `hi == 0 ∧ lo < 2^32`. -/
def pCheckW32 : MutFunction Nat :=
  { name := "p_check_w32"
    params := [("lo", .field), ("hi", .field)]
    result := .tuple []
    isMutable := false
    body :=
      eSeq (eAssertEq "p_check_w32_hi" (eVar "hi") (eLit 0))
        (.call "p_range32" [eVar "lo"]) }

/-- Pure wrapping 64-bit addition `(a + b) % 2^64`. -/
def pU64AddWrap : MutFunction Nat :=
  { name := "p_u64_add_wrap"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "r_lo", .bind "r_hi", .wildcard])
        (.call "p_u64_add_c" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (.tuple [eVar "r_lo", eVar "r_hi"]) }

/-- Pure wrapping 64-bit subtraction `(2^64 - b + a) % 2^64`. -/
def pU64SubWrap : MutFunction Nat :=
  { name := "p_u64_sub_wrap"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "r_lo", .bind "r_hi", .wildcard])
        (.call "p_u64_sub_b" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (.tuple [eVar "r_lo", eVar "r_hi"]) }

/-- Pure wrapping 64-bit multiplication `(a * b) % 2^64`. -/
def pU64MulWrap : MutFunction Nat :=
  { name := "p_u64_mul_wrap"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "r_lo", .bind "r_hi", .wildcard])
        (.call "p_u64_mul_w" [eVar "a_lo", eVar "a_hi", eVar "b_lo", eVar "b_hi"])
        (.tuple [eVar "r_lo", eVar "r_hi"]) }

/-- Pure wrapping left shift `(a <<< (b % bits)) % 2^64`, where `mask = bits - 1 ∈ {7, 15, 31, 63}`.
Uses a single `u8_bitops` lookup when `b_lo < 256` and delegates to direct `p_u64_shl_k`
(NO 64-bit multiplication). -/
def pU64ShlWrap : MutFunction Nat :=
  { name := "p_u64_shl_wrap"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field), ("mask", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "b_lo") "prim.range32")
        (.letValue (.bind "k")
          (.matchValue (.tuple [eVar "b1", eVar "b2", eVar "b3"])
            [ (.tuple [.literal 0, .literal 0, .literal 0],
                .letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                  (.call "u8_bitops" [eVar "b_lo", eVar "mask"])
                  (eVar "k0")),
              (.wildcard,
                eSeq (.call "u8_pair_range" [eVar "b1", eVar "b2"])
                  (eSeq (.call "u8_range" [eVar "b3"])
                    (.letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                      (.call "u8_bitops" [eVar "b0", eVar "mask"])
                      (eSeq (eAssertEq "p_shl_wrap_mask" (eVar "b_lo")
                          (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                      (eMul (eLit 65536) (eVar "b2")))
                                (eMul (eLit 16777216) (eVar "b3"))))
                        (eVar "k0"))))) ])
          (.letValue (.tuple [.bind "r_lo", .bind "r_hi", .wildcard])
            (.call "p_u64_shl_k" [eVar "a_lo", eVar "a_hi", eVar "k"])
            (.tuple [eVar "r_lo", eVar "r_hi"]))) }

/-- Pure wrapping right shift `a >>> (b % bits)`, where `mask = bits - 1 ∈ {7, 15, 31, 63}`.
Uses a single `u8_bitops` lookup when `b_lo < 256` and delegates to direct `p_u64_shr_k`
(NO `p_u64_divmod`). -/
def pU64ShrWrap : MutFunction Nat :=
  { name := "p_u64_shr_wrap"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field), ("mask", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "b_lo") "prim.range32")
        (.letValue (.bind "k")
          (.matchValue (.tuple [eVar "b1", eVar "b2", eVar "b3"])
            [ (.tuple [.literal 0, .literal 0, .literal 0],
                .letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                  (.call "u8_bitops" [eVar "b_lo", eVar "mask"])
                  (eVar "k0")),
              (.wildcard,
                eSeq (.call "u8_pair_range" [eVar "b1", eVar "b2"])
                  (eSeq (.call "u8_range" [eVar "b3"])
                    (.letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                      (.call "u8_bitops" [eVar "b0", eVar "mask"])
                      (eSeq (eAssertEq "p_shr_wrap_mask" (eVar "b_lo")
                          (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                      (eMul (eLit 65536) (eVar "b2")))
                                (eMul (eLit 16777216) (eVar "b3"))))
                        (eVar "k0"))))) ])
          (.call "p_u64_shr_k" [eVar "a_lo", eVar "a_hi", eVar "k"])) }

/-- Pure 32-bit division & remainder by 2: returns `(x / 2, x % 2)` for `x < 2^32`,
reusing `"prim.u64_shr_k"` and `p_range32` (2 `u8_pair_range` lookups, 0 `u8_bitops`). -/
def pDivMod2U32 : MutFunction Nat :=
  { name := "p_divmod2_u32"
    params := [("x", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .bind "q", .bind "r", .wildcard, .wildcard])
        (.hint ty5 (.tuple [eVar "x", eLit 0, eLit 1]) "prim.u64_shr_k")
        (eSeq (eAssertEq "p_divmod2_u32_r_bool" (eMul (eVar "r") (eVar "r")) (eVar "r"))
          (eSeq (.call "p_range32" [eVar "q"])
            (eSeq (eAssertEq "p_divmod2_u32_eq" (eVar "x")
                (eAdd (eVar "r") (eMul (eLit 2) (eVar "q"))))
              (.tuple [eVar "q", eVar "r"])))) }

/-- Pure 32-bit division & remainder by 4: returns `(x / 4, x % 4)` for `x < 2^32`,
reusing `"prim.u64_shr_k"` and `p_range32` (2 `u8_pair_range` lookups, 0 `u8_bitops`). -/
def pDivMod4U32 : MutFunction Nat :=
  { name := "p_divmod4_u32"
    params := [("x", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .bind "q", .bind "r", .wildcard, .wildcard])
        (.hint ty5 (.tuple [eVar "x", eLit 0, eLit 2]) "prim.u64_shr_k")
        (eSeq (.matchValue (eVar "r")
            [ (.literal 0, .tuple []),
              (.literal 1, .tuple []),
              (.literal 2, .tuple []),
              (.literal 3, .tuple []) ])
          (eSeq (.call "p_range32" [eVar "q"])
            (eSeq (eAssertEq "p_divmod4_u32_eq" (eVar "x")
                (eAdd (eVar "r") (eMul (eLit 4) (eVar "q"))))
              (.tuple [eVar "q", eVar "r"])))) }

/-- Pure 16-bit division & remainder by 2: returns `(x / 2, x % 2)` for `x < 2^16`,
reusing `"prim.u64_shr_k"` and `p_range16` (1 `u8_pair_range` lookup). -/
def pDivMod2U16 : MutFunction Nat :=
  { name := "p_divmod2_u16"
    params := [("x", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .bind "q", .bind "r", .wildcard, .wildcard])
        (.hint ty5 (.tuple [eVar "x", eLit 0, eLit 1]) "prim.u64_shr_k")
        (eSeq (eAssertEq "p_divmod2_u16_r_bool" (eMul (eVar "r") (eVar "r")) (eVar "r"))
          (eSeq (.call "p_range16" [eVar "q"])
            (eSeq (eAssertEq "p_divmod2_u16_eq" (eVar "x")
                (eAdd (eVar "r") (eMul (eLit 2) (eVar "q"))))
              (.tuple [eVar "q", eVar "r"])))) }

/-- Pure 16-bit division & remainder by 4: returns `(x / 4, x % 4)` for `x < 2^16`,
reusing `"prim.u64_shr_k"` and `p_range16` (1 `u8_pair_range` lookup). -/
def pDivMod4U16 : MutFunction Nat :=
  { name := "p_divmod4_u16"
    params := [("x", .field)]
    result := ty2
    isMutable := false
    body :=
      .letValue (.tuple [.wildcard, .bind "q", .bind "r", .wildcard, .wildcard])
        (.hint ty5 (.tuple [eVar "x", eLit 0, eLit 2]) "prim.u64_shr_k")
        (eSeq (.matchValue (eVar "r")
            [ (.literal 0, .tuple []),
              (.literal 1, .tuple []),
              (.literal 2, .tuple []),
              (.literal 3, .tuple []) ])
          (eSeq (.call "p_range16" [eVar "q"])
            (eSeq (eAssertEq "p_divmod4_u16_eq" (eVar "x")
                (eAdd (eVar "r") (eMul (eLit 4) (eVar "q"))))
              (.tuple [eVar "q", eVar "r"])))) }

/-- Pure 32-bit low-byte mask `x &&& mask` for `x < 2^32` and `mask < 256`,
reusing `"prim.range32"` with a 1-lookup fast path when `x < 256` and 3 lookups otherwise. -/
def pMaskU8U32 : MutFunction Nat :=
  { name := "p_mask_u8_u32"
    params := [("x", .field), ("mask", .field)]
    result := .field
    isMutable := false
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (eVar "x") "prim.range32")
        (.matchValue (.tuple [eVar "b1", eVar "b2", eVar "b3"])
          [ (.tuple [.literal 0, .literal 0, .literal 0],
              .letValue (.tuple [.bind "r0", .wildcard, .wildcard])
                (.call "u8_bitops" [eVar "x", eVar "mask"])
                (eVar "r0")),
            (.wildcard,
              eSeq (.call "u8_pair_range" [eVar "b1", eVar "b2"])
                (eSeq (.call "u8_range" [eVar "b3"])
                  (.letValue (.tuple [.bind "r0", .wildcard, .wildcard])
                    (.call "u8_bitops" [eVar "b0", eVar "mask"])
                    (eSeq (eAssertEq "p_mask_u8_u32" (eVar "x")
                        (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                                    (eMul (eLit 65536) (eVar "b2")))
                              (eMul (eLit 16777216) (eVar "b3"))))
                      (eVar "r0"))))) ]) }

/-- All 52 pure primitive helper functions (the 47 core helpers + constant-shift/mask
helpers `p_divmod2_u32`, `p_divmod4_u32`, `p_divmod2_u16`, `p_divmod4_u16`, `p_mask_u8_u32`). -/
def primFunctions : List (MutFunction Nat) :=
  [ range16, pSplit16, range31, range32, pAdd31, pSub31, pBlt31, pBle31,
    pU64OfField, pFieldOfU64,
    pU64AddC, pAdd, pU64SubB, pSub, pU64MulW, pMul, pPred, pBeq, pBlt, pBle,
    pU64DivMod, pDiv, pMod, pU8Bitops, pU32Bitops, pLand32, pLor32, pXor32,
    pLand, pLor, pXor,
    pU64Pow2, pU64ShrK, pU64ShlK, pShr, pShl,
    pMask8, pMask16, pMask32, pCheckW8, pCheckW16, pCheckW32,
    pU64AddWrap, pU64SubWrap, pU64MulWrap, pU64ShlWrap, pU64ShrWrap,
    pDivMod2U32, pDivMod4U32, pDivMod2U16, pDivMod4U16, pMaskU8U32 ]

/-- Standalone `MutProgram Nat` containing only the primitive tables, maps, and pure helpers,
with global `noMemoize := true`. -/
def primProgram : MutProgram Nat :=
  { functions := primFunctions
    enums := []
    tables := primTables
    maps := primMaps
    noMemoize := true }

theorem primFunctions_allPure :
    ∀ f ∈ primFunctions, f.isMutable = false := by
  intro f hf
  simp only [primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> rfl

theorem primProgram_noMemoize : primProgram.noMemoize = true := rfl

/-! ## `HasPrims` World Predicate -/

/-- Predicate asserting that `prog` contains all `PrimSpec` precommitted tables, maps,
and all 47 pure primitive helpers (without functions shadowing the maps). -/
structure HasPrims {F : Type} [NatCast F] (prog : MutProgram F) : Prop where
  u8InTable : prog.findTable? "u8_range_in" = some (mapTable Nat.cast u8RangeInTable)
  u8OutTable : prog.findTable? "u8_range_out" = some (mapTable Nat.cast u8RangeOutTable)
  u7InTable : prog.findTable? "u7_range_in" = some (mapTable Nat.cast u7RangeInTable)
  u7OutTable : prog.findTable? "u7_range_out" = some (mapTable Nat.cast u7RangeOutTable)
  u8PairInTable : prog.findTable? "u8_pair_in" = some (mapTable Nat.cast u8PairInTable)
  u8PairUnitOutTable : prog.findTable? "u8_pair_unit_out" = some (mapTable Nat.cast u8PairUnitOutTable)
  u8BitopsOutTable : prog.findTable? "u8_bitops_out" = some (mapTable Nat.cast u8BitopsOutTable)
  pow2InTable : prog.findTable? "pow2_u32_in" = some (mapTable Nat.cast pow2U32InTable)
  pow2OutTable : prog.findTable? "pow2_u32_out" = some (mapTable Nat.cast pow2U32OutTable)
  u8Map : prog.findMap? "u8_range" = some u8RangeMap
  u7Map : prog.findMap? "u7_range" = some u7RangeMap
  u8PairRangeMap : prog.findMap? "u8_pair_range" = some u8PairRangeMap
  u8BitopsMap : prog.findMap? "u8_bitops" = some u8BitopsMap
  pow2Map : prog.findMap? "pow2_u32" = some pow2U32Map
  u8NotFn : prog.findFunction? "u8_range" = none
  u7NotFn : prog.findFunction? "u7_range" = none
  u8PairRangeNotFn : prog.findFunction? "u8_pair_range" = none
  u8BitopsNotFn : prog.findFunction? "u8_bitops" = none
  pow2NotFn : prog.findFunction? "pow2_u32" = none
  hasFn : ∀ func ∈ primFunctions, prog.findFunction? func.name = some (func.map Nat.cast)

theorem HasPrims.of_primProgram (F : Type) [NatCast F] :
    HasPrims (primProgram.toField F) where
  u8InTable := rfl
  u8OutTable := rfl
  u7InTable := rfl
  u7OutTable := rfl
  u8PairInTable := rfl
  u8PairUnitOutTable := rfl
  u8BitopsOutTable := rfl
  pow2InTable := rfl
  pow2OutTable := rfl
  u8Map := rfl
  u7Map := rfl
  u8PairRangeMap := rfl
  u8BitopsMap := rfl
  pow2Map := rfl
  u8NotFn := rfl
  u7NotFn := rfl
  u8PairRangeNotFn := rfl
  u8BitopsNotFn := rfl
  pow2NotFn := rfl
  hasFn := by
    intro func hfunc
    simp only [primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfunc
    rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem findDuplicate_none_nodup {names seen : List String}
    (h : findDuplicate names seen = none) :
    names.Nodup ∧ ∀ x ∈ names, x ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [findDuplicate] at h
    split at h
    · cases h
    · rename_i hnot
      obtain ⟨hnd, habs⟩ := ih h
      refine ⟨List.nodup_cons.mpr ⟨fun hx => habs x hx (by simp), hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hnot
      · intro hseen
        exact habs y hy (by simp [hseen])

private theorem find?_eq_some_of_mem_nodup {α : Type} {key : α → String} {l : List α} {x : α}
    (hnd : (l.map key).Nodup) (hmem : x ∈ l) :
    l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · have hne : key a ≠ key x := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map.mpr ⟨x, hmem, rfl⟩
      simp [List.find?, beq_false_of_ne hne, ih hnd.2 hmem]

private theorem find?_eq_none_of_not_mem_map {α : Type} {key : α → String} {l : List α}
    {name : String} (hnot : name ∉ l.map key) :
    l.find? (fun y => key y == name) = none := by
  rw [List.find?_eq_none]
  intro y hy
  simp only [beq_iff_eq]
  intro heq
  exact hnot (List.mem_map.mpr ⟨y, hy, heq⟩)

/-- Any typechecked `MutProgram F` containing the mapped `primTables`, `primMaps`, and
`primFunctions` automatically satisfies `HasPrims`. -/
theorem HasPrims.of_typecheck {F : Type} [NatCast F] [DecidableEq F] {prog : MutProgram F}
    (htc : typecheck prog = .ok ())
    (htables : ∀ t ∈ primTables, mapTable Nat.cast t ∈ prog.tables)
    (hmaps : ∀ m ∈ primMaps, m ∈ prog.maps)
    (hfns : ∀ func ∈ primFunctions, func.map Nat.cast ∈ prog.functions) :
    HasPrims prog := by
  unfold typecheck at htc
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp htc
  cases hdup : findDuplicate (prog.functions.map (·.name) ++ prog.maps.map (·.name)) [] with
  | some _ => simp [hdup, bind, Except.bind] at rest
  | none =>
    simp only [hdup] at rest
    obtain ⟨_, htbls, _⟩ := Aiur.except_bind_ok.mp rest
    unfold checkTables at htbls
    cases htdup : findDuplicate (prog.tables.map (·.name)) [] with
    | some _ => simp [htdup, bind, Except.bind] at htbls
    | none =>
      have hfnMapNd : (prog.functions.map (·.name) ++ prog.maps.map (·.name)).Nodup :=
        (findDuplicate_none_nodup hdup).1
      rw [List.nodup_append] at hfnMapNd
      have htblNd : (prog.tables.map (·.name)).Nodup :=
        (findDuplicate_none_nodup htdup).1
      have hfnNotMap : ∀ name, name ∈ prog.maps.map (·.name) → prog.findFunction? name = none := by
        intro name hm
        unfold MutProgram.findFunction?
        apply find?_eq_none_of_not_mem_map (key := fun f : MutFunction F => f.name)
        intro hf
        exact hfnMapNd.2.2 name hf name hm rfl
      have htblOf : ∀ t ∈ primTables, prog.findTable? t.name = some (mapTable Nat.cast t) := by
        intro t ht
        unfold MutProgram.findTable?
        exact find?_eq_some_of_mem_nodup (key := fun x : MutTable F => x.name) htblNd
          (htables t ht)
      have hmapOf : ∀ m ∈ primMaps, prog.findMap? m.name = some m := by
        intro m hm
        unfold MutProgram.findMap?
        exact find?_eq_some_of_mem_nodup (key := fun x : MutMapDecl => x.name) hfnMapNd.2.1
          (hmaps m hm)
      refine
        { u8InTable := htblOf u8RangeInTable (by simp [primTables])
          u8OutTable := htblOf u8RangeOutTable (by simp [primTables])
          u7InTable := htblOf u7RangeInTable (by simp [primTables])
          u7OutTable := htblOf u7RangeOutTable (by simp [primTables])
          u8PairInTable := htblOf PrimSpec.u8PairInTable (by simp [primTables])
          u8PairUnitOutTable := htblOf PrimSpec.u8PairUnitOutTable (by simp [primTables])
          u8BitopsOutTable := htblOf PrimSpec.u8BitopsOutTable (by simp [primTables])
          pow2InTable := htblOf pow2U32InTable (by simp [primTables])
          pow2OutTable := htblOf pow2U32OutTable (by simp [primTables])
          u8Map := hmapOf u8RangeMap (by simp [primMaps])
          u7Map := hmapOf u7RangeMap (by simp [primMaps])
          u8PairRangeMap := hmapOf PrimSpec.u8PairRangeMap (by simp [primMaps])
          u8BitopsMap := hmapOf PrimSpec.u8BitopsMap (by simp [primMaps])
          pow2Map := hmapOf pow2U32Map (by simp [primMaps])
          u8NotFn := hfnNotMap "u8_range"
            (List.mem_map.mpr ⟨u8RangeMap, hmaps u8RangeMap (by simp [primMaps]), rfl⟩)
          u7NotFn := hfnNotMap "u7_range"
            (List.mem_map.mpr ⟨u7RangeMap, hmaps u7RangeMap (by simp [primMaps]), rfl⟩)
          u8PairRangeNotFn := hfnNotMap "u8_pair_range"
            (List.mem_map.mpr ⟨PrimSpec.u8PairRangeMap, hmaps PrimSpec.u8PairRangeMap (by simp [primMaps]), rfl⟩)
          u8BitopsNotFn := hfnNotMap "u8_bitops"
            (List.mem_map.mpr ⟨PrimSpec.u8BitopsMap, hmaps PrimSpec.u8BitopsMap (by simp [primMaps]), rfl⟩)
          pow2NotFn := hfnNotMap "pow2_u32"
            (List.mem_map.mpr ⟨pow2U32Map, hmaps pow2U32Map (by simp [primMaps]), rfl⟩)
          hasFn := fun func hfunc => by
            unfold MutProgram.findFunction?
            have hmem := hfns func hfunc
            have h := find?_eq_some_of_mem_nodup (key := fun f : MutFunction F => f.name) hfnMapNd.1 hmem
            simpa [MutFunction.map] using h }

/-! ## Symbolic Table Checking & Typechecking of `primProgram` -/

private theorem forIn_unit_eq_ok {ε α : Type} (l : List α) (f : α → Except ε Unit)
    (hall : ∀ x ∈ l, f x = .ok ()) :
    (forIn l PUnit.unit (fun x _ => do let _ ← f x; pure (ForInStep.yield PUnit.unit)) :
      Except ε PUnit) = .ok PUnit.unit := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : f a = .ok () := hall a List.mem_cons_self
    simp only [List.forIn_cons, ha, bind, Except.bind, pure, Except.pure]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem a hx))

private theorem mem_fst_of_mem_zipIdx_aux {α : Type} (l : List α) (n : Nat) (p : α × Nat)
    (h : p ∈ l.zipIdx n) : p.1 ∈ l := by
  induction l generalizing n with
  | nil => simp [List.zipIdx] at h
  | cons a rest ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih (n + 1) h)

private theorem mutConstant_map_id {α : Type} (c : MutConstant α) : c.map id = c := by
  cases c with
  | field _ => simp [MutConstant.map]
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple xs =>
    simp only [MutConstant.map, MutValue.tuple.injEq]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x _
    exact mutConstant_map_id x
  | construct _ _ xs =>
    simp only [MutConstant.map, MutValue.construct.injEq, true_and]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x _
    exact mutConstant_map_id x
termination_by sizeOf c

private theorem mutPattern_map_id {α : Type} (pat : MutPattern α) : pat.map id = pat := by
  cases pat with
  | literal _ | wildcard | bind _ => simp [MutPattern.map]
  | tuple ps =>
    simp only [MutPattern.map, MutPattern.tuple.injEq]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun q _ => mutPattern_map_id q
  | construct _ _ ps =>
    simp only [MutPattern.map, MutPattern.construct.injEq, true_and]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun q _ => mutPattern_map_id q
termination_by sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

private theorem mutExpr_map_id {α : Type} (e : MutExpr α) : e.map id = e := by
  cases e with
  | literal _ | var _ => simp [MutExpr.map]
  | tuple xs | construct _ _ xs | call _ xs =>
    simp only [MutExpr.map]
    congr 1
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fun x _ => mutExpr_map_id x
  | project v _ | store v | load v | alloc v | read v | sliceLen v | neg v | hint _ v _ =>
    simp [MutExpr.map, mutExpr_map_id v]
  | write l r | allocSlice l r | sliceRead l r | binary _ l r | assertEq _ l r
  | ptrEq l r | mutPtrEq l r =>
    simp [MutExpr.map, mutExpr_map_id l, mutExpr_map_id r]
  | sliceWrite a b c | sliceSub a b c =>
    simp [MutExpr.map, mutExpr_map_id a, mutExpr_map_id b, mutExpr_map_id c]
  | letValue p v b =>
    simp [MutExpr.map, mutPattern_map_id p, mutExpr_map_id v, mutExpr_map_id b]
  | matchValue s arms =>
    simp only [MutExpr.map, MutExpr.matchValue.injEq]
    refine ⟨mutExpr_map_id s, ?_⟩
    conv_rhs => rw [← List.map_id arms]
    exact List.map_congr_left fun arm _ => by
      rcases arm with ⟨p, body⟩
      simp [mutPattern_map_id p, mutExpr_map_id body]
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem primProgram_map_id : primProgram.map id = primProgram := by
  unfold MutProgram.map
  have hfns : primProgram.functions.map (MutFunction.map id) = primProgram.functions := by
    conv_rhs => rw [← List.map_id primProgram.functions]
    exact List.map_congr_left fun func _ => by simp [MutFunction.map, mutExpr_map_id]
  have htbls :
      (primProgram.tables.map fun table => { table with rows := table.rows.map (MutConstant.map id) }) =
      primProgram.tables := by
    conv_rhs => rw [← List.map_id primProgram.tables]
    exact List.map_congr_left fun tbl _ => by
      have hrows : tbl.rows.map (MutConstant.map id) = tbl.rows := by
        conv_rhs => rw [← List.map_id tbl.rows]
        exact List.map_congr_left fun c _ => mutConstant_map_id c
      simp [hrows]
  simp [hfns, htbls]

private theorem rangeInRows_map_nodup {F : Type} [NatCast F] (sc : SmallCast F)
    {n : Nat} (hn : n ≤ castBound) :
    ((rangeInRows n).map (MutConstant.map (Nat.cast : Nat → F))).Nodup := by
  unfold rangeInRows
  rw [List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  simp only [Function.comp_def, MutConstant.map, List.map_cons, List.map_nil,
    MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
  exact sc.inj (lt_of_lt_of_le hi hn) (lt_of_lt_of_le hj hn) heq

private theorem mem_u8Pairs {a b : Nat} : (a, b) ∈ u8Pairs ↔ a < 256 ∧ b < 256 := by
  simp [u8Pairs]

private theorem u8Pairs_nodup : u8Pairs.Nodup := by
  unfold u8Pairs
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ => List.nodup_range.map_on (fun _ _ _ _ h => by simpa using h), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
  exact hab (Prod.mk.inj h).1.symm

private theorem u8PairInRows_map_nodup {F : Type} [NatCast F] (sc : SmallCast F) :
    (u8PairInRows.map (MutConstant.map (Nat.cast : Nat → F))).Nodup := by
  unfold u8PairInRows
  rw [List.map_map]
  refine List.Nodup.map_on ?_ u8Pairs_nodup
  rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
  rw [mem_u8Pairs] at h1 h2
  simp only [Function.comp_def, MutConstant.map, List.map_cons, List.map_nil,
    MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
  have ha : a1 = a2 := sc.inj (by unfold castBound; omega) (by unfold castBound; omega) heq.1
  have hb : b1 = b2 := sc.inj (by unfold castBound; omega) (by unfold castBound; omega) heq.2
  rw [ha, hb]

private theorem rangeInRows_nat_nodup (n : Nat) : (rangeInRows n).Nodup := by
  unfold rangeInRows
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i _ j _ heq
  simp only [MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
  exact heq

private theorem u8PairInRows_nat_nodup : u8PairInRows.Nodup := by
  unfold u8PairInRows
  refine List.Nodup.map_on ?_ u8Pairs_nodup
  rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
  simp only [MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
  rw [heq.1, heq.2]

private theorem checkTable_of_rows {α : Type} (prog : MutProgram α) (tbl : MutTable α)
    (hnames : (tbl.rowType.checkNames prog.enums).mapError MutCheckError.invalidDeclarations = .ok ())
    (hpf : requirePointerFree prog.enums s!"table '{tbl.name}'" tbl.rowType = .ok ())
    (hrows : ∀ row ∈ tbl.rows, row.type = tbl.rowType ∧ row.wellFormed prog.enums = true) :
    checkTable prog tbl = .ok () := by
  have hzip : ∀ entry ∈ tbl.rows.zipIdx, checkTableRow prog tbl entry = .ok () := by
    intro entry hentry
    rcases entry with ⟨row, idx⟩
    obtain ⟨hty, hwf⟩ := hrows row (mem_fst_of_mem_zipIdx_aux _ 0 (row, idx) hentry)
    simp [checkTableRow, hty, hwf]
  unfold checkTable
  simp only [hnames, hpf]
  rw [forIn_unit_eq_ok tbl.rows.zipIdx (checkTableRow prog tbl) hzip]
  rfl

private theorem checkMap_general {α : Type} [DecidableEq α] (prog : MutProgram α)
    (m : MutMapDecl) (inTbl outTbl : MutTable α)
    (hfindIn : prog.findTable? m.input = some inTbl)
    (hfindOut : prog.findTable? m.output = some outTbl)
    (hparamCheck : ∀ p ∈ m.params,
      (p.2.checkNames prog.enums).mapError MutCheckError.invalidDeclarations = .ok ())
    (hresCheck : (m.result.checkNames prog.enums).mapError MutCheckError.invalidDeclarations = .ok ())
    (hpfIn : requirePointerFree prog.enums s!"map '{m.name}' inputs"
      (.tuple (m.params.map Prod.snd)) = .ok ())
    (hpfOut : requirePointerFree prog.enums s!"map '{m.name}' result" m.result = .ok ())
    (hdup : findDuplicate (m.params.map Prod.fst) [] = none)
    (hinTy : inTbl.rowType = .tuple (m.params.map Prod.snd))
    (houtTy : outTbl.rowType = m.result)
    (hlen : inTbl.rows.length = outTbl.rows.length)
    (hnd : inTbl.rows.Nodup) :
    checkMap prog m = .ok () := by
  unfold checkMap
  have hfor := forIn_unit_eq_ok m.params
    (fun p => (p.2.checkNames prog.enums).mapError MutCheckError.invalidDeclarations) hparamCheck
  rw [hfor]
  simp only [hresCheck, hpfIn, hpfOut, hdup, hfindIn, hfindOut, hinTy, houtTy,
    requireType, hlen, hnd, bne_self_eq_false, Bool.false_eq_true, decide_true, Bool.not_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]

private theorem checkTables_primProgram_map {α : Type} [DecidableEq α] (f : Nat → α)
    (hnd256 : ((rangeInRows 256).map (MutConstant.map f)).Nodup)
    (hnd128 : ((rangeInRows 128).map (MutConstant.map f)).Nodup)
    (hndPair : (u8PairInRows.map (MutConstant.map f)).Nodup)
    (hnd32 : ((rangeInRows 32).map (MutConstant.map f)).Nodup) :
    checkTables (primProgram.map f) = .ok () := by
  have hdup : findDuplicate ((primProgram.map f).tables.map (·.name)) [] = none := by
    simp [primProgram, MutProgram.map, primTables, u8RangeInTable, u8RangeOutTable,
      u7RangeInTable, u7RangeOutTable, u8PairInTable, u8PairUnitOutTable, u8BitopsOutTable,
      pow2U32InTable, pow2U32OutTable, findDuplicate]
  have htbls : ∀ t ∈ (primProgram.map f).tables, checkTable (primProgram.map f) t = .ok () := by
    intro t ht
    simp only [primProgram, MutProgram.map, primTables, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkTable_of_rows
      · simp [u8RangeInTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u8RangeInTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u8RangeInTable, rangeInRows, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨_, ⟨i, _, rfl⟩, rfl⟩
        simp [u8RangeInTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [u8RangeOutTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u8RangeOutTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u8RangeOutTable, rangeOutRows, List.mem_map, List.mem_replicate] at hrow
        rcases hrow with ⟨_, ⟨_, rfl⟩, rfl⟩
        simp [u8RangeOutTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [u7RangeInTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u7RangeInTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u7RangeInTable, rangeInRows, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨_, ⟨i, _, rfl⟩, rfl⟩
        simp [u7RangeInTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [u7RangeOutTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u7RangeOutTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u7RangeOutTable, rangeOutRows, List.mem_map, List.mem_replicate] at hrow
        rcases hrow with ⟨_, ⟨_, rfl⟩, rfl⟩
        simp [u7RangeOutTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [u8PairInTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u8PairInTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u8PairInTable, u8PairInRows, List.mem_map] at hrow
        rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩
        simp [u8PairInTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [u8PairUnitOutTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u8PairUnitOutTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u8PairUnitOutTable, u8PairUnitOutRows, List.mem_map] at hrow
        rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩
        simp [u8PairUnitOutTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [u8BitopsOutTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [u8BitopsOutTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [u8BitopsOutTable, u8BitopsOutRows, List.mem_map] at hrow
        rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩
        simp [u8BitopsOutTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [pow2U32InTable, MutTy.checkNames, Except.mapError, bind, Except.bind, pure, Except.pure]
      · simp [pow2U32InTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [pow2U32InTable, rangeInRows, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨_, ⟨i, _, rfl⟩, rfl⟩
        simp [pow2U32InTable, MutConstant.map, MutValue.type, MutValue.wellFormed]
    · apply checkTable_of_rows
      · simp [pow2U32OutTable, MutTy.checkNames, Except.mapError]
      · simp [pow2U32OutTable, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames,
          bind, Except.bind, pure, Except.pure]
      · intro row hrow
        simp only [pow2U32OutTable, pow2U32OutRows, List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨_, ⟨i, _, rfl⟩, rfl⟩
        simp [pow2U32OutTable, MutConstant.map, MutValue.type]
  have hcheckField : ∀ decls,
      (MutTy.field.checkNames decls).mapError MutCheckError.invalidDeclarations = .ok () := by
    intro decls; simp [MutTy.checkNames, Except.mapError]
  have hcheckTup0 : ∀ decls,
      ((MutTy.tuple []).checkNames decls).mapError MutCheckError.invalidDeclarations = .ok () := by
    intro decls
    simp [MutTy.checkNames, List.forIn_nil, Except.mapError, bind, Except.bind, pure, Except.pure]
  have hcheckTup3 : ∀ decls,
      ((MutTy.tuple [.field, .field, .field]).checkNames decls).mapError
        MutCheckError.invalidDeclarations = .ok () := by
    intro decls
    simp [MutTy.checkNames, List.forIn_cons, List.forIn_nil, Except.mapError,
      bind, Except.bind, pure, Except.pure]
  have hpfField : ∀ decls ctx, requirePointerFree decls ctx .field = .ok () := by
    intro decls ctx
    simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  have hpfTup0 : ∀ decls ctx, requirePointerFree decls ctx (.tuple []) = .ok () := by
    intro decls ctx
    simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  have hpfTup1 : ∀ decls ctx, requirePointerFree decls ctx (.tuple [.field]) = .ok () := by
    intro decls ctx
    simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  have hpfTup2 : ∀ decls ctx, requirePointerFree decls ctx (.tuple [.field, .field]) = .ok () := by
    intro decls ctx
    simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  have hpfTup3 : ∀ decls ctx,
      requirePointerFree decls ctx (.tuple [.field, .field, .field]) = .ok () := by
    intro decls ctx
    simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  have hlenRange : ∀ n, (rangeInRows n).length = (rangeOutRows n).length := by
    intro n; simp [rangeInRows, rangeOutRows]
  have hlenPairUnit : (mapTable f u8PairInTable).rows.length = (mapTable f u8PairUnitOutTable).rows.length := by
    simp only [mapTable, u8PairInTable, u8PairUnitOutTable,
      u8PairInRows, u8PairUnitOutRows, List.length_map]
  have hlenPairBit : (mapTable f u8PairInTable).rows.length = (mapTable f u8BitopsOutTable).rows.length := by
    simp only [mapTable, u8PairInTable, u8BitopsOutTable,
      u8PairInRows, u8BitopsOutRows, List.length_map]
  have hndPairTbl : (mapTable f u8PairInTable).rows.Nodup := by
    simpa only [mapTable, u8PairInTable] using hndPair
  have hmaps : ∀ m ∈ (primProgram.map f).maps, checkMap (primProgram.map f) m = .ok () := by
    intro m hm
    simp only [primProgram, MutProgram.map, primMaps, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact checkMap_general (primProgram.map f) u8RangeMap
        (mapTable f u8RangeInTable) (mapTable f u8RangeOutTable) rfl rfl
        (by intro p hp; simp [u8RangeMap] at hp; rcases hp with rfl; exact hcheckField _)
        (hcheckTup0 _) (hpfTup1 _ _) (hpfTup0 _ _) rfl rfl rfl
        (by simp only [mapTable, u8RangeInTable, u8RangeOutTable, List.length_map, hlenRange]) hnd256
    · exact checkMap_general (primProgram.map f) u7RangeMap
        (mapTable f u7RangeInTable) (mapTable f u7RangeOutTable) rfl rfl
        (by intro p hp; simp [u7RangeMap] at hp; rcases hp with rfl; exact hcheckField _)
        (hcheckTup0 _) (hpfTup1 _ _) (hpfTup0 _ _) rfl rfl rfl
        (by simp only [mapTable, u7RangeInTable, u7RangeOutTable, List.length_map, hlenRange]) hnd128
    · exact checkMap_general (primProgram.map f) u8PairRangeMap
        (mapTable f u8PairInTable) (mapTable f u8PairUnitOutTable) rfl rfl
        (by intro p hp; simp [u8PairRangeMap] at hp; rcases hp with rfl | rfl <;> exact hcheckField _)
        (hcheckTup0 _) (hpfTup2 _ _) (hpfTup0 _ _) rfl rfl rfl hlenPairUnit hndPairTbl
    · exact checkMap_general (primProgram.map f) u8BitopsMap
        (mapTable f u8PairInTable) (mapTable f u8BitopsOutTable) rfl rfl
        (by intro p hp; simp [u8BitopsMap] at hp; rcases hp with rfl | rfl <;> exact hcheckField _)
        (hcheckTup3 _) (hpfTup2 _ _) (hpfTup3 _ _) rfl rfl rfl hlenPairBit hndPairTbl
    · exact checkMap_general (primProgram.map f) pow2U32Map
        (mapTable f pow2U32InTable) (mapTable f pow2U32OutTable) rfl rfl
        (by intro p hp; simp [pow2U32Map] at hp; rcases hp with rfl; exact hcheckField _)
        (hcheckField _) (hpfTup1 _ _) (hpfField _ _) rfl rfl rfl
        (by simp only [mapTable, pow2U32InTable, pow2U32OutTable,
            rangeInRows, pow2U32OutRows, List.length_map]) hnd32
  have h1 := forIn_unit_eq_ok _ _ htbls
  have h2 := forIn_unit_eq_ok _ _ hmaps
  unfold checkTables
  simp only [hdup]
  rw [h1, h2]
  rfl

/-- `checkTables` succeeds symbolically on `primProgram.toField F` for every `SmallCast F`. -/
theorem primTables_check_toField {F : Type} [NatCast F] [DecidableEq F] (sc : SmallCast F) :
    checkTables (primProgram.toField F) = .ok () :=
  checkTables_primProgram_map (Nat.cast : Nat → F)
    (rangeInRows_map_nodup sc (by unfold castBound; omega))
    (rangeInRows_map_nodup sc (by unfold castBound; omega))
    (u8PairInRows_map_nodup sc)
    (rangeInRows_map_nodup sc (by unfold castBound; omega))

/-- `checkTables` succeeds symbolically on `primProgram : MutProgram Nat`. -/
theorem primTables_check : checkTables primProgram = .ok () := by
  rw [← primProgram_map_id]
  have hmapId : ∀ l : List (MutConstant Nat), l.map (MutConstant.map id) = l := fun l => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun c _ => mutConstant_map_id c
  exact checkTables_primProgram_map id
    (by rw [hmapId]; exact rangeInRows_nat_nodup 256)
    (by rw [hmapId]; exact rangeInRows_nat_nodup 128)
    (by rw [hmapId]; exact u8PairInRows_nat_nodup)
    (by rw [hmapId]; exact rangeInRows_nat_nodup 32)

private theorem checkTables_eq_of_eq {F : Type} [DecidableEq F]
    {p1 p2 : MutProgram F}
    (htbls : p1.tables = p2.tables) (hmaps : p1.maps = p2.maps)
    (htblEq : ∀ t ∈ p2.tables, checkTable p1 t = checkTable p2 t)
    (hmapEq : ∀ m ∈ p2.maps, checkMap p1 m = checkMap p2 m) :
    checkTables p1 = checkTables p2 := by
  have hforT : ∀ (ts : List (MutTable F)),
      (∀ t ∈ ts, checkTable p1 t = checkTable p2 t) →
      (forIn (m := Except MutCheckError) ts PUnit.unit fun table _ => do
        checkTable p1 table; pure (.yield ())) =
      (forIn (m := Except MutCheckError) ts PUnit.unit fun table _ => do
        checkTable p2 table; pure (.yield ())) := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.forIn_cons]
      rw [hts t List.mem_cons_self]
      cases checkTable p2 t with
      | error e => rfl
      | ok u => exact ih (fun x hx => hts x (List.mem_cons_of_mem t hx))
  have hforM : ∀ (ms : List MutMapDecl),
      (∀ m ∈ ms, checkMap p1 m = checkMap p2 m) →
      (for map in ms do checkMap p1 map) =
      (for map in ms do checkMap p2 map) := by
    intro ms hms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.forIn_cons]
      rw [hms m List.mem_cons_self]
      cases checkMap p2 m with
      | error e => rfl
      | ok u => exact ih (fun x hx => hms x (List.mem_cons_of_mem m hx))
  unfold checkTables
  rw [htbls, hmaps]
  cases findDuplicate (p2.tables.map (·.name)) [] with
  | some _ => rfl
  | none =>
    dsimp only
    congr 1
    · exact hforT p2.tables htblEq
    · funext _; exact hforM p2.maps hmapEq

/-- Any `MutProgram F` sharing `primProgram.toField F`'s tables and maps has the exact same
`checkTables` result regardless of `prog.enums` or `prog.functions`. -/
theorem primTables_check_eq {F : Type} [NatCast F] [DecidableEq F] {prog : MutProgram F}
    (htbls : prog.tables = (primProgram.toField F).tables)
    (hmaps : prog.maps = (primProgram.toField F).maps) :
    checkTables prog = checkTables (primProgram.toField F) := by
  have hfind : ∀ name, prog.findTable? name = (primProgram.toField F).findTable? name := by
    intro name; simp [MutProgram.findTable?, htbls]
  have hpf : ∀ (ty : MutTy),
      ty ∈ [MutTy.field, .tuple [], .tuple [.field], .tuple [.field, .field],
            .tuple [.field, .field, .field]] →
      (ty.checkNames prog.enums = ty.checkNames (primProgram.toField F).enums ∧
       ∀ s, requirePointerFree prog.enums s ty =
         requirePointerFree (primProgram.toField F).enums s ty) := by
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [MutTy.checkNames], fun s => by
        simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
          MutDeclarations.expand, MutTy.layoutWith, MutTy.checkNames]⟩
  have hpf_f := hpf .field (by simp)
  have hpf_t0 := hpf (.tuple []) (by simp)
  have hpf_t1 := hpf (.tuple [.field]) (by simp)
  have hpf_t2 := hpf (.tuple [.field, .field]) (by simp)
  have hpf_t3 := hpf (.tuple [.field, .field, .field]) (by simp)
  have htblEq : ∀ t ∈ (primProgram.toField F).tables,
      checkTable prog t = checkTable (primProgram.toField F) t := by
    have hcheckTblEq : ∀ (t : MutTable F),
        t.rowType.checkNames prog.enums = t.rowType.checkNames (primProgram.toField F).enums →
        requirePointerFree prog.enums s!"table '{t.name}'" t.rowType =
          requirePointerFree (primProgram.toField F).enums s!"table '{t.name}'" t.rowType →
        (∀ row ∈ t.rows, row.wellFormed prog.enums = row.wellFormed (primProgram.toField F).enums) →
        checkTable prog t = checkTable (primProgram.toField F) t := by
      intro t hnames hpfT hwf
      have hforEq : ∀ (rows : List (MutConstant F × Nat)),
          (∀ p ∈ rows, checkTableRow prog t p = checkTableRow (primProgram.toField F) t p) →
          (for entry in rows do checkTableRow prog t entry) =
          (for entry in rows do checkTableRow (primProgram.toField F) t entry) := by
        intro rows hrow
        induction rows with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.forIn_cons]
          rw [hrow p List.mem_cons_self]
          cases checkTableRow (primProgram.toField F) t p with
          | error e => rfl
          | ok u => exact ih (fun q hq => hrow q (List.mem_cons_of_mem p hq))
      unfold checkTable
      rw [hnames, hpfT]
      congr 1; funext _; congr 1; funext _
      exact hforEq t.rows.zipIdx fun p hp => by
        rcases p with ⟨row, idx⟩
        have hmem : row ∈ t.rows := mem_fst_of_mem_zipIdx_aux _ 0 (row, idx) hp
        simp [checkTableRow, hwf row hmem]
    intro t ht
    simp only [primProgram, MutProgram.toField, MutProgram.map, primTables,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine hcheckTblEq _ hpf_t1.1 (hpf_t1.2 _) fun row hrow => ?_
      simp only [u8RangeInTable, rangeInRows, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t0.1 (hpf_t0.2 _) fun row hrow => ?_
      simp only [u8RangeOutTable, rangeOutRows, List.mem_map, List.mem_replicate] at hrow
      rcases hrow with ⟨_, ⟨_, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t1.1 (hpf_t1.2 _) fun row hrow => ?_
      simp only [u7RangeInTable, rangeInRows, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t0.1 (hpf_t0.2 _) fun row hrow => ?_
      simp only [u7RangeOutTable, rangeOutRows, List.mem_map, List.mem_replicate] at hrow
      rcases hrow with ⟨_, ⟨_, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t2.1 (hpf_t2.2 _) fun row hrow => ?_
      simp only [u8PairInTable, u8PairInRows, List.mem_map] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t0.1 (hpf_t0.2 _) fun row hrow => ?_
      simp only [u8PairUnitOutTable, u8PairUnitOutRows, List.mem_map] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t3.1 (hpf_t3.2 _) fun row hrow => ?_
      simp only [u8BitopsOutTable, u8BitopsOutRows, List.mem_map] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_t1.1 (hpf_t1.2 _) fun row hrow => ?_
      simp only [pow2U32InTable, rangeInRows, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map, MutValue.wellFormed]
    · refine hcheckTblEq _ hpf_f.1 (hpf_f.2 _) fun row hrow => ?_
      simp only [pow2U32OutTable, pow2U32OutRows, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [MutConstant.map]
  have hmapEq : ∀ m ∈ (primProgram.toField F).maps,
      checkMap prog m = checkMap (primProgram.toField F) m := by
    have hcheckMapEq : ∀ (m : MutMapDecl),
        (∀ p ∈ m.params, p.2.checkNames prog.enums = p.2.checkNames (primProgram.toField F).enums) →
        m.result.checkNames prog.enums = m.result.checkNames (primProgram.toField F).enums →
        requirePointerFree prog.enums s!"map '{m.name}' inputs" (.tuple (m.params.map Prod.snd)) =
          requirePointerFree (primProgram.toField F).enums s!"map '{m.name}' inputs" (.tuple (m.params.map Prod.snd)) →
        requirePointerFree prog.enums s!"map '{m.name}' result" m.result =
          requirePointerFree (primProgram.toField F).enums s!"map '{m.name}' result" m.result →
        checkMap prog m = checkMap (primProgram.toField F) m := by
      intro m hparams hres hpfIn hpfOut
      have hforP : ∀ (ps : List (String × MutTy)),
          (∀ p ∈ ps, p.2.checkNames prog.enums = p.2.checkNames (primProgram.toField F).enums) →
          (forIn (m := Except MutCheckError) ps PUnit.unit fun (x : String × MutTy) _ =>
            match x with
            | (_, type) => do
              (MutTy.checkNames prog.enums type).mapError MutCheckError.invalidDeclarations
              pure (ForInStep.yield PUnit.unit)) =
          (forIn (m := Except MutCheckError) ps PUnit.unit fun (x : String × MutTy) _ =>
            match x with
            | (_, type) => do
              (MutTy.checkNames (primProgram.toField F).enums type).mapError MutCheckError.invalidDeclarations
              pure (ForInStep.yield PUnit.unit)) := by
        intro ps hps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨fst, type⟩
          simp only [List.forIn_cons]
          rw [hps (fst, type) List.mem_cons_self]
          cases (MutTy.checkNames (primProgram.toField F).enums type).mapError
              MutCheckError.invalidDeclarations with
          | error e => rfl
          | ok u => exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      unfold checkMap
      congr 1
      · exact hforP m.params hparams
      · funext _
        rw [hres, hpfIn, hpfOut, hfind, hfind]
    intro m hm
    simp only [primProgram, MutProgram.toField, MutProgram.map, primMaps,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact hcheckMapEq _
        (by intro p hp; simp [u8RangeMap] at hp; rcases hp with rfl; exact hpf_f.1)
        hpf_t0.1 (hpf_t1.2 _) (hpf_t0.2 _)
    · exact hcheckMapEq _
        (by intro p hp; simp [u7RangeMap] at hp; rcases hp with rfl; exact hpf_f.1)
        hpf_t0.1 (hpf_t1.2 _) (hpf_t0.2 _)
    · exact hcheckMapEq _
        (by intro p hp; simp [u8PairRangeMap] at hp; rcases hp with rfl | rfl <;> exact hpf_f.1)
        hpf_t0.1 (hpf_t2.2 _) (hpf_t0.2 _)
    · exact hcheckMapEq _
        (by intro p hp; simp [u8BitopsMap] at hp; rcases hp with rfl | rfl <;> exact hpf_f.1)
        hpf_t3.1 (hpf_t2.2 _) (hpf_t3.2 _)
    · exact hcheckMapEq _
        (by intro p hp; simp [pow2U32Map] at hp; rcases hp with rfl; exact hpf_f.1)
        hpf_f.1 (hpf_t1.2 _) (hpf_f.2 _)
  exact checkTables_eq_of_eq htbls hmaps htblEq hmapEq

/-! ### Fast Polymorphic Typecheck of All 47 Primitive Functions -/

private theorem primProgram_map_enums {α : Type} (f : Nat → α) :
    (primProgram.map f).enums = [] := rfl

-- Signature lookup lemmas (each proved in O(1) by `rfl` without unfolding function bodies).
private theorem sig_u8_range {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "u8_range" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
private theorem sig_u7_range {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "u7_range" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
private theorem sig_u8_pair_range {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "u8_pair_range" =
      some ⟨[("b0", .field), ("b1", .field)], .tuple [], false⟩ := rfl
private theorem sig_u8_bitops {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "u8_bitops" =
      some ⟨[("a", .field), ("b", .field)], ty3, false⟩ := rfl
private theorem sig_pow2_u32 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "pow2_u32" = some ⟨[("k", .field)], .field, false⟩ := rfl
private theorem sig_p_range16 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_range16" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
private theorem sig_p_split16 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_split16" = some ⟨[("x", .field)], ty2, false⟩ := rfl
private theorem sig_p_range31 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_range31" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
private theorem sig_p_range32 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_range32" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
private theorem sig_p_blt31 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_blt31" =
      some ⟨[("a", .field), ("b", .field)], .field, false⟩ := rfl
private theorem sig_p_u64_add_c {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_u64_add_c" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], ty3, false⟩ := rfl
private theorem sig_p_u64_sub_b {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_u64_sub_b" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], ty3, false⟩ := rfl
private theorem sig_p_u64_mul_w {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_u64_mul_w" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], ty3, false⟩ := rfl
private theorem sig_p_beq {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_beq" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], .field, false⟩ := rfl
private theorem sig_p_blt {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_blt" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], .field, false⟩ := rfl
private theorem sig_p_u64_divmod {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_u64_divmod" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], ty4, false⟩ := rfl
private theorem sig_p_land32 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_land32" =
      some ⟨[("a", .field), ("b", .field)], .field, false⟩ := rfl
private theorem sig_p_lor32 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_lor32" =
      some ⟨[("a", .field), ("b", .field)], .field, false⟩ := rfl
private theorem sig_p_xor32 {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_xor32" =
      some ⟨[("a", .field), ("b", .field)], .field, false⟩ := rfl
private theorem sig_p_u64_shr_k {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_u64_shr_k" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("k", .field)], ty2, false⟩ := rfl
private theorem sig_p_u64_shl_k {α : Type} (f : Nat → α) :
    (primProgram.map f).findSignature? "p_u64_shl_k" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("k", .field)], ty3, false⟩ := rfl

private theorem check_pU64AddC {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64AddC.map f) = .ok () := by
  simp [checkFunction, pU64AddC, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_range32, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64SubB {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64SubB.map f) = .ok () := by
  simp [checkFunction, pU64SubB, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_range32, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64MulW {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64MulW.map f) = .ok () := by
  simp [checkFunction, pU64MulW, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_split16, sig_p_range32, sig_p_range31,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pLand32 {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pLand32.map f) = .ok () := by
  simp [checkFunction, pLand32, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_u8_bitops, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pLor32 {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pLor32.map f) = .ok () := by
  simp [checkFunction, pLor32, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_u8_bitops, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pXor32 {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pXor32.map f) = .ok () := by
  simp [checkFunction, pXor32, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_u8_bitops, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64ShrK {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64ShrK.map f) = .ok () := by
  simp [checkFunction, pU64ShrK, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_split16, sig_pow2_u32, sig_p_range32,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64ShlK {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64ShlK.map f) = .ok () := by
  simp [checkFunction, pU64ShlK, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_split16, sig_pow2_u32, sig_p_range32,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64ShlWrap {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64ShlWrap.map f) = .ok () := by
  simp [checkFunction, pU64ShlWrap, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_u8_pair_range, sig_u8_range, sig_u8_bitops, sig_p_u64_shl_k,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64ShrWrap {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64ShrWrap.map f) = .ok () := by
  simp [checkFunction, pU64ShrWrap, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_u8_pair_range, sig_u8_range, sig_u8_bitops, sig_p_u64_shr_k,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU64DivMod {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU64DivMod.map f) = .ok () := by
  simp [checkFunction, pU64DivMod, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_beq, sig_p_range32, sig_p_blt, sig_p_u64_mul_w, sig_p_u64_add_c,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pU32Bitops {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pU32Bitops.map f) = .ok () := by
  simp [checkFunction, pU32Bitops, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_u8_bitops, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkPattern,
    patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pShr {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pShr.map f) = .ok () := by
  simp [checkFunction, pShr, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_u64_shr_k, sig_p_range32,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, checkHintType, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pShl {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pShl.map f) = .ok () := by
  simp [checkFunction, pShl, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_u64_shl_k,
    MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, patternTypesList, requirePointerFree, requireType,
    MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pLand {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pLand.map f) = .ok () := by
  simp [checkFunction, pLand, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_land32, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, requireType, bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pLor {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pLor.map f) = .ok () := by
  simp [checkFunction, pLor, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_lor32, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, requireType, bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_pXor {α : Type} (f : Nat → α) :
    checkFunction (primProgram.map f) (pXor.map f) = .ok () := by
  simp [checkFunction, pXor, MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
    sig_p_xor32, MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
    patternTypes, requireType, bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_primGroup1 {α : Type} (f : Nat → α) :
    ∀ func ∈ [range16, pSplit16, range31, range32, pAdd31, pSub31, pBlt31, pBle31,
      pU64OfField, pFieldOfU64],
      checkFunction (primProgram.map f) (func.map f) = .ok () := by
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [checkFunction,
      range16, pSplit16, range31, range32, pAdd31, pSub31, pBlt31, pBle31,
      pU64OfField, pFieldOfU64,
      MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
      sig_u8_range, sig_u7_range, sig_u8_pair_range, sig_p_range31, sig_p_range32, sig_p_blt31,
      MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
      patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
      MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_primGroup2 {α : Type} (f : Nat → α) :
    ∀ func ∈ [pAdd, pSub, pMul, pPred, pBeq, pBlt, pBle, pDiv, pMod, pU8Bitops],
      checkFunction (primProgram.map f) (func.map f) = .ok () := by
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [checkFunction,
      pAdd, pSub, pMul, pPred, pBeq, pBlt, pBle, pDiv, pMod, pU8Bitops,
      MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
      sig_u8_bitops, sig_p_u64_add_c, sig_p_u64_sub_b, sig_p_u64_mul_w, sig_p_u64_divmod,
      MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
      patternTypes, patternTypesList, requirePointerFree, requireType,
      MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_primGroup3 {α : Type} (f : Nat → α) :
    ∀ func ∈ [pU64Pow2, pMask8, pMask16, pMask32, pCheckW8, pCheckW16, pCheckW32,
      pU64AddWrap, pU64SubWrap, pU64MulWrap],
      checkFunction (primProgram.map f) (func.map f) = .ok () := by
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [checkFunction,
      pU64Pow2, pMask8, pMask16, pMask32, pCheckW8, pCheckW16, pCheckW32,
      pU64AddWrap, pU64SubWrap, pU64MulWrap,
      MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
      sig_u8_range, sig_u8_pair_range, sig_pow2_u32, sig_p_range16, sig_p_split16, sig_p_range32,
      sig_p_u64_add_c, sig_p_u64_sub_b, sig_p_u64_mul_w,
      MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
      patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
      MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_primGroup4 {α : Type} (f : Nat → α) :
    ∀ func ∈ [pDivMod2U32, pDivMod4U32, pDivMod2U16, pDivMod4U16, pMaskU8U32],
      checkFunction (primProgram.map f) (func.map f) = .ok () := by
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl <;>
    simp [checkFunction,
      pDivMod2U32, pDivMod4U32, pDivMod2U16, pDivMod4U16, pMaskU8U32,
      MutFunction.map, MutExpr.map, MutPattern.map, primProgram_map_enums,
      sig_u8_range, sig_u8_pair_range, sig_u8_bitops, sig_p_range16, sig_p_range32,
      MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
      patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
      MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem primFunctions_check_map {α : Type} (f : Nat → α) :
    ∀ func ∈ (primProgram.map f).functions,
      checkFunction (primProgram.map f) func = .ok () := by
  intro func hfunc
  simp only [primProgram, MutProgram.map, primFunctions, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact check_primGroup1 f range16 (by simp)
  · exact check_primGroup1 f pSplit16 (by simp)
  · exact check_primGroup1 f range31 (by simp)
  · exact check_primGroup1 f range32 (by simp)
  · exact check_primGroup1 f pAdd31 (by simp)
  · exact check_primGroup1 f pSub31 (by simp)
  · exact check_primGroup1 f pBlt31 (by simp)
  · exact check_primGroup1 f pBle31 (by simp)
  · exact check_primGroup1 f pU64OfField (by simp)
  · exact check_primGroup1 f pFieldOfU64 (by simp)
  · exact check_pU64AddC f
  · exact check_primGroup2 f pAdd (by simp)
  · exact check_pU64SubB f
  · exact check_primGroup2 f pSub (by simp)
  · exact check_pU64MulW f
  · exact check_primGroup2 f pMul (by simp)
  · exact check_primGroup2 f pPred (by simp)
  · exact check_primGroup2 f pBeq (by simp)
  · exact check_primGroup2 f pBlt (by simp)
  · exact check_primGroup2 f pBle (by simp)
  · exact check_pU64DivMod f
  · exact check_primGroup2 f pDiv (by simp)
  · exact check_primGroup2 f pMod (by simp)
  · exact check_primGroup2 f pU8Bitops (by simp)
  · exact check_pU32Bitops f
  · exact check_pLand32 f
  · exact check_pLor32 f
  · exact check_pXor32 f
  · exact check_pLand f
  · exact check_pLor f
  · exact check_pXor f
  · exact check_primGroup3 f pU64Pow2 (by simp)
  · exact check_pU64ShrK f
  · exact check_pU64ShlK f
  · exact check_pShr f
  · exact check_pShl f
  · exact check_primGroup3 f pMask8 (by simp)
  · exact check_primGroup3 f pMask16 (by simp)
  · exact check_primGroup3 f pMask32 (by simp)
  · exact check_primGroup3 f pCheckW8 (by simp)
  · exact check_primGroup3 f pCheckW16 (by simp)
  · exact check_primGroup3 f pCheckW32 (by simp)
  · exact check_primGroup3 f pU64AddWrap (by simp)
  · exact check_primGroup3 f pU64SubWrap (by simp)
  · exact check_primGroup3 f pU64MulWrap (by simp)
  · exact check_pU64ShlWrap f
  · exact check_pU64ShrWrap f
  · exact check_primGroup4 f pDivMod2U32 (by simp)
  · exact check_primGroup4 f pDivMod4U32 (by simp)
  · exact check_primGroup4 f pDivMod2U16 (by simp)
  · exact check_primGroup4 f pDivMod4U16 (by simp)
  · exact check_primGroup4 f pMaskU8U32 (by simp)

private theorem primProgram_map_typecheck {α : Type} [DecidableEq α] (f : Nat → α)
    (htbls : checkTables (primProgram.map f) = .ok ()) :
    typecheck (primProgram.map f) = .ok () := by
  unfold typecheck
  have hdecl : (checkMutDeclarations (primProgram.map f).enums).mapError
      MutCheckError.invalidDeclarations = .ok () := rfl
  have hdup : findDuplicate
      ((primProgram.map f).functions.map (·.name) ++
        (primProgram.map f).maps.map (·.name)) [] = none := rfl
  have hfns := forIn_unit_eq_ok _ _ (primFunctions_check_map f)
  simp only [hdecl, hdup, htbls]
  rw [hfns]
  rfl

/-- `typecheck` succeeds on `primProgram.toField F` for every `SmallCast F`. -/
theorem primProgram_toField_typecheck {F : Type} [NatCast F] [DecidableEq F] (sc : SmallCast F) :
    typecheck (primProgram.toField F) = .ok () :=
  primProgram_map_typecheck (Nat.cast : Nat → F) (primTables_check_toField sc)

/-- `typecheck` succeeds on `primProgram : MutProgram Nat`. -/
theorem primProgram_typecheck : typecheck primProgram = .ok () := by
  rw [← primProgram_map_id]
  exact primProgram_map_typecheck id (by rw [primProgram_map_id]; exact primTables_check)

theorem primProgram_goldilocks_typecheck : typecheck (primProgram.toField GF) = .ok () :=
  primProgram_toField_typecheck goldilocks_smallCast


/-! ## Big-Step Inversion Helpers & Backward Soundness of All 4 Maps and 42 Helpers -/

section Soundness

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_literal_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {v : F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.literal v) s res s') :
    res = .field v ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

private theorem evalExpr_var_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.var name) s res s') :
    locals.find? (·.1 == name) = some (name, res) ∧ s' = s := by
  cases h with
  | var hfind => exact ⟨hfind, rfl⟩

private theorem evalExpr_var_eq {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.var name) s res s')
    (hlookup : locals.find? (·.1 == name) = some (name, v)) :
    res = v ∧ s' = s := by
  obtain ⟨hfind, rfl⟩ := evalExpr_var_inv h
  rw [hlookup] at hfind
  exact ⟨(Prod.mk.inj (Option.some.inj hfind)).2.symm, rfl⟩

private theorem evalExpr_seq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue .wildcard e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧ EvalExpr prog locals e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

private theorem evalExpr_letBind_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue (.bind name) e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧
      EvalExpr prog ((name, v) :: locals) e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

private theorem evalExpr_letTuple_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {pats : List (MutPattern F)} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue (.tuple pats) e1 e2) s res s') :
    ∃ vs bs mid, EvalExpr prog locals e1 s (.tuple vs) mid ∧
      MutPattern.bindingsList pats vs = some bs ∧
      EvalExpr prog (bs ++ locals) e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    rename_i input _ _
    cases input with
    | tuple vs => exact ⟨vs, _, _, hv, by simpa [MutPattern.bindings] using hm, hb⟩
    | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
      simp [MutPattern.bindings] at hm

private theorem evalExpr_tuple_nil_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple []) s res s') :
    res = .tuple [] ∧ s' = s := by
  cases h with
  | tuple hargs => cases hargs; exact ⟨rfl, rfl⟩

private theorem evalExpr_tuple2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple [e1, e2]) s res s') :
    ∃ v1 v2 m1, EvalExpr prog locals e1 s v1 m1 ∧ EvalExpr prog locals e2 m1 v2 s' ∧
      res = .tuple [v1, v2] := by
  cases h with
  | tuple hargs =>
    cases hargs with
    | cons h1 htail =>
      cases htail with
      | cons h2 hnil =>
        cases hnil
        exact ⟨_, _, _, h1, h2, rfl⟩

private theorem evalExpr_tuple3_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple [e1, e2, e3]) s res s') :
    ∃ v1 v2 v3 m1 m2, EvalExpr prog locals e1 s v1 m1 ∧ EvalExpr prog locals e2 m1 v2 m2 ∧
      EvalExpr prog locals e3 m2 v3 s' ∧ res = .tuple [v1, v2, v3] := by
  cases h with
  | tuple hargs =>
    cases hargs with
    | cons h1 ht1 =>
      cases ht1 with
      | cons h2 ht2 =>
        cases ht2 with
        | cons h3 hnil =>
          cases hnil
          exact ⟨_, _, _, _, _, h1, h2, h3, rfl⟩

private theorem evalExpr_tuple4_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 e4 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple [e1, e2, e3, e4]) s res s') :
    ∃ v1 v2 v3 v4 m1 m2 m3, EvalExpr prog locals e1 s v1 m1 ∧
      EvalExpr prog locals e2 m1 v2 m2 ∧ EvalExpr prog locals e3 m2 v3 m3 ∧
      EvalExpr prog locals e4 m3 v4 s' ∧ res = .tuple [v1, v2, v3, v4] := by
  cases h with
  | tuple hargs =>
    cases hargs with
    | cons h1 ht1 =>
      cases ht1 with
      | cons h2 ht2 =>
        cases ht2 with
        | cons h3 ht3 =>
          cases ht3 with
          | cons h4 hnil =>
            cases hnil
            exact ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, rfl⟩

private theorem evalExpr_call1_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1]) s res s') :
    ∃ v1 m1, EvalExpr prog locals e1 s v1 m1 ∧ EvalFn prog name [v1] m1 res s' := by
  cases h with
  | call hargs hfn =>
    cases hargs with
    | cons h1 hnil =>
      cases hnil
      exact ⟨_, _, h1, hfn⟩

private theorem evalExpr_call2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2]) s res s') :
    ∃ v1 v2 m1 m2, EvalExpr prog locals e1 s v1 m1 ∧ EvalExpr prog locals e2 m1 v2 m2 ∧
      EvalFn prog name [v1, v2] m2 res s' := by
  cases h with
  | call hargs hfn =>
    cases hargs with
    | cons h1 ht1 =>
      cases ht1 with
      | cons h2 hnil =>
        cases hnil
        exact ⟨_, _, _, _, h1, h2, hfn⟩

private theorem evalExpr_call3_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 e3 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2, e3]) s res s') :
    ∃ v1 v2 v3 m1 m2 m3,
      EvalExpr prog locals e1 s v1 m1 ∧ EvalExpr prog locals e2 m1 v2 m2 ∧
      EvalExpr prog locals e3 m2 v3 m3 ∧ EvalFn prog name [v1, v2, v3] m3 res s' := by
  cases h with
  | call hargs hfn =>
    cases hargs with
    | cons h1 ht1 =>
      cases ht1 with
      | cons h2 ht2 =>
        cases ht2 with
        | cons h3 hnil =>
          cases hnil
          exact ⟨_, _, _, _, _, _, h1, h2, h3, hfn⟩

private theorem evalExpr_call4_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 e3 e4 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2, e3, e4]) s res s') :
    ∃ v1 v2 v3 v4 m1 m2 m3 m4,
      EvalExpr prog locals e1 s v1 m1 ∧ EvalExpr prog locals e2 m1 v2 m2 ∧
      EvalExpr prog locals e3 m2 v3 m3 ∧ EvalExpr prog locals e4 m3 v4 m4 ∧
      EvalFn prog name [v1, v2, v3, v4] m4 res s' := by
  cases h with
  | call hargs hfn =>
    cases hargs with
    | cons h1 ht1 =>
      cases ht1 with
      | cons h2 ht2 =>
        cases ht2 with
        | cons h3 ht3 =>
          cases ht3 with
          | cons h4 hnil =>
            cases hnil
            exact ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, hfn⟩

private theorem evalExpr_assertEq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {a : Aiur.Assertion} {l r : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.assertEq a l r) s res s') :
    ∃ x y mid, EvalExpr prog locals l s x mid ∧ EvalExpr prog locals r mid y s' ∧
      x = y ∧ res = .tuple [] := by
  cases h with
  | assertEq hl hr hop =>
    obtain ⟨_, hxy, hres⟩ := evalAssertEq_ok.mp hop
    exact ⟨_, _, _, hl, hr, hxy, hres⟩

private theorem evalExpr_binary_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {op : Aiur.BinOp} {l r : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.binary op l r) s res s') :
    ∃ x y mid, EvalExpr prog locals l s x mid ∧ EvalExpr prog locals r mid y s' ∧
      evalBinOp op x y = .ok res := by
  cases h with
  | binary hl hr hop => exact ⟨_, _, _, hl, hr, hop⟩

private theorem evalFn_fn_inv {prog : MutProgram F} {name : String} {func : MutFunction F}
    (hfn : prog.findFunction? name = some func)
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog name args s res s') :
    EvalExpr prog ((func.params.map Prod.fst).zip args) func.body s res s' := by
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [hfn] at hfn'
      cases hfn'
      exact hbody
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [hfn] at hnone
      cases hnone

omit [DecidableEq F] in
private theorem field_bool_of_sq {c : F} (h : c * c = c) :
    ∃ b : Nat, b < 2 ∧ c = (b : F) := by
  have hmul : c * (c - 1) = 0 := by
    calc c * (c - 1) = c * c - c := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hmul with rfl | h1
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩

private theorem evalFn_store_eq {prog : MutProgram F} {name : String}
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F} {P : Prop}
    (h : ∀ {h1 h2 r1 r2}, EvalFn prog name args (h1, r1) res (h2, r2) → h2 = h1 ∧ r2 = r1 ∧ P)
    (hev : EvalFn prog name args s res s') : s' = s ∧ P := by
  rcases s with ⟨h1, r1⟩; rcases s' with ⟨h2, r2⟩
  obtain ⟨rfl, rfl, hp⟩ := h hev
  exact ⟨rfl, hp⟩

omit [Field F] [DecidableEq F] in
private theorem constant_eq_field_of_type {c : MutConstant F} (ht : c.type = .field) :
    ∃ x : F, c.toValue = (.field x : MutSourceValue F) := by
  cases c with
  | field x => exact ⟨x, by simp [MutConstant.toValue, MutValue.mapAddress]⟩
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple _ | construct _ _ _ => simp [MutValue.type] at ht

omit [Field F] [DecidableEq F] in
private theorem constant_toValue_field_of_wt {decls : MutDeclarations} {c : MutConstant F}
    (hwt : c.WellTyped decls .field) :
    ∃ x : F, c.toValue = (.field x : MutSourceValue F) := by
  simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hwt
  exact constant_eq_field_of_type hwt.1

omit [Field F] [DecidableEq F] in
private theorem constant_toValue_tuple2_of_wt {decls : MutDeclarations} {c : MutConstant F}
    (hwt : c.WellTyped decls ty2) :
    ∃ x1 x2 : F, c.toValue = (.tuple [.field x1, .field x2] : MutSourceValue F) := by
  simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hwt
  cases c with
  | field _ | construct _ _ _ => simp [MutValue.type, ty2] at hwt
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple cs =>
    rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩
    all_goals try (simp [MutValue.type, ty2] at hwt; done)
    simp only [MutValue.type, ty2, MutTy.tuple.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hwt
    obtain ⟨x1, hx1⟩ := constant_eq_field_of_type hwt.1.1
    obtain ⟨x2, hx2⟩ := constant_eq_field_of_type hwt.1.2
    exact ⟨x1, x2, by simp [MutConstant.toValue, MutValue.mapAddress] at hx1 hx2 ⊢; exact ⟨hx1, hx2⟩⟩

omit [Field F] [DecidableEq F] in
private theorem constant_toValue_tuple4_of_wt {decls : MutDeclarations} {c : MutConstant F}
    (hwt : c.WellTyped decls ty4) :
    ∃ x1 x2 x3 x4 : F,
      c.toValue = (.tuple [.field x1, .field x2, .field x3, .field x4] : MutSourceValue F) := by
  simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hwt
  cases c with
  | field _ | construct _ _ _ => simp [MutValue.type, ty4] at hwt
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple cs =>
    rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩
    all_goals try (simp [MutValue.type, ty4] at hwt; done)
    simp only [MutValue.type, ty4, MutTy.tuple.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hwt
    obtain ⟨x1, hx1⟩ := constant_eq_field_of_type hwt.1.1
    obtain ⟨x2, hx2⟩ := constant_eq_field_of_type hwt.1.2.1
    obtain ⟨x3, hx3⟩ := constant_eq_field_of_type hwt.1.2.2.1
    obtain ⟨x4, hx4⟩ := constant_eq_field_of_type hwt.1.2.2.2
    exact ⟨x1, x2, x3, x4, by
      simp [MutConstant.toValue, MutValue.mapAddress] at hx1 hx2 hx3 hx4 ⊢
      exact ⟨hx1, hx2, hx3, hx4⟩⟩

omit [Field F] [DecidableEq F] in
private theorem constant_toValue_tuple5_of_wt {decls : MutDeclarations} {c : MutConstant F}
    (hwt : c.WellTyped decls ty5) :
    ∃ x1 x2 x3 x4 x5 : F,
      c.toValue = (.tuple [.field x1, .field x2, .field x3, .field x4, .field x5] : MutSourceValue F) := by
  simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hwt
  cases c with
  | field _ | construct _ _ _ => simp [MutValue.type, ty5] at hwt
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple cs =>
    rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩
    all_goals try (simp [MutValue.type, ty5] at hwt; done)
    simp only [MutValue.type, ty5, MutTy.tuple.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hwt
    obtain ⟨x1, hx1⟩ := constant_eq_field_of_type hwt.1.1
    obtain ⟨x2, hx2⟩ := constant_eq_field_of_type hwt.1.2.1
    obtain ⟨x3, hx3⟩ := constant_eq_field_of_type hwt.1.2.2.1
    obtain ⟨x4, hx4⟩ := constant_eq_field_of_type hwt.1.2.2.2.1
    obtain ⟨x5, hx5⟩ := constant_eq_field_of_type hwt.1.2.2.2.2
    exact ⟨x1, x2, x3, x4, x5, by
      simp [MutConstant.toValue, MutValue.mapAddress] at hx1 hx2 hx3 hx4 hx5 ⊢
      exact ⟨hx1, hx2, hx3, hx4, hx5⟩⟩

omit [Field F] [DecidableEq F] in
private theorem constant_toValue_tuple8_of_wt {decls : MutDeclarations} {c : MutConstant F}
    (hwt : c.WellTyped decls ty8) :
    ∃ x1 x2 x3 x4 x5 x6 x7 x8 : F,
      c.toValue = (.tuple [.field x1, .field x2, .field x3, .field x4,
                           .field x5, .field x6, .field x7, .field x8] : MutSourceValue F) := by
  simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hwt
  cases c with
  | field _ | construct _ _ _ => simp [MutValue.type, ty8] at hwt
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple cs =>
    rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [MutValue.type, ty8] at hwt; done)
    simp only [MutValue.type, ty8, MutTy.tuple.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hwt
    obtain ⟨x1, hx1⟩ := constant_eq_field_of_type hwt.1.1
    obtain ⟨x2, hx2⟩ := constant_eq_field_of_type hwt.1.2.1
    obtain ⟨x3, hx3⟩ := constant_eq_field_of_type hwt.1.2.2.1
    obtain ⟨x4, hx4⟩ := constant_eq_field_of_type hwt.1.2.2.2.1
    obtain ⟨x5, hx5⟩ := constant_eq_field_of_type hwt.1.2.2.2.2.1
    obtain ⟨x6, hx6⟩ := constant_eq_field_of_type hwt.1.2.2.2.2.2.1
    obtain ⟨x7, hx7⟩ := constant_eq_field_of_type hwt.1.2.2.2.2.2.2.1
    obtain ⟨x8, hx8⟩ := constant_eq_field_of_type hwt.1.2.2.2.2.2.2.2
    exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, by
      simp [MutConstant.toValue, MutValue.mapAddress] at hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 ⊢
      exact ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩⟩

private theorem evalExpr_hint2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 n2 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2]) (.hint ty2 key ch) body) s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 x2 : F,
      EvalExpr prog ((n1, .field x1) :: (n2, .field x2) :: locals) body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, x2, hval⟩ := constant_toValue_tuple2_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, x2, hrest⟩

private theorem evalExpr_hint4_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 n2 n3 n4 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2, .bind n3, .bind n4]) (.hint ty4 key ch) body)
      s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 x2 x3 x4 : F,
      EvalExpr prog
        ((n1, .field x1) :: (n2, .field x2) :: (n3, .field x3) :: (n4, .field x4) :: locals)
        body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, x2, x3, x4, hval⟩ := constant_toValue_tuple4_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, x2, x3, x4, hrest⟩

private theorem evalExpr_hint4_first2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 n2 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2, .wildcard, .wildcard]) (.hint ty4 key ch) body)
      s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 x2 : F,
      EvalExpr prog ((n1, .field x1) :: (n2, .field x2) :: locals) body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, x2, _, _, hval⟩ := constant_toValue_tuple4_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, x2, hrest⟩

private theorem evalExpr_hint5_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 n2 n3 n4 n5 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2, .bind n3, .bind n4, .bind n5]) (.hint ty5 key ch) body)
      s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 x2 x3 x4 x5 : F,
      EvalExpr prog
        ((n1, .field x1) :: (n2, .field x2) :: (n3, .field x3) :: (n4, .field x4) ::
         (n5, .field x5) :: locals)
        body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, x2, x3, x4, x5, hval⟩ := constant_toValue_tuple5_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, x2, x3, x4, x5, hrest⟩

private theorem evalExpr_hint8_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 n2 n3 n4 n5 n6 n7 n8 : String} {key body : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2, .bind n3, .bind n4,
                          .bind n5, .bind n6, .bind n7, .bind n8]) (.hint ty8 key ch) body)
      s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 x2 x3 x4 x5 x6 x7 x8 : F,
      EvalExpr prog
        ((n1, .field x1) :: (n2, .field x2) :: (n3, .field x3) :: (n4, .field x4) ::
         (n5, .field x5) :: (n6, .field x6) :: (n7, .field x7) :: (n8, .field x8) :: locals)
        body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, hval⟩ := constant_toValue_tuple8_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, hrest⟩

private theorem evalExpr_hint1_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue (.bind n1) (.hint .field key ch) body) s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 : F, EvalExpr prog ((n1, .field x1) :: locals) body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, hval⟩ := constant_toValue_field_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, hrest⟩

private theorem key_var_preserves {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x : String} {s : MutStore F} :
    ∀ v mid, EvalExpr prog locals (.var x) s v mid → mid = s :=
  fun _ _ h => (evalExpr_var_inv h).2

private theorem key_tuple2_var_preserves {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x y : String} {s : MutStore F} :
    ∀ v mid, EvalExpr prog locals (.tuple [.var x, .var y]) s v mid → mid = s := by
  intro v mid h
  obtain ⟨_, _, _, h1, h2, _⟩ := evalExpr_tuple2_inv h
  have := (evalExpr_var_inv h1).2; subst this
  exact (evalExpr_var_inv h2).2

private theorem key_tuple3_var_preserves {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x1 x2 x3 : String} {s : MutStore F} :
    ∀ v mid, EvalExpr prog locals (.tuple [.var x1, .var x2, .var x3]) s v mid → mid = s := by
  intro v mid h
  obtain ⟨_, _, _, _, _, h1, h2, h3, _⟩ := evalExpr_tuple3_inv h
  have := (evalExpr_var_inv h1).2; subst this
  have := (evalExpr_var_inv h2).2; subst this
  exact (evalExpr_var_inv h3).2

private theorem key_tuple4_var_preserves {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x1 x2 x3 x4 : String} {s : MutStore F} :
    ∀ v mid, EvalExpr prog locals (.tuple [.var x1, .var x2, .var x3, .var x4]) s v mid →
      mid = s := by
  intro v mid h
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, _⟩ := evalExpr_tuple4_inv h
  have := (evalExpr_var_inv h1).2; subst this
  have := (evalExpr_var_inv h2).2; subst this
  have := (evalExpr_var_inv h3).2; subst this
  exact (evalExpr_var_inv h4).2

private theorem evalExpr_byte4_inv {prog : MutProgram F} {loc : MutEnvironment F Nat}
    {n0 n1 n2 n3 : String} {x0 x1 x2 x3 : F} {st st' : MutStore F} {out : MutSourceValue F}
    (h0 : loc.find? (·.1 == n0) = some (n0, .field x0))
    (h1 : loc.find? (·.1 == n1) = some (n1, .field x1))
    (h2 : loc.find? (·.1 == n2) = some (n2, .field x2))
    (h3 : loc.find? (·.1 == n3) = some (n3, .field x3))
    (he : EvalExpr prog loc
      (.binary .add (.binary .add (.binary .add (.var n0)
        (.binary .mul (.literal ((256 : Nat) : F)) (.var n1)))
        (.binary .mul (.literal ((65536 : Nat) : F)) (.var n2)))
        (.binary .mul (.literal ((16777216 : Nat) : F)) (.var n3))) st out st') :
    out = .field (x0 + ((256 : Nat) : F) * x1 + ((65536 : Nat) : F) * x2 +
      ((16777216 : Nat) : F) * x3) ∧ st' = st := by
  obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv he
  obtain ⟨_, _, _, haa_, hab_, hopa⟩ := evalExpr_binary_inv ha_
  obtain ⟨_, _, _, haaa_, haab_, hopaa⟩ := evalExpr_binary_inv haa_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq haaa_ h0
  obtain ⟨_, _, _, hm1, hm2, hmop1⟩ := evalExpr_binary_inv haab_
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 h1
  simp only [evalBinOp, Except.ok.injEq] at hmop1; subst hmop1
  simp only [evalBinOp, Except.ok.injEq] at hopaa; subst hopaa
  obtain ⟨_, _, _, hm3, hm4, hmop2⟩ := evalExpr_binary_inv hab_
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm4 h2
  simp only [evalBinOp, Except.ok.injEq] at hmop2; subst hmop2
  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
  obtain ⟨_, _, _, hm5, hm6, hmop3⟩ := evalExpr_binary_inv hb_
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm5; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm6 h3
  simp only [evalBinOp, Except.ok.injEq] at hmop3; subst hmop3
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, rfl⟩

/-! ### Precommitted Map Soundness (`u8_range`, `u7_range`, `u8_pair_range`, `u8_bitops`, `pow2_u32`) -/

omit [Field F] [DecidableEq F] in
private theorem toConstant?_singleton_eq_field {v : MutSourceValue F} {x : F}
    (h : (MutValue.tuple [v]).toConstant? = some (.tuple [.field x])) :
    v = .field x := by
  cases v with
  | field y =>
    simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map,
      Option.map, bind, Option.bind, pure, Option.some.injEq,
      MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at h
    rw [h]
  | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
    simp [MutValue.toConstant?, List.mapM_cons, Functor.map, Option.map, bind, Option.bind] at h
  | tuple items =>
    simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map,
      Option.map, bind, Option.bind, pure] at h
    cases h' : items.mapM MutValue.toConstant? <;> simp [h'] at h
  | construct _ _ args =>
    simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map,
      Option.map, bind, Option.bind, pure] at h
    cases h' : args.mapM MutValue.toConstant? <;> simp [h'] at h

omit [Field F] [DecidableEq F] in
private theorem toConstant?_pair_eq_fields {v1 v2 : MutSourceValue F} {x1 x2 : F}
    (h : (MutValue.tuple [v1, v2]).toConstant? = some (.tuple [.field x1, .field x2])) :
    v1 = .field x1 ∧ v2 = .field x2 := by
  simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map, Option.map,
    bind, Option.bind, pure] at h
  cases hc1 : v1.toConstant? with
  | none => simp [hc1] at h
  | some c1 =>
    cases hc2 : v2.toConstant? with
    | none => simp [hc1, hc2] at h
    | some c2 =>
      simp only [hc1, hc2, Option.some.injEq, MutValue.tuple.injEq, List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : v1 = .field x1 := by
        cases v1 with
        | field _ => simp only [MutValue.toConstant?, Option.some.injEq, MutValue.field.injEq] at hc1; exact congrArg MutValue.field hc1
        | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ => simp [MutValue.toConstant?] at hc1
        | tuple items =>
          simp only [MutValue.toConstant?, Functor.map, Option.map] at hc1
          cases h' : items.mapM MutValue.toConstant? <;> simp [h'] at hc1
        | construct _ _ args =>
          simp only [MutValue.toConstant?, Functor.map, Option.map] at hc1
          cases h' : args.mapM MutValue.toConstant? <;> simp [h'] at hc1
      have h2 : v2 = .field x2 := by
        cases v2 with
        | field _ => simp only [MutValue.toConstant?, Option.some.injEq, MutValue.field.injEq] at hc2; exact congrArg MutValue.field hc2
        | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ => simp [MutValue.toConstant?] at hc2
        | tuple items =>
          simp only [MutValue.toConstant?, Functor.map, Option.map] at hc2
          cases h' : items.mapM MutValue.toConstant? <;> simp [h'] at hc2
        | construct _ _ args =>
          simp only [MutValue.toConstant?, Functor.map, Option.map] at hc2
          cases h' : args.mapM MutValue.toConstant? <;> simp [h'] at hc2
      exact ⟨h1, h2⟩

private theorem mem_zip_map {γ α β : Type} (l : List γ) (f : γ → α) (g : γ → β)
    {p : α × β} (hp : p ∈ (l.map f).zip (l.map g)) :
    ∃ x ∈ l, p = (f x, g x) := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨k, hk, hget⟩ := hp
  simp only [List.length_zip, List.length_map, min_self] at hk
  refine ⟨l[k], List.getElem_mem hk, ?_⟩
  rw [← hget]
  simp

private theorem mem_zip_map_range {α β : Type} (n : Nat) (f : Nat → α) (g : Nat → β)
    {p : α × β} (hp : p ∈ ((List.range n).map f).zip ((List.range n).map g)) :
    ∃ i < n, p = (f i, g i) := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨k, hk, hget⟩ := hp
  simp only [List.length_zip, List.length_map, List.length_range, min_self] at hk
  refine ⟨k, hk, ?_⟩
  rw [← hget]
  simp

private theorem evalFn_map_inv {prog : MutProgram F} {mapName : String} {m : MutMapDecl}
    {inTbl outTbl : MutTable F}
    (hnoFn : prog.findFunction? mapName = none)
    (hmap : prog.findMap? mapName = some m)
    (hin : prog.findTable? m.input = some inTbl)
    (hout : prog.findTable? m.output = some outTbl)
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog mapName args s res s') :
    ∃ inRow outRow, (inRow, outRow) ∈ inTbl.rows.zip outTbl.rows ∧
      (MutValue.tuple args).toConstant? = some inRow ∧
      EvalExpr prog [] outRow.toExpr s res s' := by
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨_, hfn, _, _, _, _⟩ := fnCase
      rw [hnoFn] at hfn
      cases hfn
    · obtain ⟨c, _, hlookup, rfl, rfl⟩ := mapCase
      unfold lookupMap at hlookup
      simp only [hmap] at hlookup
      split at hlookup
      · simp [bind, Except.bind] at hlookup
      · obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hlookup
        cases hkey : (MutValue.tuple args).toConstant? with
        | none => simp [hkey] at rest
        | some key =>
          simp only [hkey] at rest
          cases hrow : (prog.mapRows m).find? (fun row => decide (row.1 = key)) with
          | none => simp [hrow] at rest
          | some pair =>
            rcases pair with ⟨inRow, outRow⟩
            simp only [hrow] at rest
            split at rest
            · simp [bind, Except.bind] at rest
            · simp only [Aiur.except_pure_ok] at rest
              subst c
              have hmem := List.mem_of_find?_eq_some hrow
              have hpred := List.find?_some hrow
              simp only [decide_eq_true_eq] at hpred
              simp only [MutProgram.mapRows, hin, hout] at hmem
              exact ⟨inRow, outRow, hmem, congrArg some hpred.symm, hbody⟩

theorem u8_range_sound {prog : MutProgram F} (hp : HasPrims prog)
    {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "u8_range" [v] s res s') :
    s' = s ∧ res = .tuple [] ∧ ∃ n : Nat, n < 256 ∧ v = .field (n : F) := by
  obtain ⟨inRow, outRow, hmem, hkey, hbody⟩ :=
    evalFn_map_inv hp.u8NotFn hp.u8Map hp.u8InTable hp.u8OutTable hev
  have hinMem := (List.of_mem_zip hmem).1
  have houtMem := (List.of_mem_zip hmem).2
  simp only [mapTable, u8RangeOutTable, rangeOutRows, List.mem_map, List.mem_replicate] at houtMem
  rcases houtMem with ⟨_, ⟨_, rfl⟩, rfl⟩
  simp only [MutConstant.map, MutConstant.toExpr, List.map_nil] at hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_tuple_nil_inv hbody
  simp only [mapTable, u8RangeInTable, rangeInRows, List.mem_map, List.mem_range] at hinMem
  rcases hinMem with ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  simp only [MutConstant.map, List.map_cons, List.map_nil] at hkey
  exact ⟨rfl, rfl, n, hn, toConstant?_singleton_eq_field hkey⟩

theorem u7_range_sound {prog : MutProgram F} (hp : HasPrims prog)
    {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "u7_range" [v] s res s') :
    s' = s ∧ res = .tuple [] ∧ ∃ n : Nat, n < 128 ∧ v = .field (n : F) := by
  obtain ⟨inRow, outRow, hmem, hkey, hbody⟩ :=
    evalFn_map_inv hp.u7NotFn hp.u7Map hp.u7InTable hp.u7OutTable hev
  have hinMem := (List.of_mem_zip hmem).1
  have houtMem := (List.of_mem_zip hmem).2
  simp only [mapTable, u7RangeOutTable, rangeOutRows, List.mem_map, List.mem_replicate] at houtMem
  rcases houtMem with ⟨_, ⟨_, rfl⟩, rfl⟩
  simp only [MutConstant.map, MutConstant.toExpr, List.map_nil] at hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_tuple_nil_inv hbody
  simp only [mapTable, u7RangeInTable, rangeInRows, List.mem_map, List.mem_range] at hinMem
  rcases hinMem with ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  simp only [MutConstant.map, List.map_cons, List.map_nil] at hkey
  exact ⟨rfl, rfl, n, hn, toConstant?_singleton_eq_field hkey⟩

theorem u8_pair_range_sound {prog : MutProgram F} (hp : HasPrims prog)
    {v0 v1 : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "u8_pair_range" [v0, v1] s res s') :
    s' = s ∧ res = .tuple [] ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v0 = .field (a : F) ∧ v1 = .field (b : F) := by
  obtain ⟨inRow, outRow, hmem, hkey, hbody⟩ :=
    evalFn_map_inv hp.u8PairRangeNotFn hp.u8PairRangeMap hp.u8PairInTable hp.u8PairUnitOutTable hev
  have hinMem := (List.of_mem_zip hmem).1
  have houtMem := (List.of_mem_zip hmem).2
  simp only [mapTable, u8PairUnitOutTable, u8PairUnitOutRows, List.mem_map] at houtMem
  rcases houtMem with ⟨_, ⟨_, _, rfl⟩, rfl⟩
  simp only [MutConstant.map, MutConstant.toExpr, List.map_nil] at hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_tuple_nil_inv hbody
  simp only [mapTable, u8PairInTable, u8PairInRows, List.mem_map] at hinMem
  rcases hinMem with ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
  rw [mem_u8Pairs] at hab
  simp only [MutConstant.map, List.map_cons, List.map_nil] at hkey
  obtain ⟨hv0, hv1⟩ := toConstant?_pair_eq_fields hkey
  exact ⟨rfl, rfl, a, b, hab.1, hab.2, hv0, hv1⟩

theorem u8_bitops_sound {prog : MutProgram F} (hp : HasPrims prog)
    {va vb : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "u8_bitops" [va, vb] s res s') :
    s' = s ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
      res = .tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
                    .field ((a ^^^ b : Nat) : F)] := by
  obtain ⟨inRow, outRow, hmem, hkey, hbody⟩ :=
    evalFn_map_inv hp.u8BitopsNotFn hp.u8BitopsMap hp.u8PairInTable hp.u8BitopsOutTable hev
  simp only [mapTable, u8PairInTable, u8BitopsOutTable, u8PairInRows,
    u8BitopsOutRows, List.map_map] at hmem
  obtain ⟨⟨a, b⟩, hab, hpEq⟩ := mem_zip_map u8Pairs _ _ hmem
  rw [mem_u8Pairs] at hab
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpEq
  simp only [Function.comp_def, MutConstant.map, List.map_cons, List.map_nil] at hkey hbody
  obtain ⟨hva, hvb⟩ := toConstant?_pair_eq_fields hkey
  simp only [MutConstant.toExpr, List.map_cons, List.map_nil] at hbody
  obtain ⟨v1, v2, v3, _, _, h1, h2, h3, rfl⟩ := evalExpr_tuple3_inv hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h3
  exact ⟨rfl, a, b, hab.1, hab.2, hva, hvb, rfl⟩

theorem pow2_u32_sound {prog : MutProgram F} (hp : HasPrims prog)
    {vk : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "pow2_u32" [vk] s res s') :
    s' = s ∧ ∃ k : Nat, k < 32 ∧ vk = .field (k : F) ∧ res = .field ((2 ^ k : Nat) : F) := by
  obtain ⟨inRow, outRow, hmem, hkey, hbody⟩ :=
    evalFn_map_inv hp.pow2NotFn hp.pow2Map hp.pow2InTable hp.pow2OutTable hev
  simp only [mapTable, pow2U32InTable, pow2U32OutTable, rangeInRows, pow2U32OutRows,
    List.map_map] at hmem
  obtain ⟨k, hk, hpEq⟩ := mem_zip_map_range 32 _ _ hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpEq
  simp only [Function.comp_def, MutConstant.map, List.map_cons, List.map_nil] at hkey hbody
  have hvk := toConstant?_singleton_eq_field hkey
  simp only [MutConstant.toExpr] at hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbody
  exact ⟨rfl, k, hk, hvk, rfl⟩

/-! ### Group A Soundness: Range & 31-Bit Single-`Field` Helpers -/

theorem range16_sound {prog : MutProgram F} (hp : HasPrims prog)
    {x : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_range16" [.field x] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧ ∃ n : Nat, n < 2 ^ 16 ∧ x = (n : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn range16 (by simp [primFunctions])) hev
  simp only [range16, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨b0, b1, hrest⟩ := evalExpr_hint2_inv hbody key_var_preserves
  obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, _, _, hv0, hv1, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, n0, n1, hn0, hn1, hb0, hb1⟩ := u8_pair_range_sound hp hfn0
  simp only [MutValue.field.injEq] at hb0 hb1; subst hb0; subst hb1
  obtain ⟨lx, rx, _, hlx, hrx, heqxy, rfl⟩ := evalExpr_assertEq_inv hrest1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
  obtain ⟨m1, m2, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv hr2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq hm2 rfl
  cases hst
  simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  simp only [MutValue.field.injEq] at heqxy
  exact ⟨rfl, rfl, rfl, n0 + 256 * n1, by omega, by rw [heqxy]; push_cast; ring⟩

theorem p_split16_sound {prog : MutProgram F} (hp : HasPrims prog)
    {x : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_split16" [.field x] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ lo16 hi16 : Nat, lo16 < 2 ^ 16 ∧ hi16 < 2 ^ 16 ∧
        x = ((lo16 + 65536 * hi16 : Nat) : F) ∧
        res = .tuple [.field (lo16 : F), .field (hi16 : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pSplit16 (by simp [primFunctions])) hev
  simp only [pSplit16, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨b0, b1, b2, b3, hr0⟩ := evalExpr_hint4_inv hbody key_var_preserves
  obtain ⟨_, _, hc0, hr1⟩ := evalExpr_seq_inv hr0
  obtain ⟨_, _, _, _, hv0, hv1, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, n0, n1, hn0, hn1, hb0, hb1⟩ := u8_pair_range_sound hp hfn0
  simp only [MutValue.field.injEq] at hb0 hb1; subst hb0; subst hb1
  obtain ⟨_, _, hc1, hr2⟩ := evalExpr_seq_inv hr1
  obtain ⟨_, _, _, _, hv2, hv3, hfn1⟩ := evalExpr_call2_inv hc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, _, n2, n3, hn2, hn3, hb2, hb3⟩ := u8_pair_range_sound hp hfn1
  simp only [MutValue.field.injEq] at hb2 hb3; subst hb2; subst hb3
  obtain ⟨vlo, _, hlo, hr3⟩ := evalExpr_letBind_inv hr2
  obtain ⟨_, _, _, hl1, hl2, hopl⟩ := evalExpr_binary_inv hlo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 rfl
  obtain ⟨_, _, _, hml1, hml2, hmopl⟩ := evalExpr_binary_inv hl2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hml1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmopl; subst hmopl
  simp only [evalBinOp, Except.ok.injEq] at hopl; subst hopl
  obtain ⟨vhi, _, hhi, hr4⟩ := evalExpr_letBind_inv hr3
  obtain ⟨_, _, _, hh1, hh2, hoph⟩ := evalExpr_binary_inv hhi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hh1 rfl
  obtain ⟨_, _, _, hmh1, hmh2, hmoph⟩ := evalExpr_binary_inv hh2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hmh1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmh2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmoph; subst hmoph
  simp only [evalBinOp, Except.ok.injEq] at hoph; subst hoph
  obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hr4
  obtain ⟨lx, rx, _, hlx, hrx, heqxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨r1, r2, _, hr1_, hr2_, hop⟩ := evalExpr_binary_inv hrx
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1_ rfl
  obtain ⟨m1, m2, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv hr2_
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  simp only [MutValue.field.injEq] at heqxy
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  refine ⟨rfl, rfl, n0 + 256 * n1, n2 + 256 * n3, by omega, by omega, ?_, ?_⟩
  · rw [heqxy]; push_cast; ring
  · push_cast; rfl

/-- `p_range31` verifies `∃ n < rcLimit, x = (n : F)` and leaves `(heap, ram)` unchanged. -/
theorem range31_sound {prog : MutProgram F} (hp : HasPrims prog)
    {x : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_range31" [.field x] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧
      ∃ n : Nat, n < rcLimit ∧ x = (n : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn range31 (by simp [primFunctions])) hev
  simp only [range31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨b0, b1, b2, b3, hrest⟩ := evalExpr_hint4_inv hbody key_var_preserves
  obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, _, _, hv0, hv1, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, n0, n1, hn0, hn1, hb0, hb1⟩ := u8_pair_range_sound hp hfn0
  simp only [MutValue.field.injEq] at hb0 hb1; subst hb0; subst hb1
  obtain ⟨_, _, hc2, hrest3⟩ := evalExpr_seq_inv hrest1
  obtain ⟨_, _, hv2, hfn2⟩ := evalExpr_call1_inv hc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, _, n2, hn2, hb2⟩ := u8_range_sound hp hfn2
  simp only [MutValue.field.injEq] at hb2; subst hb2
  obtain ⟨_, _, hc3, hrest4⟩ := evalExpr_seq_inv hrest3
  obtain ⟨_, _, hv3, hfn3⟩ := evalExpr_call1_inv hc3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, _, n3, hn3, hb3⟩ := u7_range_sound hp hfn3
  simp only [MutValue.field.injEq] at hb3; subst hb3
  obtain ⟨lx, rx, _, hlx, hrx, heqxy, rfl⟩ := evalExpr_assertEq_inv hrest4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, hst⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrx
  cases hst
  simp only [MutValue.field.injEq] at heqxy
  refine ⟨rfl, rfl, rfl, n0 + 256 * n1 + 65536 * n2 + 16777216 * n3, ?_, ?_⟩
  · unfold rcLimit; omega
  · rw [heqxy]; push_cast; ring

/-- `p_range32` verifies `∃ n < limbLimit, x = (n : F)` and leaves `(heap, ram)` unchanged. -/
theorem range32_sound {prog : MutProgram F} (hp : HasPrims prog)
    {x : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_range32" [.field x] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧
      ∃ n : Nat, n < limbLimit ∧ x = (n : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn range32 (by simp [primFunctions])) hev
  simp only [range32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨b0, b1, b2, b3, hrest⟩ := evalExpr_hint4_inv hbody key_var_preserves
  obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, _, _, hv0, hv1, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, n0, n1, hn0, hn1, hb0, hb1⟩ := u8_pair_range_sound hp hfn0
  simp only [MutValue.field.injEq] at hb0 hb1; subst hb0; subst hb1
  obtain ⟨_, _, hc2, hrest3⟩ := evalExpr_seq_inv hrest1
  obtain ⟨_, _, _, _, hv2, hv3, hfn2⟩ := evalExpr_call2_inv hc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, _, n2, n3, hn2, hn3, hb2, hb3⟩ := u8_pair_range_sound hp hfn2
  simp only [MutValue.field.injEq] at hb2 hb3; subst hb2; subst hb3
  obtain ⟨lx, rx, _, hlx, hrx, heqxy, rfl⟩ := evalExpr_assertEq_inv hrest3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, hst⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrx
  cases hst
  simp only [MutValue.field.injEq] at heqxy
  refine ⟨rfl, rfl, rfl, n0 + 256 * n1 + 65536 * n2 + 16777216 * n3, ?_, ?_⟩
  · unfold limbLimit; omega
  · rw [heqxy]; push_cast; ring

/-- Reusable inversion for the 3-check division-by-power-of-two pattern used in
`p_u64_shr_k` and `p_u64_shl_k`: verifies `r < p`, `q < 2^32`, and `x = r + q * p`
in `Nat` (since `r + q * p < 2^63 = castBound` whenever `1 ≤ p ≤ 2^31`), concluding
`vr = (x % p : F)` and `vq = (x / p : F)`. -/
private theorem evalExpr_divpow_check_inv {prog : MutProgram F} (hp : HasPrims prog)
    (sc : SmallCast F) {loc : MutEnvironment F Nat}
    {xVar pVar rVar qVar : String} {a : Aiur.Assertion} {cont : MutExpr F}
    {x p : Nat} (hx : x < 2 ^ 32) (hp1 : 1 ≤ p) (hpMax : p ≤ 2 ^ 31)
    {vr vq : F} {s s' : MutStore F} {res : MutSourceValue F}
    (hlx : loc.find? (·.1 == xVar) = some (xVar, .field (x : F)))
    (hlp : loc.find? (·.1 == pVar) = some (pVar, .field (p : F)))
    (hlr : loc.find? (·.1 == rVar) = some (rVar, .field vr))
    (hlq : loc.find? (·.1 == qVar) = some (qVar, .field vq))
    (h : EvalExpr prog loc
      (.letValue .wildcard (.call "p_range32" [.var rVar])
        (.letValue .wildcard
          (.call "p_range32"
            [.binary .sub (.binary .sub (.var pVar) (.literal ((1 : Nat) : F))) (.var rVar)])
          (.letValue .wildcard (.call "p_range32" [.var qVar])
            (.letValue .wildcard
              (.assertEq a (.var xVar) (.binary .add (.var rVar) (.binary .mul (.var qVar) (.var pVar))))
              cont)))) s res s') :
    vr = ((x % p : Nat) : F) ∧ vq = ((x / p : Nat) : F) ∧
      EvalExpr prog loc cont s res s' := by
  obtain ⟨_, _, hcr, h1⟩ := evalExpr_seq_inv h
  obtain ⟨_, _, hvr, hfr⟩ := evalExpr_call1_inv hcr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr hlr
  obtain ⟨rfl, _, rN, hrN, hrEq⟩ := evalFn_store_eq (range32_sound hp) hfr
  obtain ⟨_, _, hcd, h2⟩ := evalExpr_seq_inv h1
  obtain ⟨_, _, hvd, hfd⟩ := evalExpr_call1_inv hcd
  obtain ⟨_, _, _, hsub1, hr_e, hop2⟩ := evalExpr_binary_inv hvd
  obtain ⟨_, _, _, hp_e, hlit1, hop1⟩ := evalExpr_binary_inv hsub1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp_e hlp
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hlit1
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr_e hlr
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  obtain ⟨rfl, _, dN, hdN, hdEq⟩ := evalFn_store_eq (range32_sound hp) hfd
  have hrLtP : rN < p := by
    have hsum : ((rN + dN + 1 : Nat) : F) = (p : F) := by
      push_cast; rw [← hrEq, ← hdEq]; ring
    have hnat : rN + dN + 1 = p :=
      sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega) hsum
    omega
  obtain ⟨_, _, hcq, h3⟩ := evalExpr_seq_inv h2
  obtain ⟨_, _, hvq, hfq⟩ := evalExpr_call1_inv hcq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvq hlq
  obtain ⟨rfl, _, qN, hqN, hqEq⟩ := evalFn_store_eq (range32_sound hp) hfq
  obtain ⟨_, _, hass, hcont⟩ := evalExpr_seq_inv h3
  obtain ⟨_, _, _, hx_e, hrhs_e, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx_e hlx
  obtain ⟨_, _, _, hrr, hqm, hopa⟩ := evalExpr_binary_inv hrhs_e
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrr hlr
  obtain ⟨_, _, _, hqq, hpp, hopm⟩ := evalExpr_binary_inv hqm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hqq hlq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpp hlp
  simp only [evalBinOp, Except.ok.injEq] at hopm; subst hopm
  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
  simp only [MutValue.field.injEq] at hxy
  have hmulBound : qN * p ≤ (2 ^ 32 - 1) * 2 ^ 31 :=
    Nat.mul_le_mul (by unfold limbLimit at hqN; omega) hpMax
  have hnat : x = rN + qN * p := by
    apply sc.inj (by unfold castBound; omega) (by unfold castBound; omega)
    rw [hxy, hrEq, hqEq]; push_cast; ring
  have hmod : x % p = rN := by
    rw [hnat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLtP]
  have hdiv : x / p = qN := by
    rw [hnat, Nat.add_mul_div_right _ _ (by omega : 0 < p), Nat.div_eq_of_lt hrLtP, Nat.zero_add]
  exact ⟨by rw [hmod, hrEq], by rw [hdiv, hqEq], hcont⟩

theorem p_add31_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_add31" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a + b < rcLimit ∧ res = .field ((a + b : Nat) : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pAdd31 (by simp [primFunctions])) hev
  simp only [pAdd31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, _, hval, hrest⟩ := evalExpr_letBind_inv hbody
  obtain ⟨xa, xb, _, hxa, hxb, hop⟩ := evalExpr_binary_inv hval
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxa rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxb rfl
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  obtain ⟨_, _, hcall, hret⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvs, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvs rfl
  obtain ⟨rfl, rfl, _, n, hn, hcast⟩ := range31_sound hp hf31
  have heq : a + b = n := sc.inj (by unfold rcLimit castBound at *; omega)
    (by unfold rcLimit castBound at *; omega) (by push_cast; exact hcast)
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
  cases hst
  exact ⟨rfl, rfl, by omega, by push_cast; rfl⟩

theorem p_sub31_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_sub31" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a - b < rcLimit ∧ res = .field ((a - b : Nat) : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pSub31 (by simp [primFunctions])) hev
  simp only [pSub31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨lt, diff, hrest⟩ := evalExpr_hint2_inv hbody key_tuple2_var_preserves
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, rfl, _, d, hd, rfl⟩ := range31_sound hp hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlt0 : ((0 : Nat) : F) = lt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
      obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
      obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      simp only [MutValue.field.injEq] at hxy
      have hnat : a = b + d := sc.inj (by unfold rcLimit castBound at *; omega)
        (by unfold rcLimit castBound at *; omega) (by push_cast; exact hxy)
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
      cases hst
      exact ⟨rfl, rfl, by omega, by rw [show a - b = d by omega]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt0)] at hsel
      by_cases hlt1 : ((1 : Nat) : F) = lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt1)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
        obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
        simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
        simp only [MutValue.field.injEq] at hxy
        have hnat : b = a + 1 + d := sc.inj (by unfold rcLimit castBound at *; omega)
          (by unfold rcLimit castBound at *; omega) (by push_cast; simpa using hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
        cases hst
        exact ⟨rfl, rfl, by unfold rcLimit; omega, by rw [show a - b = 0 by omega]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1)] at hsel
        cases hsel

theorem p_blt31_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_blt31" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ boolToNat (decide (a < b)) < rcLimit ∧
      res = .field ((boolToNat (decide (a < b)) : Nat) : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pBlt31 (by simp [primFunctions])) hev
  simp only [pBlt31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨lt, diff, hrest⟩ := evalExpr_hint2_inv hbody key_tuple2_var_preserves
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, rfl, _, d, hd, rfl⟩ := range31_sound hp hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlt0 : ((0 : Nat) : F) = lt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
      obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
      obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      simp only [MutValue.field.injEq] at hxy
      have hnat : a = b + d := sc.inj (by unfold rcLimit castBound at *; omega)
        (by unfold rcLimit castBound at *; omega) (by push_cast; exact hxy)
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
      cases hst
      have hdec : decide (a < b) = false := decide_eq_false (by omega)
      exact ⟨rfl, rfl, boolToNat_lt_rcLimit _, by simp [hdec, boolToNat]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt0)] at hsel
      by_cases hlt1 : ((1 : Nat) : F) = lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt1)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
        obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
        simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
        simp only [MutValue.field.injEq] at hxy
        have hnat : b = a + 1 + d := sc.inj (by unfold rcLimit castBound at *; omega)
          (by unfold rcLimit castBound at *; omega) (by push_cast; simpa using hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
        cases hst
        have hdec : decide (a < b) = true := decide_eq_true (by omega)
        exact ⟨rfl, rfl, boolToNat_lt_rcLimit _, by simp [hdec, boolToNat]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1)] at hsel
        cases hsel

/-- Extended `p_blt31` backward soundness allowing `a < 2^32` on the left when `b < 2^31`:
if `p_blt31(a, b)` succeeds, it still computes `boolToNat (decide (a < b))` exactly. -/
theorem p_blt31_sound_left_u32 {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < limbLimit) (hb : b < rcLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_blt31" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ boolToNat (decide (a < b)) < rcLimit ∧
      res = .field ((boolToNat (decide (a < b)) : Nat) : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pBlt31 (by simp [primFunctions])) hev
  simp only [pBlt31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨lt, diff, hrest⟩ := evalExpr_hint2_inv hbody key_tuple2_var_preserves
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, rfl, _, d, hd, rfl⟩ := range31_sound hp hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlt0 : ((0 : Nat) : F) = lt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
      obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
      obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      simp only [MutValue.field.injEq] at hxy
      have hnat : a = b + d := sc.inj (by unfold limbLimit castBound at *; omega)
        (by unfold rcLimit castBound at *; omega) (by push_cast; exact hxy)
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
      cases hst
      have hdec : decide (a < b) = false := decide_eq_false (by omega)
      exact ⟨rfl, rfl, boolToNat_lt_rcLimit _, by simp [hdec, boolToNat]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt0)] at hsel
      by_cases hlt1 : ((1 : Nat) : F) = lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt1)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
        obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
        simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
        simp only [MutValue.field.injEq] at hxy
        have hnat : b = a + 1 + d := sc.inj (by unfold rcLimit castBound at *; omega)
          (by unfold limbLimit rcLimit castBound at *; omega) (by push_cast; simpa using hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
        cases hst
        have hdec : decide (a < b) = true := decide_eq_true (by omega)
        exact ⟨rfl, rfl, boolToNat_lt_rcLimit _, by simp [hdec, boolToNat]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1)] at hsel
        cases hsel

theorem p_ble31_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_ble31" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ boolToNat (decide (a ≤ b)) < rcLimit ∧
      res = .field ((boolToNat (decide (a ≤ b)) : Nat) : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pBle31 (by simp [primFunctions])) hev
  simp only [pBle31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vgt, _, hcall, hret⟩ := evalExpr_letBind_inv hbody
  obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl, _, rfl⟩ := p_blt31_sound hp sc hb ha hfn
  obtain ⟨l, r, _, hl, hr, hop⟩ := evalExpr_binary_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq hr rfl
  cases hst
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  refine ⟨rfl, rfl, boolToNat_lt_rcLimit _, ?_⟩
  by_cases hle : a ≤ b
  · have hlt : ¬(b < a) := by omega
    simp [hle, hlt, boolToNat]
  · have hlt : b < a := by omega
    simp [hle, hlt, boolToNat]

theorem p_u64_of_field_sound {prog : MutProgram F} (hp : HasPrims prog)
    {x : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_of_field" [.field x] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ ∃ n : Nat, n < castBound ∧ x = (n : F) ∧
      ∃ lo hi : F, res = .tuple [.field lo, .field hi] ∧ U64Val lo hi n := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64OfField (by simp [primFunctions])) hev
  simp only [pU64OfField, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨lo, hi, hrest⟩ := evalExpr_hint2_inv hbody key_var_preserves
  obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, _, loN, hloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn0
  obtain ⟨_, _, hc1, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, hiN, hhiN, rfl⟩ := evalFn_store_eq (range31_sound hp) hfn1
  obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hrest2
  obtain ⟨lx, rx, _, hlx, hrx, heqxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
  obtain ⟨m1, m2, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv hr2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  simp only [MutValue.field.injEq] at heqxy
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  refine ⟨rfl, rfl, loN + 2 ^ 32 * hiN, ?_, ?_, (loN : F), (hiN : F), rfl,
    U64Val.recombine hloN (by unfold rcLimit at hhiN; omega)⟩
  · unfold limbLimit rcLimit castBound at *; omega
  · rw [heqxy]; push_cast; ring

theorem p_u64_of_field_sound_eq {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {n : Nat} (hn : n < castBound)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_of_field" [.field (n : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ lo hi : F, res = .tuple [.field lo, .field hi] ∧ U64Val lo hi n := by
  obtain ⟨rfl, rfl, m, hm, hcast, lo, hi, rfl, hu⟩ := p_u64_of_field_sound hp hev
  obtain rfl : n = m := sc.inj hn hm hcast
  exact ⟨rfl, rfl, lo, hi, rfl, hu⟩

theorem p_field_of_u64_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {lo hi : F} {n : Nat} (hn : U64Val lo hi n)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_field_of_u64" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ n < castBound ∧ res = .field (n : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pFieldOfU64 (by simp [primFunctions])) hev
  simp only [pFieldOfU64, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, hcall, hret⟩ := evalExpr_seq_inv hbody
  obtain ⟨_, _, hvhi, hfn⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvhi rfl
  obtain ⟨rfl, rfl, _, hiN, hhiN, hhiEq⟩ := range31_sound hp hfn
  have hhiNat : n / 2 ^ 32 = hiN :=
    sc.inj (by have := hn.hi_lt; unfold castBound; omega)
      (by unfold rcLimit castBound at *; omega) (hn.2.2.symm.trans hhiEq)
  obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
  obtain ⟨m1, m2, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv hr2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq hm2 rfl
  cases hst
  simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  refine ⟨rfl, rfl, by unfold rcLimit castBound at *; omega, ?_⟩
  congr 1
  rw [hn.2.1, hn.2.2]
  have hrec : n % 2 ^ 32 + 4294967296 * (n / 2 ^ 32) = n := by omega
  conv_rhs => rw [← hrec]
  push_cast
  ring

private theorem evalExpr_match_tuple2_zero_inv {prog : MutProgram F} {loc : MutEnvironment F Nat}
    {xVar yVar : String} {x y : F} {arm0 arm1 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (hx : loc.find? (·.1 == xVar) = some (xVar, .field x))
    (hy : loc.find? (·.1 == yVar) = some (yVar, .field y))
    (h : EvalExpr prog loc
      (.matchValue (.tuple [.var xVar, .var yVar])
        [(.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F)], arm0),
         (.wildcard, arm1)]) s res s') :
    (x = ((0 : Nat) : F) ∧ y = ((0 : Nat) : F) ∧ EvalExpr prog loc arm0 s res s') ∨
    (¬(x = ((0 : Nat) : F) ∧ y = ((0 : Nat) : F)) ∧ EvalExpr prog loc arm1 s res s') := by
  cases h with
  | matchValue hscrut hsel hbr =>
    obtain ⟨_, _, _, h1, h2, rfl⟩ := evalExpr_tuple2_inv hscrut
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 hx
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 hy
    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure] at hsel
    by_cases hx0 : ((0 : Nat) : F) = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)] at hsel; dsimp only at hsel
      by_cases hy0 : ((0 : Nat) : F) = y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy0)] at hsel
        simp only [List.nil_append, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact Or.inl ⟨hx0.symm, hy0.symm, by simpa using hbr⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy0)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact Or.inr ⟨fun ⟨_, h⟩ => hy0 h.symm, by simpa using hbr⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact Or.inr ⟨fun ⟨h, _⟩ => hx0 h.symm, by simpa using hbr⟩

private theorem evalExpr_match_tuple3_zero_inv {prog : MutProgram F} {loc : MutEnvironment F Nat}
    {xVar yVar zVar : String} {x y z : F} {arm0 arm1 : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (hx : loc.find? (·.1 == xVar) = some (xVar, .field x))
    (hy : loc.find? (·.1 == yVar) = some (yVar, .field y))
    (hz : loc.find? (·.1 == zVar) = some (zVar, .field z))
    (h : EvalExpr prog loc
      (.matchValue (.tuple [.var xVar, .var yVar, .var zVar])
        [(.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F)], arm0),
         (.wildcard, arm1)]) s res s') :
    (x = ((0 : Nat) : F) ∧ y = ((0 : Nat) : F) ∧ z = ((0 : Nat) : F) ∧
      EvalExpr prog loc arm0 s res s') ∨
    (¬(x = ((0 : Nat) : F) ∧ y = ((0 : Nat) : F) ∧ z = ((0 : Nat) : F)) ∧
      EvalExpr prog loc arm1 s res s') := by
  cases h with
  | matchValue hscrut hsel hbr =>
    obtain ⟨_, _, _, _, _, h1, h2, h3, rfl⟩ := evalExpr_tuple3_inv hscrut
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 hx
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 hy
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 hz
    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure] at hsel
    by_cases hx0 : ((0 : Nat) : F) = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)] at hsel; dsimp only at hsel
      by_cases hy0 : ((0 : Nat) : F) = y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy0)] at hsel; dsimp only at hsel
        by_cases hz0 : ((0 : Nat) : F) = z
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hz0)] at hsel
          simp only [List.nil_append, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact Or.inl ⟨hx0.symm, hy0.symm, hz0.symm, by simpa using hbr⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hz0)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact Or.inr ⟨fun ⟨_, _, h⟩ => hz0 h.symm, by simpa using hbr⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy0)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact Or.inr ⟨fun ⟨_, h, _⟩ => hy0 h.symm, by simpa using hbr⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact Or.inr ⟨fun ⟨h, _, _⟩ => hx0 h.symm, by simpa using hbr⟩

/-! ### Group B Soundness: Core 64-Bit `(lo, hi)` Primitives -/

theorem p_u64_add_c_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_add_c"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F,
        res = .tuple [.field r_lo, .field r_hi,
                      .field ((if a + b < 2 ^ 64 then 0 else 1 : Nat) : F)] ∧
        U64Val r_lo r_hi ((a + b) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64AddC (by simp [primFunctions])) hev
  simp only [pU64AddC, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  rcases evalExpr_match_tuple2_zero_inv rfl rfl hbody with ⟨ha0F, hb0F, hfast⟩ | ⟨_, hbody⟩
  · have haHi0 : a / 2 ^ 32 = 0 :=
      sc.inj (by have := ha.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (ha.2.2.symm.trans ha0F)
    have hbHi0 : b / 2 ^ 32 = 0 :=
      sc.inj (by have := hb.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (hb.2.2.symm.trans hb0F)
    obtain ⟨r_lo, c_lo, hrest⟩ := evalExpr_hint4_first2_inv hfast key_tuple4_var_preserves
    obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
    obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
    obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn0
    obtain ⟨_, _, hass0, hrest2⟩ := evalExpr_seq_inv hrest1
    obtain ⟨lx0, rx0, _, hlx0, hrx0, heq0, _⟩ := evalExpr_assertEq_inv hass0
    obtain ⟨ml0, mr0, _, hml0, hmr0, hmop0⟩ := evalExpr_binary_inv hlx0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml0 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr0 rfl
    simp only [evalBinOp, Except.ok.injEq] at hmop0; subst hmop0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx0 rfl
    simp only [MutValue.field.injEq] at heq0
    obtain ⟨cloN, hcloN, rfl⟩ := field_bool_of_sq heq0
    obtain ⟨_, _, hass2, hret⟩ := evalExpr_seq_inv hrest2
    obtain ⟨lx2, rx2, _, hlx2, hrx2, heq2, _⟩ := evalExpr_assertEq_inv hass2
    obtain ⟨l2a, l2b, _, hl2a, hl2b, hop2l⟩ := evalExpr_binary_inv hlx2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2a rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2b rfl
    simp only [evalBinOp, Except.ok.injEq] at hop2l; subst hop2l
    obtain ⟨r2a, r2b, _, hr2a, hr2b, hop2r⟩ := evalExpr_binary_inv hrx2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2a rfl
    obtain ⟨m2a, m2b, _, hm2a, hm2b, hmop2⟩ := evalExpr_binary_inv hr2b
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2a
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2b rfl
    simp only [evalBinOp, Except.ok.injEq] at hmop2; subst hmop2
    simp only [evalBinOp, Except.ok.injEq] at hop2r; subst hop2r
    simp only [MutValue.field.injEq] at heq2
    obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hret
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
    cases hst
    have hloNat : a % 2 ^ 32 + b % 2 ^ 32 = rloN + 2 ^ 32 * cloN := by
      apply sc.inj (by have := ha.lo_lt; have := hb.lo_lt; unfold castBound; omega)
        (by unfold limbLimit castBound at *; omega)
      rw [ha.2.1, hb.2.1] at heq2; push_cast; simpa using heq2
    have hsumLt : a + b < 2 ^ 64 := by omega
    have hmod : (a + b) % 2 ^ 64 = rloN + 2 ^ 32 * cloN := by omega
    refine ⟨rfl, rfl, (rloN : F), (cloN : F), by simp only [hsumLt, ↓reduceIte], ?_⟩
    rw [hmod]; exact U64Val.recombine hrloN (by omega)
  obtain ⟨r_lo, c_lo, r_hi, c_hi, hrest⟩ := evalExpr_hint4_inv hbody key_tuple4_var_preserves
  obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn0
  obtain ⟨_, _, hc1, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, rhiN, hrhiN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn1
  obtain ⟨_, _, hass0, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨lx0, rx0, _, hlx0, hrx0, heq0, _⟩ := evalExpr_assertEq_inv hass0
  obtain ⟨ml0, mr0, _, hml0, hmr0, hmop0⟩ := evalExpr_binary_inv hlx0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml0 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr0 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop0; subst hmop0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx0 rfl
  simp only [MutValue.field.injEq] at heq0
  obtain ⟨cloN, hcloN, rfl⟩ := field_bool_of_sq heq0
  obtain ⟨_, _, hass1, hrest4⟩ := evalExpr_seq_inv hrest3
  obtain ⟨lx1, rx1, _, hlx1, hrx1, heq1, _⟩ := evalExpr_assertEq_inv hass1
  obtain ⟨ml1, mr1, _, hml1, hmr1, hmop1⟩ := evalExpr_binary_inv hlx1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop1; subst hmop1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx1 rfl
  simp only [MutValue.field.injEq] at heq1
  obtain ⟨chiN, hchiN, rfl⟩ := field_bool_of_sq heq1
  obtain ⟨_, _, hass2, hrest5⟩ := evalExpr_seq_inv hrest4
  obtain ⟨lx2, rx2, _, hlx2, hrx2, heq2, _⟩ := evalExpr_assertEq_inv hass2
  obtain ⟨l2a, l2b, _, hl2a, hl2b, hop2l⟩ := evalExpr_binary_inv hlx2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2a rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2b rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2l; subst hop2l
  obtain ⟨r2a, r2b, _, hr2a, hr2b, hop2r⟩ := evalExpr_binary_inv hrx2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2a rfl
  obtain ⟨m2a, m2b, _, hm2a, hm2b, hmop2⟩ := evalExpr_binary_inv hr2b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop2; subst hmop2
  simp only [evalBinOp, Except.ok.injEq] at hop2r; subst hop2r
  simp only [MutValue.field.injEq] at heq2
  obtain ⟨_, _, hass3, hret⟩ := evalExpr_seq_inv hrest5
  obtain ⟨lx3, rx3, _, hlx3, hrx3, heq3, _⟩ := evalExpr_assertEq_inv hass3
  obtain ⟨l3a, l3c, _, hl3a, hl3c, hop3l⟩ := evalExpr_binary_inv hlx3
  obtain ⟨l3aa, l3ab, _, hl3aa, hl3ab, hop3ll⟩ := evalExpr_binary_inv hl3a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl3aa rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl3ab rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3ll; subst hop3ll
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl3c rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3l; subst hop3l
  obtain ⟨r3a, r3b, _, hr3a, hr3b, hop3r⟩ := evalExpr_binary_inv hrx3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr3a rfl
  obtain ⟨m3a, m3b, _, hm3a, hm3b, hmop3⟩ := evalExpr_binary_inv hr3b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm3a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop3; subst hmop3
  simp only [evalBinOp, Except.ok.injEq] at hop3r; subst hop3r
  simp only [MutValue.field.injEq] at heq3
  obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht3 rfl
  cases hst
  have hloNat : a % 2 ^ 32 + b % 2 ^ 32 = rloN + 2 ^ 32 * cloN := by
    apply sc.inj (by have := ha.lo_lt; have := hb.lo_lt; unfold castBound; omega)
      (by unfold limbLimit castBound at *; omega)
    rw [ha.2.1, hb.2.1] at heq2
    push_cast; simpa using heq2
  have hhiNat : a / 2 ^ 32 + b / 2 ^ 32 + cloN = rhiN + 2 ^ 32 * chiN := by
    apply sc.inj (by have := ha.hi_lt; have := hb.hi_lt; unfold castBound; omega)
      (by unfold limbLimit castBound at *; omega)
    rw [ha.2.2, hb.2.2] at heq3
    push_cast; simpa using heq3
  have htotal : a + b = (rloN + 2 ^ 32 * rhiN) + 2 ^ 64 * chiN := by
    have ha1 := ha.1; have hb1 := hb.1; omega
  have hrLt : rloN + 2 ^ 32 * rhiN < 2 ^ 64 := by unfold limbLimit at *; omega
  have hmod : (a + b) % 2 ^ 64 = rloN + 2 ^ 32 * rhiN := by omega
  have hcarry : chiN = if a + b < 2 ^ 64 then 0 else 1 := by
    split_ifs <;> omega
  refine ⟨rfl, rfl, (rloN : F), (rhiN : F), by rw [hcarry], ?_⟩
  rw [hmod]
  exact U64Val.recombine hrloN hrhiN

theorem p_add_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_add"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a + b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a + b)) ∧
      IxCC.Lam.Prim.sem .natAdd [a, b] = some (.nat (a + b)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pAdd (by simp [primFunctions])) hev
  simp only [pAdd, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hrest⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, hu⟩ := p_u64_add_c_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat
  subst hpat
  obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hrest
  obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx
  simp only [MutValue.field.injEq] at hxy
  have hc0 : (if a + b < 2 ^ 64 then 0 else 1) = 0 :=
    sc.inj (by split_ifs <;> unfold castBound <;> omega) (by unfold castBound; omega) hxy
  have hlt : a + b < 2 ^ 64 := by
    split at hc0
    · assumption
    · omega
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  rw [Nat.mod_eq_of_lt hlt] at hu
  exact ⟨rfl, rfl, hlt, ⟨r_lo, r_hi, rfl, hu⟩, rfl⟩

theorem p_u64_sub_b_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_sub_b"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F,
        res = .tuple [.field r_lo, .field r_hi,
                      .field ((if a < b then 1 else 0 : Nat) : F)] ∧
        U64Val r_lo r_hi (if a < b then 2 ^ 64 + a - b else a - b) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64SubB (by simp [primFunctions])) hev
  simp only [pU64SubB, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  rcases evalExpr_match_tuple2_zero_inv rfl rfl hbody with ⟨ha0F, hb0F, hfast⟩ | ⟨_, hbody⟩
  · have haHi0 : a / 2 ^ 32 = 0 :=
      sc.inj (by have := ha.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (ha.2.2.symm.trans ha0F)
    have hbHi0 : b / 2 ^ 32 = 0 :=
      sc.inj (by have := hb.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (hb.2.2.symm.trans hb0F)
    obtain ⟨r_lo, br0, hrest⟩ := evalExpr_hint4_first2_inv hfast key_tuple4_var_preserves
    obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
    obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
    obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn0
    obtain ⟨_, _, hass0, hrest2⟩ := evalExpr_seq_inv hrest1
    obtain ⟨lx0, rx0, _, hlx0, hrx0, heq0, _⟩ := evalExpr_assertEq_inv hass0
    obtain ⟨ml0, mr0, _, hml0, hmr0, hmop0⟩ := evalExpr_binary_inv hlx0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml0 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr0 rfl
    simp only [evalBinOp, Except.ok.injEq] at hmop0; subst hmop0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx0 rfl
    simp only [MutValue.field.injEq] at heq0
    obtain ⟨br0N, hbr0N, rfl⟩ := field_bool_of_sq heq0
    obtain ⟨_, _, hass2, hret⟩ := evalExpr_seq_inv hrest2
    obtain ⟨lx2, rx2, _, hlx2, hrx2, heq2, _⟩ := evalExpr_assertEq_inv hass2
    obtain ⟨l2a, l2b, _, hl2a, hl2b, hop2l⟩ := evalExpr_binary_inv hlx2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2a rfl
    obtain ⟨m2a, m2b, _, hm2a, hm2b, hmop2⟩ := evalExpr_binary_inv hl2b
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2a
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2b rfl
    simp only [evalBinOp, Except.ok.injEq] at hmop2; subst hmop2
    simp only [evalBinOp, Except.ok.injEq] at hop2l; subst hop2l
    obtain ⟨r2a, r2b, _, hr2a, hr2b, hop2r⟩ := evalExpr_binary_inv hrx2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2a rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2b rfl
    simp only [evalBinOp, Except.ok.injEq] at hop2r; subst hop2r
    simp only [MutValue.field.injEq] at heq2
    obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hret
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
    obtain ⟨_, _, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv ht2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2
    simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht3 rfl
    cases hst
    have hloNat : a % 2 ^ 32 + 2 ^ 32 * br0N = b % 2 ^ 32 + rloN := by
      apply sc.inj (by have := ha.lo_lt; unfold castBound; omega)
        (by have := hb.lo_lt; unfold limbLimit castBound at *; omega)
      rw [ha.2.1, hb.2.1] at heq2; push_cast; simpa using heq2
    have hbr : br0N = if a < b then 1 else 0 := by unfold limbLimit at hrloN; split_ifs <;> omega
    have hrEq : rloN + 2 ^ 32 * (br0N * 4294967295) =
        if a < b then 2 ^ 64 + a - b else a - b := by
      unfold limbLimit at hrloN; split_ifs <;> omega
    refine ⟨rfl, rfl, (rloN : F), ((br0N * 4294967295 : Nat) : F),
      by rw [hbr]; push_cast; rfl, ?_⟩
    rw [← hrEq]; exact U64Val.recombine hrloN (by omega)
  obtain ⟨r_lo, br0, r_hi, br1, hrest⟩ := evalExpr_hint4_inv hbody key_tuple4_var_preserves
  obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn0
  obtain ⟨_, _, hc1, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, rhiN, hrhiN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfn1
  obtain ⟨_, _, hass0, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨lx0, rx0, _, hlx0, hrx0, heq0, _⟩ := evalExpr_assertEq_inv hass0
  obtain ⟨ml0, mr0, _, hml0, hmr0, hmop0⟩ := evalExpr_binary_inv hlx0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml0 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr0 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop0; subst hmop0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx0 rfl
  simp only [MutValue.field.injEq] at heq0
  obtain ⟨br0N, hbr0N, rfl⟩ := field_bool_of_sq heq0
  obtain ⟨_, _, hass1, hrest4⟩ := evalExpr_seq_inv hrest3
  obtain ⟨lx1, rx1, _, hlx1, hrx1, heq1, _⟩ := evalExpr_assertEq_inv hass1
  obtain ⟨ml1, mr1, _, hml1, hmr1, hmop1⟩ := evalExpr_binary_inv hlx1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hml1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop1; subst hmop1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx1 rfl
  simp only [MutValue.field.injEq] at heq1
  obtain ⟨br1N, hbr1N, rfl⟩ := field_bool_of_sq heq1
  obtain ⟨_, _, hass2, hrest5⟩ := evalExpr_seq_inv hrest4
  obtain ⟨lx2, rx2, _, hlx2, hrx2, heq2, _⟩ := evalExpr_assertEq_inv hass2
  obtain ⟨l2a, l2b, _, hl2a, hl2b, hop2l⟩ := evalExpr_binary_inv hlx2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2a rfl
  obtain ⟨m2a, m2b, _, hm2a, hm2b, hmop2⟩ := evalExpr_binary_inv hl2b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop2; subst hmop2
  simp only [evalBinOp, Except.ok.injEq] at hop2l; subst hop2l
  obtain ⟨r2a, r2b, _, hr2a, hr2b, hop2r⟩ := evalExpr_binary_inv hrx2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2a rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2b rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2r; subst hop2r
  simp only [MutValue.field.injEq] at heq2
  obtain ⟨_, _, hass3, hret⟩ := evalExpr_seq_inv hrest5
  obtain ⟨lx3, rx3, _, hlx3, hrx3, heq3, _⟩ := evalExpr_assertEq_inv hass3
  obtain ⟨l3a, l3b, _, hl3a, hl3b, hop3l⟩ := evalExpr_binary_inv hlx3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl3a rfl
  obtain ⟨m3a, m3b, _, hm3a, hm3b, hmop3⟩ := evalExpr_binary_inv hl3b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm3a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop3; subst hmop3
  simp only [evalBinOp, Except.ok.injEq] at hop3l; subst hop3l
  obtain ⟨r3a, r3c, _, hr3a, hr3c, hop3r⟩ := evalExpr_binary_inv hrx3
  obtain ⟨r3aa, r3ab, _, hr3aa, hr3ab, hop3rl⟩ := evalExpr_binary_inv hr3a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr3aa rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr3ab rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3rl; subst hop3rl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr3c rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3r; subst hop3r
  simp only [MutValue.field.injEq] at heq3
  obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht3 rfl
  cases hst
  have hloNat : a % 2 ^ 32 + 2 ^ 32 * br0N = b % 2 ^ 32 + rloN := by
    apply sc.inj (by have := ha.lo_lt; unfold castBound; omega)
      (by have := hb.lo_lt; unfold limbLimit castBound at *; omega)
    rw [ha.2.1, hb.2.1] at heq2
    push_cast; simpa using heq2
  have hhiNat : a / 2 ^ 32 + 2 ^ 32 * br1N = b / 2 ^ 32 + br0N + rhiN := by
    apply sc.inj (by have := ha.hi_lt; unfold castBound; omega)
      (by have := hb.hi_lt; unfold limbLimit castBound at *; omega)
    rw [ha.2.2, hb.2.2] at heq3
    push_cast; simpa using heq3
  have htotal : a + 2 ^ 64 * br1N = b + (rloN + 2 ^ 32 * rhiN) := by
    have ha1 := ha.1; have hb1 := hb.1; omega
  have hrLt : rloN + 2 ^ 32 * rhiN < 2 ^ 64 := by unfold limbLimit at *; omega
  have hbr : br1N = if a < b then 1 else 0 := by split_ifs <;> omega
  have hrEq : rloN + 2 ^ 32 * rhiN = if a < b then 2 ^ 64 + a - b else a - b := by
    split_ifs <;> omega
  refine ⟨rfl, rfl, (rloN : F), (rhiN : F), by rw [hbr], ?_⟩
  rw [← hrEq]
  exact U64Val.recombine hrloN hrhiN

theorem p_sub_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_sub"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a - b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a - b)) ∧
      IxCC.Lam.Prim.sem .natSub [a, b] = some (.nat (a - b)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pSub (by simp [primFunctions])) hev
  simp only [pSub, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hmatch⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, hu⟩ := p_u64_sub_b_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat
  subst hpat
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte] at hsel hu
      have hne : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
      simp only [hne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
      cases hst
      have hsub0 : a - b = 0 := by omega
      exact ⟨rfl, rfl, by unfold natLimit; omega,
        ⟨((0 : Nat) : F), ((0 : Nat) : F), rfl, by rw [hsub0]; exact U64Val.zero⟩, rfl⟩
    · simp only [hlt, ↓reduceIte] at hsel hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
      cases hst
      exact ⟨rfl, rfl, hu.1, ⟨r_lo, r_hi, rfl, hu⟩, rfl⟩

set_option maxHeartbeats 600000 in
theorem p_u64_mul_w_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_mul_w"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F,
        res = .tuple [.field r_lo, .field r_hi,
                      .field ((if a * b < 2 ^ 64 then 0 else 1 : Nat) : F)] ∧
        U64Val r_lo r_hi ((a * b) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64MulW (by simp [primFunctions])) hev
  simp only [pU64MulW, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  rcases evalExpr_match_tuple2_zero_inv rfl rfl hbody with ⟨ha0F, hb0F, hfast⟩ | ⟨_, hbody⟩
  · have haHi0 : a / 2 ^ 32 = 0 :=
      sc.inj (by have := ha.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (ha.2.2.symm.trans ha0F)
    have hbHi0 : b / 2 ^ 32 = 0 :=
      sc.inj (by have := hb.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (hb.2.2.symm.trans hb0F)
    obtain ⟨_, _, _, hc0, hp0, hr0⟩ := evalExpr_letTuple_inv hfast
    obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
    obtain ⟨rfl, a0, a1, ha0, ha1, haloEq, hres0⟩ := evalFn_store_eq (p_split16_sound hp) hfn0
    simp only [MutValue.tuple.injEq] at hres0; subst hres0
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
      List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
    obtain ⟨_, _, _, hc2, hp2, hr2⟩ := evalExpr_letTuple_inv hr0
    obtain ⟨_, _, hv2, hfn2⟩ := evalExpr_call1_inv hc2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
    obtain ⟨rfl, b0, b1, hb0, hb1, hbloEq, hres2⟩ := evalFn_store_eq (p_split16_sound hp) hfn2
    simp only [MutValue.tuple.injEq] at hres2; subst hres2
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
      List.cons_append, List.nil_append, Option.some.injEq] at hp2; subst hp2
    obtain ⟨r_lo, k1, hr4⟩ := evalExpr_hint4_first2_inv hr2 key_tuple4_var_preserves
    obtain ⟨_, _, hcr0, hr5⟩ := evalExpr_seq_inv hr4
    obtain ⟨_, _, hvr0, hfr0⟩ := evalExpr_call1_inv hcr0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr0 rfl
    obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfr0
    obtain ⟨_, _, hck1, hr6⟩ := evalExpr_seq_inv hr5
    obtain ⟨_, _, hvk1, hfk1⟩ := evalExpr_call1_inv hck1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvk1 rfl
    obtain ⟨rfl, _, k1N, hk1N, rfl⟩ := evalFn_store_eq (range31_sound hp) hfk1
    obtain ⟨_, _, hd0, hr7⟩ := evalExpr_letBind_inv hr6
    obtain ⟨_, _, _, hx, hy, hop⟩ := evalExpr_binary_inv hd0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy rfl
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    obtain ⟨_, _, hd1, hr8⟩ := evalExpr_letBind_inv hr7
    obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv hd1
    obtain ⟨_, _, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv ha_
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
    simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
    obtain ⟨_, _, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv hb_
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
    simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    obtain ⟨_, _, hd2, hr9⟩ := evalExpr_letBind_inv hr8
    obtain ⟨_, _, _, hx3, hy3, hop3⟩ := evalExpr_binary_inv hd2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy3 rfl
    simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
    obtain ⟨_, _, hass0, hret⟩ := evalExpr_seq_inv hr9
    obtain ⟨lx0, rx0, _, hlx0, hrx0, heq0, _⟩ := evalExpr_assertEq_inv hass0
    obtain ⟨_, _, _, hl0a, hl0b, hop0l⟩ := evalExpr_binary_inv hlx0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl0a rfl
    obtain ⟨_, _, _, hm0a, hm0b, hmop0⟩ := evalExpr_binary_inv hl0b
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm0a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm0b rfl
    simp only [evalBinOp, Except.ok.injEq] at hmop0; subst hmop0
    simp only [evalBinOp, Except.ok.injEq] at hop0l; subst hop0l
    obtain ⟨_, _, _, hr0a, hr0b, hop0r⟩ := evalExpr_binary_inv hrx0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr0a rfl
    obtain ⟨_, _, _, hmr0a, hmr0b, hmopr0⟩ := evalExpr_binary_inv hr0b
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hmr0a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr0b rfl
    simp only [evalBinOp, Except.ok.injEq] at hmopr0; subst hmopr0
    simp only [evalBinOp, Except.ok.injEq] at hop0r; subst hop0r
    simp only [MutValue.field.injEq] at heq0
    obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hret
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
    obtain ⟨_, _, _, ht2a, ht2b, hop2⟩ := evalExpr_binary_inv ht2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2a rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2b rfl
    simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
    cases hst
    have halNat : a % 2 ^ 32 = a0 + 65536 * a1 :=
      sc.inj (by have := ha.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
        (ha.2.1.symm.trans haloEq)
    have hblNat : b % 2 ^ 32 = b0 + 65536 * b1 :=
      sc.inj (by have := hb.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
        (hb.2.1.symm.trans hbloEq)
    have hmul16 : ∀ x y, x < 2 ^ 16 → y < 2 ^ 16 → x * y < 2 ^ 32 := fun x y hx hy =>
      lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
    have hnd0 : a0 * b0 < 2 ^ 32 := hmul16 _ _ ha0 hb0
    have hnd1 : a0 * b1 + a1 * b0 < 2 * 2 ^ 32 := by
      have := hmul16 _ _ ha0 hb1; have := hmul16 _ _ ha1 hb0; omega
    have hc0Nat : a0 * b0 + 65536 * (a0 * b1 + a1 * b0) = rloN + 4294967296 * k1N := by
      apply sc.inj (by unfold castBound; omega) (by unfold limbLimit rcLimit castBound at *; omega)
      push_cast; simpa using heq0
    have hprod : a * b = rloN + 2 ^ 32 * (k1N + a1 * b1) := by
      have haEq : a = a0 + 65536 * a1 := by omega
      have hbEq : b = b0 + 65536 * b1 := by omega
      have h1 : a * b = (a0 * b0 + 65536 * (a0 * b1 + a1 * b0)) + 4294967296 * (a1 * b1) := by
        rw [haEq, hbEq]; ring
      rw [h1, hc0Nat]; ring
    have hlt64 : a * b < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (by omega : a < 2 ^ 32) (by omega : b < 2 ^ 32)) (by decide)
    have hrhiLt : k1N + a1 * b1 < 2 ^ 32 := by omega
    refine ⟨rfl, rfl, (rloN : F), ((k1N + a1 * b1 : Nat) : F),
      by simp only [hlt64, ↓reduceIte]; push_cast; rfl, ?_⟩
    rw [Nat.mod_eq_of_lt hlt64, hprod]
    exact U64Val.recombine hrloN hrhiLt
  -- Split a_lo -> (a0, a1)
  obtain ⟨vs0, bs0, _, hc0, hp0, hr0⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
  obtain ⟨rfl, a0, a1, ha0, ha1, haloEq, hres0⟩ := evalFn_store_eq (p_split16_sound hp) hfn0
  simp only [MutValue.tuple.injEq] at hres0; subst hres0
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
  -- Split a_hi -> (a2, a3)
  obtain ⟨vs1, bs1, _, hc1, hp1, hr1⟩ := evalExpr_letTuple_inv hr0
  obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, a2, a3, ha2, ha3, hahiEq, hres1⟩ := evalFn_store_eq (p_split16_sound hp) hfn1
  simp only [MutValue.tuple.injEq] at hres1; subst hres1
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
  -- Split b_lo -> (b0, b1)
  obtain ⟨vs2, bs2, _, hc2, hp2, hr2⟩ := evalExpr_letTuple_inv hr1
  obtain ⟨_, _, hv2, hfn2⟩ := evalExpr_call1_inv hc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, b0, b1, hb0, hb1, hbloEq, hres2⟩ := evalFn_store_eq (p_split16_sound hp) hfn2
  simp only [MutValue.tuple.injEq] at hres2; subst hres2
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp2; subst hp2
  -- Split b_hi -> (b2, b3)
  obtain ⟨vs3, bs3, _, hc3, hp3, hr3⟩ := evalExpr_letTuple_inv hr2
  obtain ⟨_, _, hv3, hfn3⟩ := evalExpr_call1_inv hc3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, b2, b3, hb2, hb3, hbhiEq, hres3⟩ := evalFn_store_eq (p_split16_sound hp) hfn3
  simp only [MutValue.tuple.injEq] at hres3; subst hres3
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp3; subst hp3
  -- Hint (r_lo, k1, r_hi, k2) + range checks
  obtain ⟨r_lo, k1, r_hi, k2, hr4⟩ := evalExpr_hint4_inv hr3 key_tuple4_var_preserves
  obtain ⟨_, _, hcr0, hr5⟩ := evalExpr_seq_inv hr4
  obtain ⟨_, _, hvr0, hfr0⟩ := evalExpr_call1_inv hcr0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr0 rfl
  obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfr0
  obtain ⟨_, _, hck1, hr6⟩ := evalExpr_seq_inv hr5
  obtain ⟨_, _, hvk1, hfk1⟩ := evalExpr_call1_inv hck1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvk1 rfl
  obtain ⟨rfl, _, k1N, hk1N, rfl⟩ := evalFn_store_eq (range31_sound hp) hfk1
  obtain ⟨_, _, hcr1, hr7⟩ := evalExpr_seq_inv hr6
  obtain ⟨_, _, hvr1, hfr1⟩ := evalExpr_call1_inv hcr1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr1 rfl
  obtain ⟨rfl, _, rhiN, hrhiN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfr1
  obtain ⟨_, _, hck2, hr8⟩ := evalExpr_seq_inv hr7
  obtain ⟨_, _, hvk2, hfk2⟩ := evalExpr_call1_inv hck2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvk2 rfl
  obtain ⟨rfl, _, k2N, hk2N, rfl⟩ := evalFn_store_eq (range31_sound hp) hfk2
  -- d0 = a0 * b0
  obtain ⟨vd0, _, hd0, hr9⟩ := evalExpr_letBind_inv hr8
  obtain ⟨_, _, _, hx, hy, hop⟩ := evalExpr_binary_inv hd0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy rfl
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  -- d1 = a0*b1 + a1*b0
  obtain ⟨vd1, _, hd1, hr10⟩ := evalExpr_letBind_inv hr9
  obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv hd1
  obtain ⟨_, _, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv ha_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨_, _, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv hb_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  -- d2 = a0*b2 + a1*b1 + a2*b0
  obtain ⟨vd2, _, hd2, hr11⟩ := evalExpr_letBind_inv hr10
  obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv hd2
  obtain ⟨_, _, _, ha1_, ha2_, hopa⟩ := evalExpr_binary_inv ha_
  obtain ⟨_, _, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv ha1_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨_, _, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv ha2_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
  obtain ⟨_, _, _, hx3, hy3, hop3⟩ := evalExpr_binary_inv hb_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy3 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  -- d3 = a0*b3 + a1*b2 + a2*b1 + a3*b0
  obtain ⟨vd3, _, hd3, hr12⟩ := evalExpr_letBind_inv hr11
  obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv hd3
  obtain ⟨_, _, _, haa_, hab_, hopa⟩ := evalExpr_binary_inv ha_
  obtain ⟨_, _, _, haaa_, haab_, hopaa⟩ := evalExpr_binary_inv haa_
  obtain ⟨_, _, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv haaa_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨_, _, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv haab_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  simp only [evalBinOp, Except.ok.injEq] at hopaa; subst hopaa
  obtain ⟨_, _, _, hx3, hy3, hop3⟩ := evalExpr_binary_inv hab_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy3 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
  obtain ⟨_, _, _, hx4, hy4, hop4⟩ := evalExpr_binary_inv hb_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx4 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy4 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop4; subst hop4
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  -- assertEq c0
  obtain ⟨_, _, hass0, hr13⟩ := evalExpr_seq_inv hr12
  obtain ⟨lx0, rx0, _, hlx0, hrx0, heq0, _⟩ := evalExpr_assertEq_inv hass0
  obtain ⟨_, _, _, hl0a, hl0b, hop0l⟩ := evalExpr_binary_inv hlx0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl0a rfl
  obtain ⟨_, _, _, hm0a, hm0b, hmop0⟩ := evalExpr_binary_inv hl0b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm0a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm0b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop0; subst hmop0
  simp only [evalBinOp, Except.ok.injEq] at hop0l; subst hop0l
  obtain ⟨_, _, _, hr0a, hr0b, hop0r⟩ := evalExpr_binary_inv hrx0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr0a rfl
  obtain ⟨_, _, _, hmr0a, hmr0b, hmopr0⟩ := evalExpr_binary_inv hr0b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hmr0a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr0b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmopr0; subst hmopr0
  simp only [evalBinOp, Except.ok.injEq] at hop0r; subst hop0r
  simp only [MutValue.field.injEq] at heq0
  -- assertEq c1
  obtain ⟨_, _, hass1, hr14⟩ := evalExpr_seq_inv hr13
  obtain ⟨lx1, rx1, _, hlx1, hrx1, heq1, _⟩ := evalExpr_assertEq_inv hass1
  obtain ⟨_, _, _, hl1a, hl1b, hop1l⟩ := evalExpr_binary_inv hlx1
  obtain ⟨_, _, _, hl1aa, hl1ab, hop1ll⟩ := evalExpr_binary_inv hl1a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1aa rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1ab rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1ll; subst hop1ll
  obtain ⟨_, _, _, hm1a, hm1b, hmop1⟩ := evalExpr_binary_inv hl1b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop1; subst hmop1
  simp only [evalBinOp, Except.ok.injEq] at hop1l; subst hop1l
  obtain ⟨_, _, _, hr1a, hr1b, hop1r⟩ := evalExpr_binary_inv hrx1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1a rfl
  obtain ⟨_, _, _, hmr1a, hmr1b, hmopr1⟩ := evalExpr_binary_inv hr1b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hmr1a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hmr1b rfl
  simp only [evalBinOp, Except.ok.injEq] at hmopr1; subst hmopr1
  simp only [evalBinOp, Except.ok.injEq] at hop1r; subst hop1r
  simp only [MutValue.field.injEq] at heq1
  -- d4, d5, d6
  obtain ⟨vd4, _, hd4, hr15⟩ := evalExpr_letBind_inv hr14
  obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv hd4
  obtain ⟨_, _, _, ha1_, ha2_, hopa⟩ := evalExpr_binary_inv ha_
  obtain ⟨_, _, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv ha1_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨_, _, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv ha2_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
  obtain ⟨_, _, _, hx3, hy3, hop3⟩ := evalExpr_binary_inv hb_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy3 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop3; subst hop3
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  obtain ⟨vd5, _, hd5, hr16⟩ := evalExpr_letBind_inv hr15
  obtain ⟨_, _, _, ha_, hb_, hop⟩ := evalExpr_binary_inv hd5
  obtain ⟨_, _, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv ha_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨_, _, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv hb_
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  obtain ⟨vd6, _, hd6, hmatch⟩ := evalExpr_letBind_inv hr16
  obtain ⟨_, _, _, hx1, hy1, hop⟩ := evalExpr_binary_inv hd6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  -- Recover Nat identities
  have halNat : a % 2 ^ 32 = a0 + 65536 * a1 :=
    sc.inj (by have := ha.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
      (ha.2.1.symm.trans haloEq)
  have hahNat : a / 2 ^ 32 = a2 + 65536 * a3 :=
    sc.inj (by have := ha.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
      (ha.2.2.symm.trans hahiEq)
  have hblNat : b % 2 ^ 32 = b0 + 65536 * b1 :=
    sc.inj (by have := hb.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
      (hb.2.1.symm.trans hbloEq)
  have hbhNat : b / 2 ^ 32 = b2 + 65536 * b3 :=
    sc.inj (by have := hb.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
      (hb.2.2.symm.trans hbhiEq)
  have haRec : a = a0 + 65536 * a1 + 4294967296 * a2 + 281474976710656 * a3 := by omega
  have hbRec : b = b0 + 65536 * b1 + 4294967296 * b2 + 281474976710656 * b3 := by omega
  let nd0 := a0 * b0
  let nd1 := a0 * b1 + a1 * b0
  let nd2 := a0 * b2 + a1 * b1 + a2 * b0
  let nd3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  let nd4 := a1 * b3 + a2 * b2 + a3 * b1
  let nd5 := a2 * b3 + a3 * b2
  let nd6 := a3 * b3
  have hmul16 : ∀ x y, x < 2 ^ 16 → y < 2 ^ 16 → x * y < 2 ^ 32 := fun x y hx hy =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
  have hnd0 : nd0 < 2 ^ 32 := hmul16 _ _ ha0 hb0
  have hnd1 : nd1 < 2 * 2 ^ 32 := by
    have := hmul16 _ _ ha0 hb1; have := hmul16 _ _ ha1 hb0; omega
  have hnd2 : nd2 < 3 * 2 ^ 32 := by
    have := hmul16 _ _ ha0 hb2; have := hmul16 _ _ ha1 hb1; have := hmul16 _ _ ha2 hb0; omega
  have hnd3 : nd3 < 4 * 2 ^ 32 := by
    have := hmul16 _ _ ha0 hb3; have := hmul16 _ _ ha1 hb2
    have := hmul16 _ _ ha2 hb1; have := hmul16 _ _ ha3 hb0; omega
  have hnd4 : nd4 < 3 * 2 ^ 32 := by
    have := hmul16 _ _ ha1 hb3; have := hmul16 _ _ ha2 hb2; have := hmul16 _ _ ha3 hb1; omega
  have hnd5 : nd5 < 2 * 2 ^ 32 := by
    have := hmul16 _ _ ha2 hb3; have := hmul16 _ _ ha3 hb2; omega
  have hnd6 : nd6 < 2 ^ 32 := hmul16 _ _ ha3 hb3
  have hc0Nat : nd0 + 65536 * nd1 = rloN + 4294967296 * k1N := by
    apply sc.inj (by unfold castBound; omega) (by unfold limbLimit rcLimit castBound at *; omega)
    dsimp only [nd0, nd1]; push_cast; exact heq0
  have hc1Nat : k1N + nd2 + 65536 * nd3 = rhiN + 4294967296 * k2N := by
    apply sc.inj (by unfold rcLimit castBound at *; omega)
      (by unfold limbLimit rcLimit castBound at *; omega)
    dsimp only [nd2, nd3]; push_cast; exact heq1
  have hprod : a * b = (rloN + 2 ^ 32 * rhiN) + 2 ^ 64 * (k2N + nd4 + 65536 * nd5 + 4294967296 * nd6) := by
    have h1 : a * b = (nd0 + 65536 * nd1) + 4294967296 * (nd2 + 65536 * nd3) +
        2 ^ 64 * (nd4 + 65536 * nd5 + 4294967296 * nd6) := by
      rw [haRec, hbRec]; dsimp only [nd0, nd1, nd2, nd3, nd4, nd5, nd6]; ring
    rw [h1, hc0Nat]
    have h2 : rloN + 4294967296 * k1N + 4294967296 * (nd2 + 65536 * nd3) =
        rloN + 4294967296 * (k1N + nd2 + 65536 * nd3) := by ring
    rw [h2, hc1Nat]
    ring
  have hrLt : rloN + 2 ^ 32 * rhiN < 2 ^ 64 := by unfold limbLimit at *; omega
  have hmod : (a * b) % 2 ^ 64 = rloN + 2 ^ 32 * rhiN := by
    rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLt]
  -- Evaluate match on k2 + d4 + d5 + d6
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨_, _, _, hsc1, hsc4, hopS⟩ := evalExpr_binary_inv hscrut
    obtain ⟨_, _, _, hsc11, hsc3, hopS1⟩ := evalExpr_binary_inv hsc1
    obtain ⟨_, _, _, hsc111, hsc2, hopS2⟩ := evalExpr_binary_inv hsc11
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsc111 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsc2 rfl
    simp only [evalBinOp, Except.ok.injEq] at hopS2; subst hopS2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsc3 rfl
    simp only [evalBinOp, Except.ok.injEq] at hopS1; subst hopS1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsc4 rfl
    simp only [evalBinOp, Except.ok.injEq] at hopS; subst hopS
    have hsumCast : (k2N : F) + (((a1 : F) * (b3 : F) + (a2 : F) * (b2 : F) + (a3 : F) * (b1 : F))) +
        ((a2 : F) * (b3 : F) + (a3 : F) * (b2 : F)) + (a3 : F) * (b3 : F) =
        ((k2N + nd4 + nd5 + nd6 : Nat) : F) := by
      dsimp only [nd4, nd5, nd6]; push_cast; ring
    rw [hsumCast] at hsel
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hzero : ((0 : Nat) : F) = ((k2N + nd4 + nd5 + nd6 : Nat) : F)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hzero)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hsum0 : k2N + nd4 + nd5 + nd6 = 0 :=
        (sc.inj (by unfold castBound; omega) (by unfold rcLimit castBound at *; omega) hzero).symm
      have hovfLt : a * b < 2 ^ 64 := by
        have : k2N = 0 ∧ nd4 = 0 ∧ nd5 = 0 ∧ nd6 = 0 := by omega
        rcases this with ⟨h0, h1, h2, h3⟩
        rw [hprod, h0, h1, h2, h3]; simpa using hrLt
      obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
      cases hst
      refine ⟨rfl, rfl, (rloN : F), (rhiN : F), by simp only [hovfLt, ↓reduceIte], ?_⟩
      rw [hmod]; exact U64Val.recombine hrloN hrhiN
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hzero)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hsumPos : 0 < k2N + nd4 + nd5 + nd6 := by
        rcases Nat.eq_zero_or_pos (k2N + nd4 + nd5 + nd6) with h0 | hp_
        · exact absurd (by rw [h0]) hzero
        · exact hp_
      have hovfGe : ¬(a * b < 2 ^ 64) := by
        have hhiPos : 1 ≤ k2N + nd4 + 65536 * nd5 + 4294967296 * nd6 := by omega
        rw [hprod]
        have : 2 ^ 64 ≤ 2 ^ 64 * (k2N + nd4 + 65536 * nd5 + 4294967296 * nd6) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
      cases hst
      refine ⟨rfl, rfl, (rloN : F), (rhiN : F), by simp only [hovfGe, ↓reduceIte], ?_⟩
      rw [hmod]; exact U64Val.recombine hrloN hrhiN

theorem p_mul_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mul"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a * b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a * b)) ∧
      IxCC.Lam.Prim.sem .natMul [a, b] = some (.nat (a * b)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pMul (by simp [primFunctions])) hev
  simp only [pMul, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hrest⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, hu⟩ := p_u64_mul_w_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat
  subst hpat
  obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hrest
  obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx
  simp only [MutValue.field.injEq] at hxy
  have hovf0 : (if a * b < 2 ^ 64 then 0 else 1) = 0 :=
    sc.inj (by split_ifs <;> unfold castBound <;> omega) (by unfold castBound; omega) hxy
  have hlt : a * b < 2 ^ 64 := by
    split at hovf0
    · assumption
    · omega
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  rw [Nat.mod_eq_of_lt hlt] at hu
  exact ⟨rfl, rfl, hlt, ⟨r_lo, r_hi, rfl, hu⟩, rfl⟩

theorem p_pred_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi : F} {a : Nat} (ha : U64Val a_lo a_hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_pred" [.field a_lo, .field a_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a - 1 < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a - 1)) ∧
      IxCC.Lam.Prim.sem .natPred [a] = some (.nat (a - 1)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pPred (by simp [primFunctions])) hev
  simp only [pPred, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlo0 : ((0 : Nat) : F) = a_lo
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlo0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hmod0 : a % 2 ^ 32 = 0 :=
        (sc.inj (by unfold castBound; omega) (by have := ha.lo_lt; unfold castBound; omega)
          (hlo0.trans ha.2.1)).symm
      cases hbr with
      | matchValue hscrut2 hsel2 hbr2 =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
        simp only [selectArm, MutPattern.bindings] at hsel2
        by_cases hhi0 : ((0 : Nat) : F) = a_hi
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0)] at hsel2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          have hdiv0 : a / 2 ^ 32 = 0 :=
            (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
              (hhi0.trans ha.2.2)).symm
          have ha0 : a = 0 := by omega
          obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr2
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
          cases hst
          subst ha0
          exact ⟨rfl, rfl, by unfold natLimit; omega,
            ⟨((0 : Nat) : F), ((0 : Nat) : F), rfl, U64Val.zero⟩, rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hsel2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          have hdivPos : 1 ≤ a / 2 ^ 32 := by
            rcases Nat.eq_zero_or_pos (a / 2 ^ 32) with h0 | hp_
            · exact absurd (by rw [ha.2.2, h0]) hhi0
            · exact hp_
          obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr2
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
          obtain ⟨x1, x2, _, hx1, hx2, hop⟩ := evalExpr_binary_inv ht2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hx2
          cases hst
          simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
          have hhiSub : a_hi - ((1 : Nat) : F) = (((a / 2 ^ 32 - 1 : Nat) : F)) := by
            rw [ha.2.2]
            have h1 : (((a / 2 ^ 32 - 1 : Nat) : F)) + ((1 : Nat) : F) = ((a / 2 ^ 32 : Nat) : F) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hdivPos]
            linear_combination -h1
          rw [hhiSub]
          have hpredEq : 4294967295 + 2 ^ 32 * (a / 2 ^ 32 - 1) = a - 1 := by omega
          refine ⟨rfl, rfl, by have := ha.1; unfold natLimit; omega,
            ⟨((4294967295 : Nat) : F), ((a / 2 ^ 32 - 1 : Nat) : F), rfl, ?_⟩, rfl⟩
          rw [← hpredEq]
          exact U64Val.recombine (by decide) (by have := ha.hi_lt; omega)
    · simp only [hlo0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hmodPos : 1 ≤ a % 2 ^ 32 := by
        rcases Nat.eq_zero_or_pos (a % 2 ^ 32) with h0 | hp_
        · exact absurd (by rw [ha.2.1, h0]) hlo0
        · exact hp_
      obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
      obtain ⟨x1, x2, _, hx1, hx2, hop⟩ := evalExpr_binary_inv ht1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
      cases hst
      have hloSub : a_lo - ((1 : Nat) : F) = (((a % 2 ^ 32 - 1 : Nat) : F)) := by
        rw [ha.2.1]
        have h1 : (((a % 2 ^ 32 - 1 : Nat) : F)) + ((1 : Nat) : F) = ((a % 2 ^ 32 : Nat) : F) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hmodPos]
        linear_combination -h1
      rw [hloSub, ha.2.2]
      have hpredEq : (a % 2 ^ 32 - 1) + 2 ^ 32 * (a / 2 ^ 32) = a - 1 := by omega
      refine ⟨rfl, rfl, by have := ha.1; unfold natLimit; omega,
        ⟨((a % 2 ^ 32 - 1 : Nat) : F), ((a / 2 ^ 32 : Nat) : F), rfl, ?_⟩, rfl⟩
      rw [← hpredEq]
      exact U64Val.recombine (by have := ha.lo_lt; omega) ha.hi_lt

theorem p_beq_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_beq"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .field ((boolToNat (a == b) : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natBeq [a, b] = some (.bool (a == b)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pBeq (by simp [primFunctions])) hev
  simp only [pBeq, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨x1, x2, _, hx1, hx2, hop⟩ := evalExpr_binary_inv hscrut
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlo : ((0 : Nat) : F) = a_lo - b_lo
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlo)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hloEq : a_lo = b_lo := sub_eq_zero.mp (by simpa using hlo.symm)
      cases hbr with
      | matchValue hscrut2 hsel2 hbr2 =>
        obtain ⟨y1, y2, _, hy1, hy2, hop2⟩ := evalExpr_binary_inv hscrut2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
        simp only [selectArm, MutPattern.bindings] at hsel2
        by_cases hhi : ((0 : Nat) : F) = a_hi - b_hi
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hhi)] at hsel2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          have hhiEq : a_hi = b_hi := sub_eq_zero.mp (by simpa using hhi.symm)
          have hab : a = b := (U64Val.lo_hi_eq_iff sc ha hb).mp ⟨hloEq, hhiEq⟩
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr2
          cases hst
          subst hab
          exact ⟨rfl, rfl, by simp [boolToNat], rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hhi)] at hsel2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          have hne : a ≠ b := by
            intro heq
            have ⟨_, hhiEq⟩ := (U64Val.lo_hi_eq_iff sc ha hb).mpr heq
            exact hhi (by simp [hhiEq])
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr2
          cases hst
          exact ⟨rfl, rfl, by simp [beq_false_of_ne hne, boolToNat], rfl⟩
    · simp only [hlo, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hne : a ≠ b := by
        intro heq
        have ⟨hloEq, _⟩ := (U64Val.lo_hi_eq_iff sc ha hb).mpr heq
        exact hlo (by simp [hloEq])
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr
      cases hst
      exact ⟨rfl, rfl, by simp [beq_false_of_ne hne, boolToNat], rfl⟩

theorem p_blt_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_blt"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .field ((boolToNat (decide (a < b)) : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natBlt [a, b] = some (.bool (decide (a < b))) := by
  have hbody := evalFn_fn_inv (hp.hasFn pBlt (by simp [primFunctions])) hev
  simp only [pBlt, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, _⟩ := p_u64_sub_b_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat
  subst hpat
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
  cases hst
  refine ⟨rfl, rfl, ?_, rfl⟩
  by_cases h : a < b <;> simp [h, boolToNat]

theorem p_ble_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_ble"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .field ((boolToNat (decide (a ≤ b)) : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natBle [a, b] = some (.bool (decide (a ≤ b))) := by
  have hbody := evalFn_fn_inv (hp.hasFn pBle (by simp [primFunctions])) hev
  simp only [pBle, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, _⟩ := p_u64_sub_b_sound hp sc hb ha hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat
  subst hpat
  obtain ⟨l, r, _, hl, hr, hop⟩ := evalExpr_binary_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq hr rfl
  cases hst
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  refine ⟨rfl, rfl, ?_, rfl⟩
  by_cases hle : a ≤ b
  · have hlt : ¬(b < a) := by omega
    simp [hle, hlt, boolToNat]
  · have hlt : b < a := by omega
    simp [hle, hlt, boolToNat]

theorem p_u64_divmod_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_divmod"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ q_lo q_hi r_lo r_hi : F,
        res = .tuple [.field q_lo, .field q_hi, .field r_lo, .field r_hi] ∧
        U64Val q_lo q_hi (a / b) ∧ U64Val r_lo r_hi (a % b) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64DivMod (by simp [primFunctions])) hev
  simp only [pU64DivMod, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vz, _, hcz, hmatch⟩ := evalExpr_letBind_inv hbody
  obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfnz⟩ := evalExpr_call4_inv hcz
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv4
  obtain ⟨rfl, rfl, rfl, _⟩ := p_beq_sound hp sc hb U64Val.zero hfnz
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hb0 : b = 0
    · subst hb0
      simp only [beq_self_eq_true, boolToNat, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨t1, t2, t3, t4, _, _, _, ht1, ht2, ht3, ht4, rfl⟩ := evalExpr_tuple4_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht3 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht4 rfl
      cases hst
      exact ⟨rfl, rfl, ((0 : Nat) : F), ((0 : Nat) : F), a_lo, a_hi, rfl,
        by simpa using U64Val.zero (F := F), by simpa using ha⟩
    · have hbeq : (b == 0) = false := beq_false_of_ne hb0
      have hne : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
      simp only [hbeq, boolToNat, Bool.false_eq_true, ↓reduceIte, hne,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨q_lo, q_hi, r_lo, r_hi, hr0⟩ := evalExpr_hint4_inv hbr key_tuple4_var_preserves
      obtain ⟨_, _, hcq0, hr1⟩ := evalExpr_seq_inv hr0
      obtain ⟨_, _, hvq0, hfq0⟩ := evalExpr_call1_inv hcq0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvq0 rfl
      obtain ⟨rfl, _, qloN, hqloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfq0
      obtain ⟨_, _, hcq1, hr2⟩ := evalExpr_seq_inv hr1
      obtain ⟨_, _, hvq1, hfq1⟩ := evalExpr_call1_inv hcq1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvq1 rfl
      obtain ⟨rfl, _, qhiN, hqhiN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfq1
      obtain ⟨_, _, hcr0, hr3⟩ := evalExpr_seq_inv hr2
      obtain ⟨_, _, hvr0, hfr0⟩ := evalExpr_call1_inv hcr0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr0 rfl
      obtain ⟨rfl, _, rloN, hrloN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfr0
      obtain ⟨_, _, hcr1, hr4⟩ := evalExpr_seq_inv hr3
      obtain ⟨_, _, hvr1, hfr1⟩ := evalExpr_call1_inv hcr1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr1 rfl
      obtain ⟨rfl, _, rhiN, hrhiN, rfl⟩ := evalFn_store_eq (range32_sound hp) hfr1
      have hqU : U64Val (qloN : F) (qhiN : F) (qloN + 2 ^ 32 * qhiN) :=
        U64Val.recombine hqloN hqhiN
      have hrU : U64Val (rloN : F) (rhiN : F) (rloN + 2 ^ 32 * rhiN) :=
        U64Val.recombine hrloN hrhiN
      set q := qloN + 2 ^ 32 * qhiN
      set r := rloN + 2 ^ 32 * rhiN
      obtain ⟨vlt, _, hclt, hr5⟩ := evalExpr_letBind_inv hr4
      obtain ⟨_, _, _, _, _, _, _, _, hl1, hl2, hl3, hl4, hflt⟩ := evalExpr_call4_inv hclt
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl3 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl4 rfl
      obtain ⟨rfl, rfl, _⟩ := evalFn_store_eq (p_blt_sound hp sc hrU hb) hflt
      obtain ⟨_, _, hassLt, hr6⟩ := evalExpr_seq_inv hr5
      obtain ⟨_, _, _, hlx1, hrx1, hxyLt, _⟩ := evalExpr_assertEq_inv hassLt
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx1
      simp only [MutValue.field.injEq] at hxyLt
      have hltNat : boolToNat (decide (r < b)) = 1 :=
        sc.inj (by cases decide (r < b) <;> simp [boolToNat, castBound])
          (by unfold castBound; omega) hxyLt
      have hrb : r < b := by
        by_contra hge
        have : decide (r < b) = false := decide_eq_false hge
        simp [this, boolToNat] at hltNat
      obtain ⟨_, _, _, hcmul, hpmul, hr7⟩ := evalExpr_letTuple_inv hr6
      obtain ⟨_, _, _, _, _, _, _, _, hm1, hm2, hm3, hm4, hfmul⟩ := evalExpr_call4_inv hcmul
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm4 rfl
      obtain ⟨rfl, p_lo, p_hi, hresM, hpU⟩ := evalFn_store_eq (p_u64_mul_w_sound hp sc hqU hb) hfmul
      simp only [MutValue.tuple.injEq] at hresM; subst hresM
      simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpmul; subst hpmul
      obtain ⟨_, _, hassOvf, hr8⟩ := evalExpr_seq_inv hr7
      obtain ⟨_, _, _, hlx2, hrx2, hxyOvf, _⟩ := evalExpr_assertEq_inv hassOvf
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx2
      simp only [MutValue.field.injEq] at hxyOvf
      have hqbLt : q * b < 2 ^ 64 := by
        have h0 := sc.inj (by split_ifs <;> unfold castBound <;> omega) (by unfold castBound; omega) hxyOvf
        split at h0
        · assumption
        · omega
      rw [Nat.mod_eq_of_lt hqbLt] at hpU
      obtain ⟨_, _, _, hcadd, hpadd, hr9⟩ := evalExpr_letTuple_inv hr8
      obtain ⟨_, _, _, _, _, _, _, _, ha1, ha2, ha3, ha4, hfadd⟩ := evalExpr_call4_inv hcadd
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha3 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha4 rfl
      obtain ⟨rfl, s_lo, s_hi, hresA, hsU⟩ := evalFn_store_eq (p_u64_add_c_sound hp sc hpU hrU) hfadd
      simp only [MutValue.tuple.injEq] at hresA; subst hresA
      simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpadd; subst hpadd
      obtain ⟨_, _, hassC, hr10⟩ := evalExpr_seq_inv hr9
      obtain ⟨_, _, _, hlx3, hrx3, hxyC, _⟩ := evalExpr_assertEq_inv hassC
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx3 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx3
      simp only [MutValue.field.injEq] at hxyC
      have hsumLt : q * b + r < 2 ^ 64 := by
        have h0 := sc.inj (by split_ifs <;> unfold castBound <;> omega) (by unfold castBound; omega) hxyC
        split at h0
        · assumption
        · omega
      rw [Nat.mod_eq_of_lt hsumLt] at hsU
      obtain ⟨_, _, hassLo, hr11⟩ := evalExpr_seq_inv hr10
      obtain ⟨_, _, _, hlx4, hrx4, hxyLo, _⟩ := evalExpr_assertEq_inv hassLo
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx4 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx4 rfl
      simp only [MutValue.field.injEq] at hxyLo
      obtain ⟨_, _, hassHi, hret⟩ := evalExpr_seq_inv hr11
      obtain ⟨_, _, _, hlx5, hrx5, hxyHi, _⟩ := evalExpr_assertEq_inv hassHi
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx5 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrx5 rfl
      simp only [MutValue.field.injEq] at hxyHi
      have haEq : q * b + r = a := (U64Val.lo_hi_eq_iff sc hsU ha).mp ⟨hxyLo, hxyHi⟩
      have hdiv : a / b = q := by
        rw [← haEq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < b),
          Nat.div_eq_of_lt hrb, Nat.zero_add]
      have hmod : a % b = r := by
        rw [← haEq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrb]
      obtain ⟨t1, t2, t3, t4, _, _, _, ht1, ht2, ht3, ht4, rfl⟩ := evalExpr_tuple4_inv hret
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht3 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht4 rfl
      cases hst
      exact ⟨rfl, rfl, (qloN : F), (qhiN : F), (rloN : F), (rhiN : F), rfl,
        by rw [hdiv]; exact hqU, by rw [hmod]; exact hrU⟩

theorem p_div_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_div"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a / b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a / b)) ∧
      IxCC.Lam.Prim.sem .natDiv [a, b] = some (.nat (a / b)) := by
  have hsem : IxCC.Lam.Prim.sem .natDiv [a, b] = some (.nat (a / b)) := by
    change some (IxCC.Src.PrimResult.nat (if b == 0 then 0 else a / b)) = some (.nat (a / b))
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [beq_false_of_ne hb0]
  have hbody := evalFn_fn_inv (hp.hasFn pDiv (by simp [primFunctions])) hev
  simp only [pDiv, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, q_lo, q_hi, r_lo, r_hi, hres, hqU, _⟩ := p_u64_divmod_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  exact ⟨rfl, rfl, hqU.1, ⟨q_lo, q_hi, rfl, hqU⟩, hsem⟩

theorem p_mod_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mod"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a % b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a % b)) ∧
      IxCC.Lam.Prim.sem .natMod [a, b] = some (.nat (a % b)) := by
  have hsem : IxCC.Lam.Prim.sem .natMod [a, b] = some (.nat (a % b)) := by
    change some (IxCC.Src.PrimResult.nat (if b == 0 then a else a % b)) = some (.nat (a % b))
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [beq_false_of_ne hb0]
  have hbody := evalFn_fn_inv (hp.hasFn pMod (by simp [primFunctions])) hev
  simp only [pMod, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vs, bs, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, q_lo, q_hi, r_lo, r_hi, hres, _, hrU⟩ := p_u64_divmod_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  exact ⟨rfl, rfl, hrU.1, ⟨r_lo, r_hi, rfl, hrU⟩, hsem⟩

theorem p_u8_bitops_sound {prog : MutProgram F} (hp : HasPrims prog)
    {va vb : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u8_bitops" [.field va, .field vb] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = (a : F) ∧ vb = (b : F) ∧
        res = .tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
                      .field ((a ^^^ b : Nat) : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pU8Bitops (by simp [primFunctions])) hev
  simp only [pU8Bitops, MutFunction.map, MutExpr.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨hst, a, b, ha, hb, hva, hvb, rfl⟩ := u8_bitops_sound hp hfn
  cases hst
  simp only [MutValue.field.injEq] at hva hvb
  exact ⟨rfl, rfl, a, b, ha, hb, hva, hvb, rfl⟩

set_option maxHeartbeats 600000 in
theorem p_u32_bitops_sound {prog : MutProgram F} (hp : HasPrims prog)
    {va vb : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u32_bitops" [.field va, .field vb] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ a b : Nat, a < limbLimit ∧ b < limbLimit ∧ va = (a : F) ∧ vb = (b : F) ∧
        res = .tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
                      .field ((a ^^^ b : Nat) : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pU32Bitops (by simp [primFunctions])) hev
  simp only [pU32Bitops, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨fa0, fa1, fa2, fa3, fb0, fb1, fb2, fb3, hr0⟩ :=
    evalExpr_hint8_inv hbody key_tuple2_var_preserves
  -- 4 direct u8_bitops map lookups
  obtain ⟨_, _, _, hc0, hp0, hr1⟩ := evalExpr_letTuple_inv hr0
  obtain ⟨_, _, _, _, hv1a, hv2a, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1a rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2a rfl
  obtain ⟨rfl, a0, b0, ha0, hb0, hfa0, hfb0, hres0⟩ := u8_bitops_sound hp hfn0
  simp only [MutValue.field.injEq] at hfa0 hfb0; subst hfa0; subst hfb0
  simp only [MutValue.tuple.injEq] at hres0; subst hres0
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
  obtain ⟨_, _, _, hc1, hp1, hr2⟩ := evalExpr_letTuple_inv hr1
  obtain ⟨_, _, _, _, hv1b, hv2b, hfn1⟩ := evalExpr_call2_inv hc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1b rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2b rfl
  obtain ⟨rfl, a1, b1, ha1, hb1, hfa1, hfb1, hres1⟩ := u8_bitops_sound hp hfn1
  simp only [MutValue.field.injEq] at hfa1 hfb1; subst hfa1; subst hfb1
  simp only [MutValue.tuple.injEq] at hres1; subst hres1
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
  obtain ⟨_, _, _, hc2, hp2, hr3⟩ := evalExpr_letTuple_inv hr2
  obtain ⟨_, _, _, _, hv1c, hv2c, hfn2⟩ := evalExpr_call2_inv hc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1c rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2c rfl
  obtain ⟨rfl, a2, b2, ha2, hb2, hfa2, hfb2, hres2⟩ := u8_bitops_sound hp hfn2
  simp only [MutValue.field.injEq] at hfa2 hfb2; subst hfa2; subst hfb2
  simp only [MutValue.tuple.injEq] at hres2; subst hres2
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp2; subst hp2
  obtain ⟨_, _, _, hc3, hp3, hr4⟩ := evalExpr_letTuple_inv hr3
  obtain ⟨_, _, _, _, hv1d, hv2d, hfn3⟩ := evalExpr_call2_inv hc3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1d rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2d rfl
  obtain ⟨rfl, a3, b3, ha3, hb3, hfa3, hfb3, hres3⟩ := u8_bitops_sound hp hfn3
  simp only [MutValue.field.injEq] at hfa3 hfb3; subst hfa3; subst hfb3
  simp only [MutValue.tuple.injEq] at hres3; subst hres3
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hp3; subst hp3
  obtain ⟨_, _, hassA, hr5⟩ := evalExpr_seq_inv hr4
  obtain ⟨lxa, rxa, _, hlxa, hrxa, heqa, _⟩ := evalExpr_assertEq_inv hassA
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxa rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxa
  simp only [MutValue.field.injEq] at heqa
  obtain ⟨_, _, hassB, hret⟩ := evalExpr_seq_inv hr5
  obtain ⟨lxb, rxb, _, hlxb, hrxb, heqb, _⟩ := evalExpr_assertEq_inv hassB
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxb rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxb
  simp only [MutValue.field.injEq] at heqb
  obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl ht1
  obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl ht2
  obtain ⟨rfl, hst⟩ := evalExpr_byte4_inv rfl rfl rfl rfl ht3
  cases hst
  let a := a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3))
  let b := b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3))
  have hAnd : a &&& b = (a0 &&& b0) + 256 * (a1 &&& b1) + 65536 * (a2 &&& b2) +
      16777216 * (a3 &&& b3) := by
    dsimp only [a, b]
    rw [land_limb_combine (w := 8) ha0 hb0, land_limb_combine (w := 8) ha1 hb1,
        land_limb_combine (w := 8) ha2 hb2]
    ring
  have hOr : a ||| b = (a0 ||| b0) + 256 * (a1 ||| b1) + 65536 * (a2 ||| b2) +
      16777216 * (a3 ||| b3) := by
    dsimp only [a, b]
    rw [lor_limb_combine (w := 8) ha0 hb0, lor_limb_combine (w := 8) ha1 hb1,
        lor_limb_combine (w := 8) ha2 hb2]
    ring
  have hXor : a ^^^ b = (a0 ^^^ b0) + 256 * (a1 ^^^ b1) + 65536 * (a2 ^^^ b2) +
      16777216 * (a3 ^^^ b3) := by
    dsimp only [a, b]
    rw [xor_limb_combine (w := 8) ha0 hb0, xor_limb_combine (w := 8) ha1 hb1,
        xor_limb_combine (w := 8) ha2 hb2]
    ring
  refine ⟨rfl, rfl, a, b, by unfold limbLimit; dsimp only [a]; omega,
    by unfold limbLimit; dsimp only [b]; omega,
    by rw [heqa]; dsimp only [a]; push_cast; ring,
    by rw [heqb]; dsimp only [b]; push_cast; ring, ?_⟩
  rw [hAnd, hOr, hXor]
  push_cast; rfl

theorem p_land32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_land32" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ (a &&& b) < limbLimit ∧
      res = .field ((a &&& b : Nat) : F) := by
  have hlt : a &&& b < limbLimit := lt_of_le_of_lt Nat.and_le_left ha
  have hbody := evalFn_fn_inv (hp.hasFn pLand32 (by simp [primFunctions])) hev
  simp only [pLand32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases ha0 : ((0 : Nat) : F) = (a : F)
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr
      cases hst
      have haZ : a = 0 := (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) ha0).symm
      subst haZ; exact ⟨rfl, rfl, hlt, by simp⟩
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      cases hbr with
      | matchValue hscrut2 hsel2 hbr2 =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
        simp only [selectArm, MutPattern.bindings] at hsel2
        by_cases hb0 : ((0 : Nat) : F) = (b : F)
        · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr2
          cases hst
          have hbZ : b = 0 := (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) hb0).symm
          subst hbZ; exact ⟨rfl, rfl, hlt, by simp⟩
        · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          obtain ⟨fa0, fa1, fa2, fa3, fb0, fb1, fb2, fb3, hr0⟩ :=
            evalExpr_hint8_inv hbr2 key_tuple2_var_preserves
          obtain ⟨_, _, _, hc0, hp0, hr1⟩ := evalExpr_letTuple_inv hr0
          obtain ⟨_, _, _, _, hv1a, hv2a, hfn0⟩ := evalExpr_call2_inv hc0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1a rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2a rfl
          obtain ⟨rfl, a0, b0, ha0_, hb0_, hfa0, hfb0, hres0⟩ := u8_bitops_sound hp hfn0
          simp only [MutValue.field.injEq] at hfa0 hfb0; subst hfa0; subst hfb0
          simp only [MutValue.tuple.injEq] at hres0; subst hres0
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
          obtain ⟨_, _, _, hc1, hp1, hr2⟩ := evalExpr_letTuple_inv hr1
          obtain ⟨_, _, _, _, hv1b, hv2b, hfn1⟩ := evalExpr_call2_inv hc1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1b rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2b rfl
          obtain ⟨rfl, a1, b1, ha1_, hb1_, hfa1, hfb1, hres1⟩ := u8_bitops_sound hp hfn1
          simp only [MutValue.field.injEq] at hfa1 hfb1; subst hfa1; subst hfb1
          simp only [MutValue.tuple.injEq] at hres1; subst hres1
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
          obtain ⟨_, _, _, hc2, hp2, hr3⟩ := evalExpr_letTuple_inv hr2
          obtain ⟨_, _, _, _, hv1c, hv2c, hfn2⟩ := evalExpr_call2_inv hc2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1c rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2c rfl
          obtain ⟨rfl, a2, b2, ha2_, hb2_, hfa2, hfb2, hres2⟩ := u8_bitops_sound hp hfn2
          simp only [MutValue.field.injEq] at hfa2 hfb2; subst hfa2; subst hfb2
          simp only [MutValue.tuple.injEq] at hres2; subst hres2
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp2; subst hp2
          obtain ⟨_, _, _, hc3, hp3, hr4⟩ := evalExpr_letTuple_inv hr3
          obtain ⟨_, _, _, _, hv1d, hv2d, hfn3⟩ := evalExpr_call2_inv hc3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1d rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2d rfl
          obtain ⟨rfl, a3, b3, ha3_, hb3_, hfa3, hfb3, hres3⟩ := u8_bitops_sound hp hfn3
          simp only [MutValue.field.injEq] at hfa3 hfb3; subst hfa3; subst hfb3
          simp only [MutValue.tuple.injEq] at hres3; subst hres3
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp3; subst hp3
          obtain ⟨_, _, hassA, hr5⟩ := evalExpr_seq_inv hr4
          obtain ⟨_, _, _, hlxa, hrxa, heqa, _⟩ := evalExpr_assertEq_inv hassA
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxa rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxa
          simp only [MutValue.field.injEq] at heqa
          obtain ⟨_, _, hassB, hret⟩ := evalExpr_seq_inv hr5
          obtain ⟨_, _, _, hlxb, hrxb, heqb, _⟩ := evalExpr_assertEq_inv hassB
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxb rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxb
          simp only [MutValue.field.injEq] at heqb
          obtain ⟨rfl, hst⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hret
          cases hst
          have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
            apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
            rw [heqa]; push_cast; ring
          have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
            apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
            rw [heqb]; push_cast; ring
          have hAnd : a &&& b = (a0 &&& b0) + 256 * (a1 &&& b1) + 65536 * (a2 &&& b2) +
              16777216 * (a3 &&& b3) := by
            rw [haRec, hbRec, land_limb_combine (w := 8) ha0_ hb0_,
                land_limb_combine (w := 8) ha1_ hb1_, land_limb_combine (w := 8) ha2_ hb2_]
            ring
          exact ⟨rfl, rfl, hlt, by rw [hAnd]; push_cast; ring⟩

theorem p_lor32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_lor32" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ (a ||| b) < limbLimit ∧
      res = .field ((a ||| b : Nat) : F) := by
  have hlt : a ||| b < limbLimit := Nat.or_lt_two_pow ha hb
  have hbody := evalFn_fn_inv (hp.hasFn pLor32 (by simp [primFunctions])) hev
  simp only [pLor32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases ha0 : ((0 : Nat) : F) = (a : F)
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr rfl
      cases hst
      have haZ : a = 0 := (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) ha0).symm
      subst haZ; exact ⟨rfl, rfl, hlt, by simp⟩
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      cases hbr with
      | matchValue hscrut2 hsel2 hbr2 =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
        simp only [selectArm, MutPattern.bindings] at hsel2
        by_cases hb0 : ((0 : Nat) : F) = (b : F)
        · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr2 rfl
          cases hst
          have hbZ : b = 0 := (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) hb0).symm
          subst hbZ; exact ⟨rfl, rfl, hlt, by simp⟩
        · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          obtain ⟨fa0, fa1, fa2, fa3, fb0, fb1, fb2, fb3, hr0⟩ :=
            evalExpr_hint8_inv hbr2 key_tuple2_var_preserves
          obtain ⟨_, _, _, hc0, hp0, hr1⟩ := evalExpr_letTuple_inv hr0
          obtain ⟨_, _, _, _, hv1a, hv2a, hfn0⟩ := evalExpr_call2_inv hc0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1a rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2a rfl
          obtain ⟨rfl, a0, b0, ha0_, hb0_, hfa0, hfb0, hres0⟩ := u8_bitops_sound hp hfn0
          simp only [MutValue.field.injEq] at hfa0 hfb0; subst hfa0; subst hfb0
          simp only [MutValue.tuple.injEq] at hres0; subst hres0
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
          obtain ⟨_, _, _, hc1, hp1, hr2⟩ := evalExpr_letTuple_inv hr1
          obtain ⟨_, _, _, _, hv1b, hv2b, hfn1⟩ := evalExpr_call2_inv hc1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1b rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2b rfl
          obtain ⟨rfl, a1, b1, ha1_, hb1_, hfa1, hfb1, hres1⟩ := u8_bitops_sound hp hfn1
          simp only [MutValue.field.injEq] at hfa1 hfb1; subst hfa1; subst hfb1
          simp only [MutValue.tuple.injEq] at hres1; subst hres1
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
          obtain ⟨_, _, _, hc2, hp2, hr3⟩ := evalExpr_letTuple_inv hr2
          obtain ⟨_, _, _, _, hv1c, hv2c, hfn2⟩ := evalExpr_call2_inv hc2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1c rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2c rfl
          obtain ⟨rfl, a2, b2, ha2_, hb2_, hfa2, hfb2, hres2⟩ := u8_bitops_sound hp hfn2
          simp only [MutValue.field.injEq] at hfa2 hfb2; subst hfa2; subst hfb2
          simp only [MutValue.tuple.injEq] at hres2; subst hres2
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp2; subst hp2
          obtain ⟨_, _, _, hc3, hp3, hr4⟩ := evalExpr_letTuple_inv hr3
          obtain ⟨_, _, _, _, hv1d, hv2d, hfn3⟩ := evalExpr_call2_inv hc3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1d rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2d rfl
          obtain ⟨rfl, a3, b3, ha3_, hb3_, hfa3, hfb3, hres3⟩ := u8_bitops_sound hp hfn3
          simp only [MutValue.field.injEq] at hfa3 hfb3; subst hfa3; subst hfb3
          simp only [MutValue.tuple.injEq] at hres3; subst hres3
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp3; subst hp3
          obtain ⟨_, _, hassA, hr5⟩ := evalExpr_seq_inv hr4
          obtain ⟨_, _, _, hlxa, hrxa, heqa, _⟩ := evalExpr_assertEq_inv hassA
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxa rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxa
          simp only [MutValue.field.injEq] at heqa
          obtain ⟨_, _, hassB, hret⟩ := evalExpr_seq_inv hr5
          obtain ⟨_, _, _, hlxb, hrxb, heqb, _⟩ := evalExpr_assertEq_inv hassB
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxb rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxb
          simp only [MutValue.field.injEq] at heqb
          obtain ⟨rfl, hst⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hret
          cases hst
          have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
            apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
            rw [heqa]; push_cast; ring
          have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
            apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
            rw [heqb]; push_cast; ring
          have hOr : a ||| b = (a0 ||| b0) + 256 * (a1 ||| b1) + 65536 * (a2 ||| b2) +
              16777216 * (a3 ||| b3) := by
            rw [haRec, hbRec, lor_limb_combine (w := 8) ha0_ hb0_,
                lor_limb_combine (w := 8) ha1_ hb1_, lor_limb_combine (w := 8) ha2_ hb2_]
            ring
          exact ⟨rfl, rfl, hlt, by rw [hOr]; push_cast; ring⟩

theorem p_xor32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_xor32" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ (a ^^^ b) < limbLimit ∧
      res = .field ((a ^^^ b : Nat) : F) := by
  have hlt : a ^^^ b < limbLimit := Nat.xor_lt_two_pow ha hb
  have hbody := evalFn_fn_inv (hp.hasFn pXor32 (by simp [primFunctions])) hev
  simp only [pXor32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases ha0 : ((0 : Nat) : F) = (a : F)
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr rfl
      cases hst
      have haZ : a = 0 := (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) ha0).symm
      subst haZ; exact ⟨rfl, rfl, hlt, by simp⟩
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      cases hbr with
      | matchValue hscrut2 hsel2 hbr2 =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
        simp only [selectArm, MutPattern.bindings] at hsel2
        by_cases hb0 : ((0 : Nat) : F) = (b : F)
        · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr2 rfl
          cases hst
          have hbZ : b = 0 := (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) hb0).symm
          subst hbZ; exact ⟨rfl, rfl, hlt, by simp⟩
        · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
          obtain ⟨rfl, rfl⟩ := hsel2
          obtain ⟨fa0, fa1, fa2, fa3, fb0, fb1, fb2, fb3, hr0⟩ :=
            evalExpr_hint8_inv hbr2 key_tuple2_var_preserves
          obtain ⟨_, _, _, hc0, hp0, hr1⟩ := evalExpr_letTuple_inv hr0
          obtain ⟨_, _, _, _, hv1a, hv2a, hfn0⟩ := evalExpr_call2_inv hc0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1a rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2a rfl
          obtain ⟨rfl, a0, b0, ha0_, hb0_, hfa0, hfb0, hres0⟩ := u8_bitops_sound hp hfn0
          simp only [MutValue.field.injEq] at hfa0 hfb0; subst hfa0; subst hfb0
          simp only [MutValue.tuple.injEq] at hres0; subst hres0
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
          obtain ⟨_, _, _, hc1, hp1, hr2⟩ := evalExpr_letTuple_inv hr1
          obtain ⟨_, _, _, _, hv1b, hv2b, hfn1⟩ := evalExpr_call2_inv hc1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1b rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2b rfl
          obtain ⟨rfl, a1, b1, ha1_, hb1_, hfa1, hfb1, hres1⟩ := u8_bitops_sound hp hfn1
          simp only [MutValue.field.injEq] at hfa1 hfb1; subst hfa1; subst hfb1
          simp only [MutValue.tuple.injEq] at hres1; subst hres1
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
          obtain ⟨_, _, _, hc2, hp2, hr3⟩ := evalExpr_letTuple_inv hr2
          obtain ⟨_, _, _, _, hv1c, hv2c, hfn2⟩ := evalExpr_call2_inv hc2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1c rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2c rfl
          obtain ⟨rfl, a2, b2, ha2_, hb2_, hfa2, hfb2, hres2⟩ := u8_bitops_sound hp hfn2
          simp only [MutValue.field.injEq] at hfa2 hfb2; subst hfa2; subst hfb2
          simp only [MutValue.tuple.injEq] at hres2; subst hres2
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp2; subst hp2
          obtain ⟨_, _, _, hc3, hp3, hr4⟩ := evalExpr_letTuple_inv hr3
          obtain ⟨_, _, _, _, hv1d, hv2d, hfn3⟩ := evalExpr_call2_inv hc3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1d rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2d rfl
          obtain ⟨rfl, a3, b3, ha3_, hb3_, hfa3, hfb3, hres3⟩ := u8_bitops_sound hp hfn3
          simp only [MutValue.field.injEq] at hfa3 hfb3; subst hfa3; subst hfb3
          simp only [MutValue.tuple.injEq] at hres3; subst hres3
          simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
            List.cons_append, List.nil_append, Option.some.injEq] at hp3; subst hp3
          obtain ⟨_, _, hassA, hr5⟩ := evalExpr_seq_inv hr4
          obtain ⟨_, _, _, hlxa, hrxa, heqa, _⟩ := evalExpr_assertEq_inv hassA
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxa rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxa
          simp only [MutValue.field.injEq] at heqa
          obtain ⟨_, _, hassB, hret⟩ := evalExpr_seq_inv hr5
          obtain ⟨_, _, _, hlxb, hrxb, heqb, _⟩ := evalExpr_assertEq_inv hassB
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxb rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrxb
          simp only [MutValue.field.injEq] at heqb
          obtain ⟨rfl, hst⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hret
          cases hst
          have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
            apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
            rw [heqa]; push_cast; ring
          have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
            apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
            rw [heqb]; push_cast; ring
          have hXor : a ^^^ b = (a0 ^^^ b0) + 256 * (a1 ^^^ b1) + 65536 * (a2 ^^^ b2) +
              16777216 * (a3 ^^^ b3) := by
            rw [haRec, hbRec, xor_limb_combine (w := 8) ha0_ hb0_,
                xor_limb_combine (w := 8) ha1_ hb1_, xor_limb_combine (w := 8) ha2_ hb2_]
            ring
          exact ⟨rfl, rfl, hlt, by rw [hXor]; push_cast; ring⟩

theorem p_land_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_land"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ (a &&& b) < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a &&& b)) ∧
      IxCC.Lam.Prim.sem .natLand [a, b] = some (.nat (a &&& b)) := by
  have hal : a % 2 ^ 32 < limbLimit := ha.lo_lt
  have hbl : b % 2 ^ 32 < limbLimit := hb.lo_lt
  have hah : a / 2 ^ 32 < limbLimit := ha.hi_lt
  have hbh : b / 2 ^ 32 < limbLimit := hb.hi_lt
  have hbody := evalFn_fn_inv (hp.hasFn pLand (by simp [primFunctions])) hev
  simp only [pLand, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vlo, _, hc0, hr1⟩ := evalExpr_letBind_inv hbody
  obtain ⟨_, _, _, _, hv1, hv2, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  rw [ha.2.1, hb.2.1] at hfn0
  obtain ⟨rfl, _, rfl⟩ := evalFn_store_eq (p_land32_sound hp sc hal hbl) hfn0
  obtain ⟨vhi, mid, hhiE, hret⟩ := evalExpr_letBind_inv hr1
  have hhiRes : mid = (heap, ram) ∧ vhi = .field (((a / 2 ^ 32) &&& (b / 2 ^ 32) : Nat) : F) := by
    cases hhiE with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
      simp only [selectArm, MutPattern.bindings] at hsel
      by_cases ha0 : ((0 : Nat) : F) = a_hi
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha0)] at hsel; simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbr
        have hahZ : a / 2 ^ 32 = 0 :=
          (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega)
            (ha0.trans ha.2.2)).symm
        exact ⟨rfl, by rw [hahZ]; simp⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha0)] at hsel; simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        cases hbr with
        | matchValue hscrut2 hsel2 hbr2 =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
          simp only [selectArm, MutPattern.bindings] at hsel2
          by_cases hb0 : ((0 : Nat) : F) = b_hi
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hb0)] at hsel2; simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbr2
            have hbhZ : b / 2 ^ 32 = 0 :=
              (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega)
                (hb0.trans hb.2.2)).symm
            exact ⟨rfl, by rw [hbhZ]; simp⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hb0)] at hsel2; simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨_, _, _, _, hv3, hv4, hfn1⟩ := evalExpr_call2_inv hbr2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
            rw [ha.2.2, hb.2.2] at hfn1
            obtain ⟨rfl, _, rfl⟩ := evalFn_store_eq (p_land32_sound hp sc hah hbh) hfn1
            exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hhiRes
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hComb : a &&& b = (a % 2 ^ 32 &&& b % 2 ^ 32) + 2 ^ 32 * (a / 2 ^ 32 &&& b / 2 ^ 32) := by
    have haR : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
    have hbR : b = b % 2 ^ 32 + 2 ^ 32 * (b / 2 ^ 32) := by omega
    conv_lhs => rw [haR, hbR]
    exact land_limb_combine (w := 32) hal hbl
  have hu : U64Val ((a % 2 ^ 32 &&& b % 2 ^ 32 : Nat) : F)
      ((a / 2 ^ 32 &&& b / 2 ^ 32 : Nat) : F) (a &&& b) := by
    rw [hComb]
    exact U64Val.recombine (lt_of_le_of_lt Nat.and_le_left hal) (lt_of_le_of_lt Nat.and_le_left hah)
  exact ⟨rfl, rfl, hu.1, ⟨_, _, rfl, hu⟩, rfl⟩

theorem p_lor_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_lor"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ (a ||| b) < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a ||| b)) ∧
      IxCC.Lam.Prim.sem .natLor [a, b] = some (.nat (a ||| b)) := by
  have hal : a % 2 ^ 32 < limbLimit := ha.lo_lt
  have hbl : b % 2 ^ 32 < limbLimit := hb.lo_lt
  have hah : a / 2 ^ 32 < limbLimit := ha.hi_lt
  have hbh : b / 2 ^ 32 < limbLimit := hb.hi_lt
  have hbody := evalFn_fn_inv (hp.hasFn pLor (by simp [primFunctions])) hev
  simp only [pLor, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vlo, _, hc0, hr1⟩ := evalExpr_letBind_inv hbody
  obtain ⟨_, _, _, _, hv1, hv2, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  rw [ha.2.1, hb.2.1] at hfn0
  obtain ⟨rfl, _, rfl⟩ := evalFn_store_eq (p_lor32_sound hp sc hal hbl) hfn0
  obtain ⟨vhi, mid, hhiE, hret⟩ := evalExpr_letBind_inv hr1
  have hhiRes : mid = (heap, ram) ∧ vhi = .field (((a / 2 ^ 32) ||| (b / 2 ^ 32) : Nat) : F) := by
    cases hhiE with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
      simp only [selectArm, MutPattern.bindings] at hsel
      by_cases ha0 : ((0 : Nat) : F) = a_hi
      · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hbr rfl
        have hahZ : a / 2 ^ 32 = 0 :=
          (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega)
            (ha0.trans ha.2.2)).symm
        exact ⟨rfl, by rw [hb.2.2, hahZ]; simp⟩
      · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        cases hbr with
        | matchValue hscrut2 hsel2 hbr2 =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
          simp only [selectArm, MutPattern.bindings] at hsel2
          by_cases hb0 : ((0 : Nat) : F) = b_hi
          · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hbr2 rfl
            have hbhZ : b / 2 ^ 32 = 0 :=
              (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega)
                (hb0.trans hb.2.2)).symm
            exact ⟨rfl, by rw [ha.2.2, hbhZ]; simp⟩
          · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨_, _, _, _, hv3, hv4, hfn1⟩ := evalExpr_call2_inv hbr2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
            rw [ha.2.2, hb.2.2] at hfn1
            obtain ⟨rfl, _, rfl⟩ := evalFn_store_eq (p_lor32_sound hp sc hah hbh) hfn1
            exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hhiRes
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hComb : a ||| b = (a % 2 ^ 32 ||| b % 2 ^ 32) + 2 ^ 32 * (a / 2 ^ 32 ||| b / 2 ^ 32) := by
    have haR : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
    have hbR : b = b % 2 ^ 32 + 2 ^ 32 * (b / 2 ^ 32) := by omega
    conv_lhs => rw [haR, hbR]
    exact lor_limb_combine (w := 32) hal hbl
  have hu : U64Val ((a % 2 ^ 32 ||| b % 2 ^ 32 : Nat) : F)
      ((a / 2 ^ 32 ||| b / 2 ^ 32 : Nat) : F) (a ||| b) := by
    rw [hComb]
    exact U64Val.recombine (Nat.or_lt_two_pow hal hbl) (Nat.or_lt_two_pow hah hbh)
  exact ⟨rfl, rfl, hu.1, ⟨_, _, rfl, hu⟩, rfl⟩

theorem p_xor_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_xor"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ (a ^^^ b) < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a ^^^ b)) ∧
      IxCC.Lam.Prim.sem .natXor [a, b] = some (.nat (a ^^^ b)) := by
  have hal : a % 2 ^ 32 < limbLimit := ha.lo_lt
  have hbl : b % 2 ^ 32 < limbLimit := hb.lo_lt
  have hah : a / 2 ^ 32 < limbLimit := ha.hi_lt
  have hbh : b / 2 ^ 32 < limbLimit := hb.hi_lt
  have hbody := evalFn_fn_inv (hp.hasFn pXor (by simp [primFunctions])) hev
  simp only [pXor, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vlo, _, hc0, hr1⟩ := evalExpr_letBind_inv hbody
  obtain ⟨_, _, _, _, hv1, hv2, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  rw [ha.2.1, hb.2.1] at hfn0
  obtain ⟨rfl, _, rfl⟩ := evalFn_store_eq (p_xor32_sound hp sc hal hbl) hfn0
  obtain ⟨vhi, mid, hhiE, hret⟩ := evalExpr_letBind_inv hr1
  have hhiRes : mid = (heap, ram) ∧ vhi = .field (((a / 2 ^ 32) ^^^ (b / 2 ^ 32) : Nat) : F) := by
    cases hhiE with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
      simp only [selectArm, MutPattern.bindings] at hsel
      by_cases ha0 : ((0 : Nat) : F) = a_hi
      · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hbr rfl
        have hahZ : a / 2 ^ 32 = 0 :=
          (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega)
            (ha0.trans ha.2.2)).symm
        exact ⟨rfl, by rw [hb.2.2, hahZ]; simp⟩
      · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        cases hbr with
        | matchValue hscrut2 hsel2 hbr2 =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut2 rfl
          simp only [selectArm, MutPattern.bindings] at hsel2
          by_cases hb0 : ((0 : Nat) : F) = b_hi
          · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hbr2 rfl
            have hbhZ : b / 2 ^ 32 = 0 :=
              (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega)
                (hb0.trans hb.2.2)).symm
            exact ⟨rfl, by rw [ha.2.2, hbhZ]; simp⟩
          · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨_, _, _, _, hv3, hv4, hfn1⟩ := evalExpr_call2_inv hbr2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
            rw [ha.2.2, hb.2.2] at hfn1
            obtain ⟨rfl, _, rfl⟩ := evalFn_store_eq (p_xor32_sound hp sc hah hbh) hfn1
            exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hhiRes
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hComb : a ^^^ b = (a % 2 ^ 32 ^^^ b % 2 ^ 32) + 2 ^ 32 * (a / 2 ^ 32 ^^^ b / 2 ^ 32) := by
    have haR : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
    have hbR : b = b % 2 ^ 32 + 2 ^ 32 * (b / 2 ^ 32) := by omega
    conv_lhs => rw [haR, hbR]
    exact xor_limb_combine (w := 32) hal hbl
  have hu : U64Val ((a % 2 ^ 32 ^^^ b % 2 ^ 32 : Nat) : F)
      ((a / 2 ^ 32 ^^^ b / 2 ^ 32 : Nat) : F) (a ^^^ b) := by
    rw [hComb]
    exact U64Val.recombine (Nat.xor_lt_two_pow hal hbl) (Nat.xor_lt_two_pow hah hbh)
  exact ⟨rfl, rfl, hu.1, ⟨_, _, rfl, hu⟩, rfl⟩

theorem p_u64_pow2_sound {prog : MutProgram F} (hp : HasPrims prog)
    {vk : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_pow2" [.field vk] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ k : Nat, k < 64 ∧ vk = (k : F) ∧
        ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (2 ^ k) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64Pow2 (by simp [primFunctions])) hev
  simp only [pU64Pow2, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨hiHalf, hmatch⟩ := evalExpr_hint1_inv hbody key_var_preserves
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases h0 : ((0 : Nat) : F) = hiHalf
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
      obtain ⟨_, _, hvk, hfn⟩ := evalExpr_call1_inv ht1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvk rfl
      obtain ⟨rfl, k, hk, hvkEq, rfl⟩ := pow2_u32_sound hp hfn
      simp only [MutValue.field.injEq] at hvkEq; subst hvkEq
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
      cases hst
      exact ⟨rfl, rfl, k, by omega, rfl, ((2 ^ k : Nat) : F), ((0 : Nat) : F), rfl,
        U64Val.of_lt_limb (Nat.pow_lt_pow_right (by decide) hk)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hsel
      by_cases h1 : ((1 : Nat) : F) = hiHalf
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
        obtain ⟨_, _, hsub, hfn⟩ := evalExpr_call1_inv ht2
        obtain ⟨x1, x2, _, hx1, hx2, hop⟩ := evalExpr_binary_inv hsub
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
        simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
        obtain ⟨hst, m, hm, hsubEq, rfl⟩ := pow2_u32_sound hp hfn
        cases hst
        simp only [MutValue.field.injEq] at hsubEq
        have hvkEq : vk = ((m + 32 : Nat) : F) := by
          push_cast
          calc vk = vk - ((32 : Nat) : F) + ((32 : Nat) : F) := by ring
            _ = (m : F) + ((32 : Nat) : F) := by rw [hsubEq]
            _ = (m : F) + 32 := by norm_num
        have hpow : 2 ^ (m + 32) = 0 + 2 ^ 32 * 2 ^ m := by rw [Nat.zero_add, Nat.pow_add, Nat.mul_comm]
        refine ⟨rfl, rfl, m + 32, by omega, hvkEq, ((0 : Nat) : F), ((2 ^ m : Nat) : F), rfl, ?_⟩
        rw [hpow]
        exact U64Val.recombine (by decide) (Nat.pow_lt_pow_right (by decide) hm)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hsel
        cases hsel

set_option maxHeartbeats 600000 in
theorem p_u64_shr_k_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi vk : F} {a : Nat} (ha : U64Val a_lo a_hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_shr_k" [.field a_lo, .field a_hi, .field vk] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ k : Nat, k < 64 ∧ vk = (k : F) ∧
        ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a / 2 ^ k) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64ShrK (by simp [primFunctions])) hev
  simp only [pU64ShrK, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hk0 : ((0 : Nat) : F) = vk
    · simp only [hk0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
      cases hst
      exact ⟨rfl, rfl, 0, by decide, hk0.symm, a_lo, a_hi, rfl, by simpa using ha⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk0)] at hsel
      by_cases hk16 : ((16 : Nat) : F) = vk
      · simp only [hk16, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, _, hc0, hp0, hma⟩ := evalExpr_letTuple_inv hbr
        obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
        obtain ⟨rfl, r0, q0, hr0, hq0, haloEq, hres0⟩ := evalFn_store_eq (p_split16_sound hp) hfn0
        simp only [MutValue.tuple.injEq] at hres0; subst hres0
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
        have halNat : a % 2 ^ 32 = r0 + 65536 * q0 :=
          sc.inj (by have := ha.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
            (ha.2.1.symm.trans haloEq)
        cases hma with
        | matchValue hsc2 hsel2 hbr2 =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsc2 rfl
          simp only [selectArm, MutPattern.bindings] at hsel2
          by_cases hahi0 : ((0 : Nat) : F) = a_hi
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hahi0)] at hsel2; simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
            obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
            cases hst
            have hahZ : a / 2 ^ 32 = 0 :=
              (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
                (hahi0.trans ha.2.2)).symm
            have hdiv : a / 2 ^ 16 = q0 := by omega
            exact ⟨rfl, rfl, 16, by decide, hk16.symm, (q0 : F), ((0 : Nat) : F), rfl,
              by rw [hdiv]; exact U64Val.of_lt_limb (by omega)⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hahi0)] at hsel2; simp only [Option.some.injEq, Prod.mk.injEq] at hsel2
            obtain ⟨rfl, rfl⟩ := hsel2
            obtain ⟨_, _, _, hc1, hp1, hret⟩ := evalExpr_letTuple_inv hbr2
            obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, r1, q1, hr1, hq1, hahiEq, hres1⟩ := evalFn_store_eq (p_split16_sound hp) hfn1
            simp only [MutValue.tuple.injEq] at hres1; subst hres1
            simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
            have hahNat : a / 2 ^ 32 = r1 + 65536 * q1 :=
              sc.inj (by have := ha.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
                (ha.2.2.symm.trans hahiEq)
            obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
            obtain ⟨_, _, _, ha1, ha2, hopa⟩ := evalExpr_binary_inv ht1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
            obtain ⟨_, _, _, hm1, hm2, hopm⟩ := evalExpr_binary_inv ha2
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
            simp only [evalBinOp, Except.ok.injEq] at hopm; subst hopm
            simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
            cases hst
            have hdiv : a / 2 ^ 16 = (q0 + 65536 * r1) + 2 ^ 32 * q1 := by omega
            refine ⟨rfl, rfl, 16, by decide, hk16.symm,
              ((q0 + 65536 * r1 : Nat) : F), (q1 : F), by push_cast; rfl, ?_⟩
            rw [hdiv]; exact U64Val.recombine (by omega) (by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk16)] at hsel
        by_cases hk32 : ((32 : Nat) : F) = vk
        · simp only [hk32, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
          cases hst
          exact ⟨rfl, rfl, 32, by decide, hk32.symm, a_hi, ((0 : Nat) : F), rfl,
            by rw [ha.2.2]; exact U64Val.of_lt_limb ha.hi_lt⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hk32)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hiHalf, q0, r0, q1, r1, hmh⟩ := evalExpr_hint5_inv hbr key_tuple3_var_preserves
          cases hmh with
          | matchValue hscH hselH hbrH =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscH rfl
            simp only [selectArm, MutPattern.bindings] at hselH
            by_cases hh0 : ((0 : Nat) : F) = hiHalf
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hh0)] at hselH
              simp only [Option.some.injEq, Prod.mk.injEq] at hselH
              obtain ⟨rfl, rfl⟩ := hselH
              obtain ⟨vp, _, hcp, hr0⟩ := evalExpr_letBind_inv hbrH
              obtain ⟨_, _, hvk_, hfp⟩ := evalExpr_call1_inv hcp
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvk_ rfl
              obtain ⟨rfl, k, hkLt, hvkEq, rfl⟩ := pow2_u32_sound hp hfp
              simp only [MutValue.field.injEq] at hvkEq; subst hvkEq
              have hp1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
              have hpMax : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
              obtain ⟨rfl, rfl, hma⟩ := evalExpr_divpow_check_inv hp sc ha.lo_lt hp1 hpMax
                (by rw [ha.2.1]; rfl) rfl rfl rfl hr0
              cases hma with
              | matchValue hscA hselA hbrA =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscA rfl
                simp only [selectArm, MutPattern.bindings] at hselA
                by_cases hahi0 : ((0 : Nat) : F) = a_hi
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                  obtain ⟨rfl, rfl⟩ := hselA
                  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbrA
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                  obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
                  cases hst
                  have hahZ : a / 2 ^ 32 = 0 :=
                    (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
                      (hahi0.trans ha.2.2)).symm
                  have haEq : a = a % 2 ^ 32 := by omega
                  have hqLt : a / 2 ^ k < 2 ^ 32 :=
                    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
                  exact ⟨rfl, rfl, k, by omega, rfl, (((a % 2 ^ 32) / 2 ^ k : Nat) : F),
                    ((0 : Nat) : F), rfl, by rw [← haEq]; exact U64Val.of_lt_limb hqLt⟩
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                  obtain ⟨rfl, rfl⟩ := hselA
                  obtain ⟨vpc, _, hcpc, hr1⟩ := evalExpr_letBind_inv hbrA
                  obtain ⟨_, _, hsub_, hfpc⟩ := evalExpr_call1_inv hcpc
                  obtain ⟨_, _, _, hs1, hs2, hops⟩ := evalExpr_binary_inv hsub_
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hs1
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs2 rfl
                  simp only [evalBinOp, Except.ok.injEq] at hops; subst hops
                  obtain ⟨rfl, c, hcLt, hcEq, rfl⟩ := pow2_u32_sound hp hfpc
                  simp only [MutValue.field.injEq] at hcEq
                  have hcVal : c = 32 - k := by
                    have hsumF : ((k + c : Nat) : F) = ((32 : Nat) : F) := by
                      push_cast; rw [← hcEq]; ring
                    have hsumN : k + c = 32 :=
                      sc.inj (by unfold castBound; omega) (by unfold castBound; omega) hsumF
                    omega
                  subst hcVal
                  obtain ⟨rfl, rfl, hret⟩ := evalExpr_divpow_check_inv hp sc ha.hi_lt hp1 hpMax
                    (by rw [ha.2.2]; rfl) rfl rfl rfl hr1
                  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
                  obtain ⟨_, _, _, ha1, ha2, hopa⟩ := evalExpr_binary_inv ht1
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
                  obtain ⟨_, _, _, hm1, hm2, hopm⟩ := evalExpr_binary_inv ha2
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
                  simp only [evalBinOp, Except.ok.injEq] at hopm; subst hopm
                  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
                  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
                  cases hst
                  have hpow32 : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
                    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
                  have hq0Lt : (a % 2 ^ 32) / 2 ^ k < 2 ^ (32 - k) := by
                    rw [Nat.div_lt_iff_lt_mul hp1, Nat.mul_comm, hpow32]
                    exact ha.lo_lt
                  have hr1Lt : (a / 2 ^ 32) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp1
                  have hloLt : (a % 2 ^ 32) / 2 ^ k + ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k) < 2 ^ 32 := by
                    have h1 : ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k) ≤ (2 ^ k - 1) * 2 ^ (32 - k) :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h2 : (2 ^ k - 1) * 2 ^ (32 - k) + 2 ^ (32 - k) = 2 ^ 32 := by
                      have : (2 ^ k - 1) * 2 ^ (32 - k) + 1 * 2 ^ (32 - k) = 2 ^ k * 2 ^ (32 - k) := by
                        rw [← Nat.add_mul, Nat.sub_add_cancel hp1]
                      omega
                    omega
                  have hhiLt : (a / 2 ^ 32) / 2 ^ k < 2 ^ 32 :=
                    lt_of_le_of_lt (Nat.div_le_self _ _) ha.hi_lt
                  have hdivEq : a / 2 ^ k =
                      ((a % 2 ^ 32) / 2 ^ k + ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k)) +
                      2 ^ 32 * ((a / 2 ^ 32) / 2 ^ k) := by
                    have haSplit : a = (a % 2 ^ 32) % 2 ^ k +
                        2 ^ k * (((a % 2 ^ 32) / 2 ^ k + ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k)) +
                          2 ^ 32 * ((a / 2 ^ 32) / 2 ^ k)) := by
                      have hloD := Nat.div_add_mod (a % 2 ^ 32) (2 ^ k)
                      have hhiD := Nat.div_add_mod (a / 2 ^ 32) (2 ^ k)
                      have haFull : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
                      calc a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := haFull
                        _ = (2 ^ k * ((a % 2 ^ 32) / 2 ^ k) + (a % 2 ^ 32) % 2 ^ k) +
                            (2 ^ k * 2 ^ (32 - k)) * (2 ^ k * ((a / 2 ^ 32) / 2 ^ k) + (a / 2 ^ 32) % 2 ^ k) := by
                              rw [hloD, hhiD, hpow32]
                        _ = (a % 2 ^ 32) % 2 ^ k +
                            2 ^ k * (((a % 2 ^ 32) / 2 ^ k + ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k)) +
                              (2 ^ k * 2 ^ (32 - k)) * ((a / 2 ^ 32) / 2 ^ k)) := by ring
                        _ = (a % 2 ^ 32) % 2 ^ k +
                            2 ^ k * (((a % 2 ^ 32) / 2 ^ k + ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k)) +
                              2 ^ 32 * ((a / 2 ^ 32) / 2 ^ k)) := by rw [hpow32]
                    conv_lhs => rw [haSplit]
                    rw [Nat.add_mul_div_left _ _ hp1,
                      Nat.div_eq_of_lt (Nat.mod_lt _ hp1), Nat.zero_add]
                  refine ⟨rfl, rfl, k, by omega, rfl,
                    (((a % 2 ^ 32) / 2 ^ k + ((a / 2 ^ 32) % 2 ^ k) * 2 ^ (32 - k) : Nat) : F),
                    (((a / 2 ^ 32) / 2 ^ k : Nat) : F), by push_cast; rfl, ?_⟩
                  rw [hdivEq]; exact U64Val.recombine hloLt hhiLt
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hh0)] at hselH
              by_cases hh1 : ((1 : Nat) : F) = hiHalf
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hh1)] at hselH
                simp only [Option.some.injEq, Prod.mk.injEq] at hselH
                obtain ⟨rfl, rfl⟩ := hselH
                obtain ⟨vp, _, hcp, hma⟩ := evalExpr_letBind_inv hbrH
                obtain ⟨_, _, hsub_, hfp⟩ := evalExpr_call1_inv hcp
                obtain ⟨_, _, _, hs1, hs2, hops⟩ := evalExpr_binary_inv hsub_
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hs2
                simp only [evalBinOp, Except.ok.injEq] at hops; subst hops
                obtain ⟨rfl, m, hmLt, hmEq, rfl⟩ := pow2_u32_sound hp hfp
                simp only [MutValue.field.injEq] at hmEq
                have hvkEq : vk = ((m + 32 : Nat) : F) := by
                  push_cast
                  calc vk = vk - ((32 : Nat) : F) + ((32 : Nat) : F) := by ring
                    _ = (m : F) + ((32 : Nat) : F) := by rw [hmEq]
                    _ = (m : F) + 32 := by norm_num
                have hdivEq : a / 2 ^ (m + 32) = (a / 2 ^ 32) / 2 ^ m := by
                  rw [Nat.add_comm, Nat.pow_add, Nat.div_div_eq_div_mul]
                cases hma with
                | matchValue hscA hselA hbrA =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscA rfl
                  simp only [selectArm, MutPattern.bindings] at hselA
                  by_cases hahi0 : ((0 : Nat) : F) = a_hi
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                    obtain ⟨rfl, rfl⟩ := hselA
                    obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbrA
                    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
                    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
                    cases hst
                    have hahZ : a / 2 ^ 32 = 0 :=
                      (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
                        (hahi0.trans ha.2.2)).symm
                    exact ⟨rfl, rfl, m + 32, by omega, hvkEq, ((0 : Nat) : F), ((0 : Nat) : F), rfl,
                      by rw [hdivEq, hahZ, Nat.zero_div]; exact U64Val.zero⟩
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                    obtain ⟨rfl, rfl⟩ := hselA
                    have hp1 : 1 ≤ 2 ^ m := Nat.two_pow_pos m
                    have hpMax : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
                    obtain ⟨rfl, rfl, hret⟩ := evalExpr_divpow_check_inv hp sc ha.hi_lt hp1 hpMax
                      (by rw [ha.2.2]; rfl) rfl rfl rfl hbrA
                    obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
                    cases hst
                    have hqLt : (a / 2 ^ 32) / 2 ^ m < 2 ^ 32 :=
                      lt_of_le_of_lt (Nat.div_le_self _ _) ha.hi_lt
                    exact ⟨rfl, rfl, m + 32, by omega, hvkEq,
                      (((a / 2 ^ 32) / 2 ^ m : Nat) : F), ((0 : Nat) : F), rfl,
                      by rw [hdivEq]; exact U64Val.of_lt_limb hqLt⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hh1)] at hselH
                cases hselH

set_option maxHeartbeats 600000 in
theorem p_u64_shl_k_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi vk : F} {a : Nat} (ha : U64Val a_lo a_hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_shl_k" [.field a_lo, .field a_hi, .field vk] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ k : Nat, k < 64 ∧ vk = (k : F) ∧
        ∃ r_lo r_hi : F,
          res = .tuple [.field r_lo, .field r_hi,
                        .field ((if a * 2 ^ k < 2 ^ 64 then 0 else 1 : Nat) : F)] ∧
          U64Val r_lo r_hi ((a * 2 ^ k) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64ShlK (by simp [primFunctions])) hev
  simp only [pU64ShlK, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hk0 : ((0 : Nat) : F) = vk
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk0)] at hsel; simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
      cases hst
      have haLt : a < 2 ^ 64 := ha.1
      exact ⟨rfl, rfl, 0, by decide, hk0.symm, a_lo, a_hi,
        by simp only [Nat.pow_zero, Nat.mul_one, haLt, ↓reduceIte],
        by simpa only [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt haLt] using ha⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk0)] at hsel
      by_cases hk16 : ((16 : Nat) : F) = vk
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk16)] at hsel; simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, _, hc0, hp0, hr0⟩ := evalExpr_letTuple_inv hbr
        obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
        obtain ⟨rfl, lk, lc, hlk, hlc, haloEq, hres0⟩ := evalFn_store_eq (p_split16_sound hp) hfn0
        simp only [MutValue.tuple.injEq] at hres0; subst hres0
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
        have halNat : a % 2 ^ 32 = lk + 65536 * lc :=
          sc.inj (by have := ha.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
            (ha.2.1.symm.trans haloEq)
        obtain ⟨_, _, hrloE, hma⟩ := evalExpr_letBind_inv hr0
        obtain ⟨_, _, _, hm1, hm2, hopm⟩ := evalExpr_binary_inv hrloE
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2
        simp only [evalBinOp, Except.ok.injEq] at hopm; subst hopm
        cases hma with
        | matchValue hscA hselA hbrA =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscA rfl
          simp only [selectArm, MutPattern.bindings] at hselA
          by_cases hahi0 : ((0 : Nat) : F) = a_hi
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrA
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
            obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
            cases hst
            have hahZ : a / 2 ^ 32 = 0 :=
              (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
                (hahi0.trans ha.2.2)).symm
            have hprod : a * 2 ^ 16 = lk * 65536 + 2 ^ 32 * lc := by omega
            have hlt64 : a * 2 ^ 16 < 2 ^ 64 := by omega
            have hlk32 : lk * 65536 < 2 ^ 32 := by clear ha hprod hlt64; omega
            have hlc32 : lc < 2 ^ 32 := by clear ha hprod hlt64; omega
            refine ⟨rfl, rfl, 16, by decide, hk16.symm, ((lk * 65536 : Nat) : F), (lc : F),
              by simp only [hlt64, ↓reduceIte]; push_cast; rfl, ?_⟩
            rw [Nat.mod_eq_of_lt hlt64, hprod]; exact U64Val.recombine hlk32 hlc32
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            obtain ⟨_, _, _, hc1, hp1, hr1⟩ := evalExpr_letTuple_inv hbrA
            obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, hk_, ho_, hhk, hho, hahiEq, hres1⟩ := evalFn_store_eq (p_split16_sound hp) hfn1
            simp only [MutValue.tuple.injEq] at hres1; subst hres1
            simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hp1; subst hp1
            have hahNat : a / 2 ^ 32 = hk_ + 65536 * ho_ :=
              sc.inj (by have := ha.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
                (ha.2.2.symm.trans hahiEq)
            obtain ⟨_, _, hrhiE, hmo⟩ := evalExpr_letBind_inv hr1
            obtain ⟨_, _, _, ha1, ha2, hopa⟩ := evalExpr_binary_inv hrhiE
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
            obtain ⟨_, _, _, hm3, hm4, hopm2⟩ := evalExpr_binary_inv ha2
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm4
            simp only [evalBinOp, Except.ok.injEq] at hopm2; subst hopm2
            simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
            have hprod : a * 2 ^ 16 = (lk * 65536 + 2 ^ 32 * (lc + hk_ * 65536)) + 2 ^ 64 * ho_ := by omega
            have hmod : (a * 2 ^ 16) % 2 ^ 64 = lk * 65536 + 2 ^ 32 * (lc + hk_ * 65536) := by omega
            cases hmo with
            | matchValue hscO hselO hbrO =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscO rfl
              simp only [selectArm, MutPattern.bindings] at hselO
              by_cases ho0 : ((0 : Nat) : F) = (ho_ : F)
              · rw [ite_eq_left_of_eq_true _ _ (eq_true ho0)] at hselO; simp only [Option.some.injEq, Prod.mk.injEq] at hselO
                obtain ⟨rfl, rfl⟩ := hselO
                have hoZ : ho_ = 0 :=
                  (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) ho0).symm
                have hlt64 : a * 2 ^ 16 < 2 ^ 64 := by omega
                obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrO
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                cases hst
                have hlk32 : lk * 65536 < 2 ^ 32 := by clear ha hprod hmod hlt64; omega
                have hrhi32 : lc + hk_ * 65536 < 2 ^ 32 := by clear ha hprod hmod hlt64; omega
                refine ⟨rfl, rfl, 16, by decide, hk16.symm,
                  ((lk * 65536 : Nat) : F), ((lc + hk_ * 65536 : Nat) : F),
                  by simp only [hlt64, ↓reduceIte]; push_cast; rfl, ?_⟩
                rw [hmod]; exact U64Val.recombine hlk32 hrhi32
              · rw [ite_eq_right_of_eq_false _ _ (eq_false ho0)] at hselO; simp only [Option.some.injEq, Prod.mk.injEq] at hselO
                obtain ⟨rfl, rfl⟩ := hselO
                have hoPos : 1 ≤ ho_ := by
                  rcases Nat.eq_zero_or_pos ho_ with h0 | hp_
                  · exact absurd (by rw [h0]) ho0
                  · exact hp_
                have hge64 : ¬(a * 2 ^ 16 < 2 ^ 64) := by omega
                obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrO
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                cases hst
                have hlk32 : lk * 65536 < 2 ^ 32 := by clear ha hprod hmod hge64; omega
                have hrhi32 : lc + hk_ * 65536 < 2 ^ 32 := by clear ha hprod hmod hge64; omega
                refine ⟨rfl, rfl, 16, by decide, hk16.symm,
                  ((lk * 65536 : Nat) : F), ((lc + hk_ * 65536 : Nat) : F),
                  by simp only [hge64, ↓reduceIte]; push_cast; rfl, ?_⟩
                rw [hmod]; exact U64Val.recombine hlk32 hrhi32
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk16)] at hsel
        by_cases hk32 : ((32 : Nat) : F) = vk
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hk32)] at hsel; simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          cases hbr with
          | matchValue hscA hselA hbrA =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscA rfl
            simp only [selectArm, MutPattern.bindings] at hselA
            have hmod : (a * 2 ^ 32) % 2 ^ 64 = 0 + 2 ^ 32 * (a % 2 ^ 32) := by
              have ha1 := ha.1; omega
            by_cases hahi0 : ((0 : Nat) : F) = a_hi
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
              obtain ⟨rfl, rfl⟩ := hselA
              have hahZ : a / 2 ^ 32 = 0 :=
                (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
                  (hahi0.trans ha.2.2)).symm
              have hlt64 : a * 2 ^ 32 < 2 ^ 64 := by omega
              obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrA
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
              cases hst
              refine ⟨rfl, rfl, 32, by decide, hk32.symm, ((0 : Nat) : F), a_lo,
                by simp only [hlt64, ↓reduceIte], ?_⟩
              rw [hmod, ha.2.1]; exact U64Val.recombine (by decide) ha.lo_lt
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
              obtain ⟨rfl, rfl⟩ := hselA
              have hahPos : 1 ≤ a / 2 ^ 32 := by
                rcases Nat.eq_zero_or_pos (a / 2 ^ 32) with h0 | hp_
                · exact absurd (by rw [ha.2.2, h0]) hahi0
                · exact hp_
              have hge64 : ¬(a * 2 ^ 32 < 2 ^ 64) := by omega
              obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrA
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
              cases hst
              refine ⟨rfl, rfl, 32, by decide, hk32.symm, ((0 : Nat) : F), a_lo,
                by simp only [hge64, ↓reduceIte], ?_⟩
              rw [hmod, ha.2.1]; exact U64Val.recombine (by decide) ha.lo_lt
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hk32)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hiHalf, lk, lc, hk_, ho_, hmh⟩ := evalExpr_hint5_inv hbr key_tuple3_var_preserves
          cases hmh with
          | matchValue hscH hselH hbrH =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscH rfl
            simp only [selectArm, MutPattern.bindings] at hselH
            by_cases hh0 : ((0 : Nat) : F) = hiHalf
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hh0)] at hselH
              simp only [Option.some.injEq, Prod.mk.injEq] at hselH
              obtain ⟨rfl, rfl⟩ := hselH
              obtain ⟨vp, _, hcp, hr0⟩ := evalExpr_letBind_inv hbrH
              obtain ⟨_, _, hvk_, hfp⟩ := evalExpr_call1_inv hcp
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvk_ rfl
              obtain ⟨rfl, k, hkLt, hvkEq, rfl⟩ := pow2_u32_sound hp hfp
              simp only [MutValue.field.injEq] at hvkEq; subst hvkEq
              obtain ⟨vpc, _, hcpc, hr1⟩ := evalExpr_letBind_inv hr0
              obtain ⟨_, _, hsub_, hfpc⟩ := evalExpr_call1_inv hcpc
              obtain ⟨_, _, _, hs1, hs2, hops⟩ := evalExpr_binary_inv hsub_
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hs1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs2 rfl
              simp only [evalBinOp, Except.ok.injEq] at hops; subst hops
              obtain ⟨rfl, c, hcLt, hcEq, rfl⟩ := pow2_u32_sound hp hfpc
              simp only [MutValue.field.injEq] at hcEq
              have hcVal : c = 32 - k := by
                have hsumF : ((k + c : Nat) : F) = ((32 : Nat) : F) := by
                  push_cast; rw [← hcEq]; ring
                have hsumN : k + c = 32 :=
                  sc.inj (by unfold castBound; omega) (by unfold castBound; omega) hsumF
                omega
              have hkPos : 1 ≤ k := by omega
              subst hcVal
              have hpc1 : 1 ≤ 2 ^ (32 - k) := Nat.two_pow_pos _
              have hpcMax : 2 ^ (32 - k) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow32 : 2 ^ (32 - k) * 2 ^ k = 2 ^ 32 := by
                rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
              obtain ⟨rfl, rfl, hr2⟩ := evalExpr_divpow_check_inv hp sc ha.lo_lt hpc1 hpcMax
                (by rw [ha.2.1]; rfl) rfl rfl rfl hr1
              obtain ⟨_, _, hrloE, hma⟩ := evalExpr_letBind_inv hr2
              obtain ⟨_, _, _, hm1, hm2, hopm⟩ := evalExpr_binary_inv hrloE
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
              simp only [evalBinOp, Except.ok.injEq] at hopm; subst hopm
              have hlkLt : (a % 2 ^ 32) % 2 ^ (32 - k) < 2 ^ (32 - k) := Nat.mod_lt _ hpc1
              have hrloLt : ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k < 2 ^ 32 := by
                calc ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k
                    < 2 ^ (32 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlkLt (Nat.two_pow_pos k)
                  _ = 2 ^ 32 := hpow32
              have hlcLt : (a % 2 ^ 32) / 2 ^ (32 - k) < 2 ^ k := by
                rw [Nat.div_lt_iff_lt_mul hpc1, Nat.mul_comm, hpow32]; exact ha.lo_lt
              cases hma with
              | matchValue hscA hselA hbrA =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscA rfl
                simp only [selectArm, MutPattern.bindings] at hselA
                by_cases hahi0 : ((0 : Nat) : F) = a_hi
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                  obtain ⟨rfl, rfl⟩ := hselA
                  obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrA
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                  obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                  cases hst
                  have hahZ : a / 2 ^ 32 = 0 :=
                    (sc.inj (by unfold castBound; omega) (by have := ha.hi_lt; unfold castBound; omega)
                      (hahi0.trans ha.2.2)).symm
                  have hprod : a * 2 ^ k =
                      ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                      2 ^ 32 * ((a % 2 ^ 32) / 2 ^ (32 - k)) := by
                    have hloD := Nat.div_add_mod (a % 2 ^ 32) (2 ^ (32 - k))
                    have haEq : a = a % 2 ^ 32 := by omega
                    calc a * 2 ^ k = (2 ^ (32 - k) * ((a % 2 ^ 32) / 2 ^ (32 - k)) +
                          (a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k := by rw [hloD, ← haEq]
                      _ = ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                          (2 ^ (32 - k) * 2 ^ k) * ((a % 2 ^ 32) / 2 ^ (32 - k)) := by ring
                      _ = ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                          2 ^ 32 * ((a % 2 ^ 32) / 2 ^ (32 - k)) := by rw [hpow32]
                  have hlcLt32 : (a % 2 ^ 32) / 2 ^ (32 - k) < 2 ^ 32 :=
                    lt_trans hlcLt (Nat.pow_lt_pow_right (by decide) hkLt)
                  have hlt64 : a * 2 ^ k < 2 ^ 64 := by omega
                  refine ⟨rfl, rfl, k, by omega, rfl,
                    (((a % 2 ^ 32) % 2 ^ (32 - k) * 2 ^ k : Nat) : F),
                    (((a % 2 ^ 32) / 2 ^ (32 - k) : Nat) : F),
                    by simp only [hlt64, ↓reduceIte]; push_cast; rfl, ?_⟩
                  rw [Nat.mod_eq_of_lt hlt64, hprod]; exact U64Val.recombine hrloLt hlcLt32
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hahi0)] at hselA; simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                  obtain ⟨rfl, rfl⟩ := hselA
                  obtain ⟨rfl, rfl, hr3⟩ := evalExpr_divpow_check_inv hp sc ha.hi_lt hpc1 hpcMax
                    (by rw [ha.2.2]; rfl) rfl rfl rfl hbrA
                  obtain ⟨_, _, hrhiE, hmo⟩ := evalExpr_letBind_inv hr3
                  obtain ⟨_, _, _, ha1, ha2, hopa⟩ := evalExpr_binary_inv hrhiE
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
                  obtain ⟨_, _, _, hm3, hm4, hopm2⟩ := evalExpr_binary_inv ha2
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm4 rfl
                  simp only [evalBinOp, Except.ok.injEq] at hopm2; subst hopm2
                  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
                  have hhkLt : (a / 2 ^ 32) % 2 ^ (32 - k) < 2 ^ (32 - k) := Nat.mod_lt _ hpc1
                  have hrhiLt : (a % 2 ^ 32) / 2 ^ (32 - k) +
                      ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k < 2 ^ 32 := by
                    have h1 : ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k ≤ (2 ^ (32 - k) - 1) * 2 ^ k :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h2 : (2 ^ (32 - k) - 1) * 2 ^ k + 2 ^ k = 2 ^ 32 := by
                      have : (2 ^ (32 - k) - 1) * 2 ^ k + 1 * 2 ^ k = 2 ^ (32 - k) * 2 ^ k := by
                        rw [← Nat.add_mul, Nat.sub_add_cancel hpc1]
                      omega
                    omega
                  have hprod : a * 2 ^ k =
                      (((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                        2 ^ 32 * ((a % 2 ^ 32) / 2 ^ (32 - k) +
                          ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k)) +
                      2 ^ 64 * ((a / 2 ^ 32) / 2 ^ (32 - k)) := by
                    have hloD := Nat.div_add_mod (a % 2 ^ 32) (2 ^ (32 - k))
                    have hhiD := Nat.div_add_mod (a / 2 ^ 32) (2 ^ (32 - k))
                    have haFull : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
                    calc a * 2 ^ k
                        = ((2 ^ (32 - k) * ((a % 2 ^ 32) / 2 ^ (32 - k)) +
                            (a % 2 ^ 32) % 2 ^ (32 - k)) +
                          2 ^ 32 * (2 ^ (32 - k) * ((a / 2 ^ 32) / 2 ^ (32 - k)) +
                            (a / 2 ^ 32) % 2 ^ (32 - k))) * 2 ^ k := by rw [hloD, hhiD, ← haFull]
                      _ = ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                          (2 ^ (32 - k) * 2 ^ k) * ((a % 2 ^ 32) / 2 ^ (32 - k)) +
                          2 ^ 32 * (((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k) +
                          2 ^ 32 * (2 ^ (32 - k) * 2 ^ k) * ((a / 2 ^ 32) / 2 ^ (32 - k)) := by ring
                      _ = (((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                            2 ^ 32 * ((a % 2 ^ 32) / 2 ^ (32 - k) +
                              ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k)) +
                          2 ^ 64 * ((a / 2 ^ 32) / 2 ^ (32 - k)) := by rw [hpow32]; ring
                  have hmod : (a * 2 ^ k) % 2 ^ 64 =
                      ((a % 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k +
                      2 ^ 32 * ((a % 2 ^ 32) / 2 ^ (32 - k) +
                        ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k) := by
                    rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                  have hoLt32 : (a / 2 ^ 32) / 2 ^ (32 - k) < 2 ^ 32 :=
                    lt_of_le_of_lt (Nat.div_le_self _ _) ha.hi_lt
                  cases hmo with
                  | matchValue hscO hselO hbrO =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscO rfl
                    simp only [selectArm, MutPattern.bindings] at hselO
                    by_cases ho0 : ((0 : Nat) : F) = (((a / 2 ^ 32) / 2 ^ (32 - k) : Nat) : F)
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true ho0)] at hselO; simp only [Option.some.injEq, Prod.mk.injEq] at hselO
                      obtain ⟨rfl, rfl⟩ := hselO
                      have hoZ : (a / 2 ^ 32) / 2 ^ (32 - k) = 0 :=
                        (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) ho0).symm
                      have hlt64 : a * 2 ^ k < 2 ^ 64 := by rw [hprod, hoZ]; omega
                      obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrO
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                      cases hst
                      refine ⟨rfl, rfl, k, by omega, rfl,
                        (((a % 2 ^ 32) % 2 ^ (32 - k) * 2 ^ k : Nat) : F),
                        (((a % 2 ^ 32) / 2 ^ (32 - k) + ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k : Nat) : F),
                        by simp only [hlt64, ↓reduceIte]; push_cast; rfl, ?_⟩
                      rw [hmod]; exact U64Val.recombine hrloLt hrhiLt
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false ho0)] at hselO; simp only [Option.some.injEq, Prod.mk.injEq] at hselO
                      obtain ⟨rfl, rfl⟩ := hselO
                      have hoPos : 1 ≤ (a / 2 ^ 32) / 2 ^ (32 - k) := by
                        rcases Nat.eq_zero_or_pos ((a / 2 ^ 32) / 2 ^ (32 - k)) with h0 | hp_
                        · exact absurd (by rw [h0]) ho0
                        · exact hp_
                      have hge64 : ¬(a * 2 ^ k < 2 ^ 64) := by
                        rw [hprod]
                        have : 2 ^ 64 ≤ 2 ^ 64 * ((a / 2 ^ 32) / 2 ^ (32 - k)) :=
                          Nat.le_mul_of_pos_right _ (by omega)
                        omega
                      obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrO
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                      cases hst
                      refine ⟨rfl, rfl, k, by omega, rfl,
                        (((a % 2 ^ 32) % 2 ^ (32 - k) * 2 ^ k : Nat) : F),
                        (((a % 2 ^ 32) / 2 ^ (32 - k) + ((a / 2 ^ 32) % 2 ^ (32 - k)) * 2 ^ k : Nat) : F),
                        by simp only [hge64, ↓reduceIte]; push_cast; rfl, ?_⟩
                      rw [hmod]; exact U64Val.recombine hrloLt hrhiLt
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hh0)] at hselH
              by_cases hh1 : ((1 : Nat) : F) = hiHalf
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hh1)] at hselH
                simp only [Option.some.injEq, Prod.mk.injEq] at hselH
                obtain ⟨rfl, rfl⟩ := hselH
                obtain ⟨vp, _, hcp, hr0⟩ := evalExpr_letBind_inv hbrH
                obtain ⟨_, _, hsub_, hfp⟩ := evalExpr_call1_inv hcp
                obtain ⟨_, _, _, hs1, hs2, hops⟩ := evalExpr_binary_inv hsub_
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hs2
                simp only [evalBinOp, Except.ok.injEq] at hops; subst hops
                obtain ⟨rfl, m, hmLt, hmEq, rfl⟩ := pow2_u32_sound hp hfp
                simp only [MutValue.field.injEq] at hmEq
                have hvkEq : vk = ((m + 32 : Nat) : F) := by
                  push_cast
                  calc vk = vk - ((32 : Nat) : F) + ((32 : Nat) : F) := by ring
                    _ = (m : F) + ((32 : Nat) : F) := by rw [hmEq]
                    _ = (m : F) + 32 := by norm_num
                obtain ⟨vpc, _, hcpc, hr1⟩ := evalExpr_letBind_inv hr0
                obtain ⟨_, _, hsub2, hfpc⟩ := evalExpr_call1_inv hcpc
                obtain ⟨_, _, _, hs3, hs4, hops2⟩ := evalExpr_binary_inv hsub2
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hs3
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs4 rfl
                simp only [evalBinOp, Except.ok.injEq] at hops2; subst hops2
                obtain ⟨rfl, c, hcLt, hcEq, rfl⟩ := pow2_u32_sound hp hfpc
                simp only [MutValue.field.injEq] at hcEq
                have hcVal : c = 32 - m := by
                  have hsumF : ((m + 32 + c : Nat) : F) = ((64 : Nat) : F) := by
                    push_cast; rw [← hcEq, hvkEq]; push_cast; ring
                  have hsumN : m + 32 + c = 64 :=
                    sc.inj (by unfold castBound; omega) (by unfold castBound; omega) hsumF
                  omega
                have hmPos : 1 ≤ m := by omega
                subst hcVal
                have hpc1 : 1 ≤ 2 ^ (32 - m) := Nat.two_pow_pos _
                have hpcMax : 2 ^ (32 - m) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
                have hpow32 : 2 ^ (32 - m) * 2 ^ m = 2 ^ 32 := by
                  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
                obtain ⟨rfl, rfl, hr2⟩ := evalExpr_divpow_check_inv hp sc ha.lo_lt hpc1 hpcMax
                  (by rw [ha.2.1]; rfl) rfl rfl rfl hr1
                obtain ⟨_, _, hrhiE, hmo⟩ := evalExpr_letBind_inv hr2
                obtain ⟨_, _, _, hm1, hm2, hopm⟩ := evalExpr_binary_inv hrhiE
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
                simp only [evalBinOp, Except.ok.injEq] at hopm; subst hopm
                have hlkLt : (a % 2 ^ 32) % 2 ^ (32 - m) < 2 ^ (32 - m) := Nat.mod_lt _ hpc1
                have hrhiLt : ((a % 2 ^ 32) % 2 ^ (32 - m)) * 2 ^ m < 2 ^ 32 := by
                  calc ((a % 2 ^ 32) % 2 ^ (32 - m)) * 2 ^ m
                      < 2 ^ (32 - m) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hlkLt (Nat.two_pow_pos m)
                    _ = 2 ^ 32 := hpow32
                have hprod : a * 2 ^ (m + 32) =
                    (0 + 2 ^ 32 * (((a % 2 ^ 32) % 2 ^ (32 - m)) * 2 ^ m)) +
                    2 ^ 64 * ((a % 2 ^ 32) / 2 ^ (32 - m) + (a / 2 ^ 32) * 2 ^ m) := by
                  have hloD := Nat.div_add_mod (a % 2 ^ 32) (2 ^ (32 - m))
                  have haFull : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
                  have hpowM : 2 ^ (m + 32) = 2 ^ 32 * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
                  calc a * 2 ^ (m + 32)
                      = (2 ^ (32 - m) * ((a % 2 ^ 32) / 2 ^ (32 - m)) +
                          (a % 2 ^ 32) % 2 ^ (32 - m) + 2 ^ 32 * (a / 2 ^ 32)) * (2 ^ 32 * 2 ^ m) := by
                        rw [hloD, ← haFull, ← hpowM]
                    _ = 2 ^ 32 * (((a % 2 ^ 32) % 2 ^ (32 - m)) * 2 ^ m) +
                        2 ^ 32 * (2 ^ (32 - m) * 2 ^ m) * ((a % 2 ^ 32) / 2 ^ (32 - m)) +
                        2 ^ 64 * ((a / 2 ^ 32) * 2 ^ m) := by ring
                    _ = (0 + 2 ^ 32 * (((a % 2 ^ 32) % 2 ^ (32 - m)) * 2 ^ m)) +
                        2 ^ 64 * ((a % 2 ^ 32) / 2 ^ (32 - m) + (a / 2 ^ 32) * 2 ^ m) := by
                      rw [hpow32]; ring
                have hmod : (a * 2 ^ (m + 32)) % 2 ^ 64 =
                    0 + 2 ^ 32 * (((a % 2 ^ 32) % 2 ^ (32 - m)) * 2 ^ m) := by
                  rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                have hlcLt32 : (a % 2 ^ 32) / 2 ^ (32 - m) < 2 ^ 32 :=
                  lt_of_le_of_lt (Nat.div_le_self _ _) ha.lo_lt
                cases hmo with
                | matchValue hscO hselO hbrO =>
                  obtain ⟨_, _, _, ha1, ha2, hopa⟩ := evalExpr_binary_inv hscO
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2 rfl
                  simp only [evalBinOp, Except.ok.injEq] at hopa; subst hopa
                  have hsumCast : (((a % 2 ^ 32) / 2 ^ (32 - m) : Nat) : F) + a_hi =
                      (((a % 2 ^ 32) / 2 ^ (32 - m) + a / 2 ^ 32 : Nat) : F) := by
                    rw [ha.2.2]; push_cast; rfl
                  rw [hsumCast] at hselO
                  simp only [selectArm, MutPattern.bindings] at hselO
                  by_cases ho0 : ((0 : Nat) : F) = (((a % 2 ^ 32) / 2 ^ (32 - m) + a / 2 ^ 32 : Nat) : F)
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true ho0)] at hselO; simp only [Option.some.injEq, Prod.mk.injEq] at hselO
                    obtain ⟨rfl, rfl⟩ := hselO
                    have hsumZ : (a % 2 ^ 32) / 2 ^ (32 - m) + a / 2 ^ 32 = 0 :=
                      (sc.inj (by unfold castBound; omega)
                        (by have := ha.hi_lt; unfold limbLimit castBound at *; omega) ho0).symm
                    obtain ⟨hlcZ, hahZ⟩ := Nat.add_eq_zero_iff.mp hsumZ
                    have hlt64 : a * 2 ^ (m + 32) < 2 ^ 64 := by
                      rw [hprod, hlcZ, hahZ]
                      simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
                      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrhiLt (by decide)) (by decide)
                    obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrO
                    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                    cases hst
                    refine ⟨rfl, rfl, m + 32, by omega, hvkEq,
                      ((0 : Nat) : F), (((a % 2 ^ 32) % 2 ^ (32 - m) * 2 ^ m : Nat) : F),
                      by simp only [hlt64, ↓reduceIte]; push_cast; rfl, ?_⟩
                    rw [hmod]; exact U64Val.recombine (by decide) hrhiLt
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false ho0)] at hselO; simp only [Option.some.injEq, Prod.mk.injEq] at hselO
                    obtain ⟨rfl, rfl⟩ := hselO
                    have hsumPos : 1 ≤ (a % 2 ^ 32) / 2 ^ (32 - m) + a / 2 ^ 32 := by
                      rcases Nat.eq_zero_or_pos ((a % 2 ^ 32) / 2 ^ (32 - m) + a / 2 ^ 32) with h0 | hp_
                      · exact absurd (by rw [h0]) ho0
                      · exact hp_
                    have hovfPos : 1 ≤ (a % 2 ^ 32) / 2 ^ (32 - m) + (a / 2 ^ 32) * 2 ^ m := by
                      have : 1 ≤ 2 ^ m := Nat.two_pow_pos m
                      have : a / 2 ^ 32 ≤ (a / 2 ^ 32) * 2 ^ m := Nat.le_mul_of_pos_right _ this
                      omega
                    have hge64 : ¬(a * 2 ^ (m + 32) < 2 ^ 64) := by
                      rw [hprod]
                      have : 2 ^ 64 ≤ 2 ^ 64 * ((a % 2 ^ 32) / 2 ^ (32 - m) + (a / 2 ^ 32) * 2 ^ m) :=
                        Nat.le_mul_of_pos_right _ hovfPos
                      omega
                    obtain ⟨t1, t2, t3, _, _, ht1, ht2, ht3, rfl⟩ := evalExpr_tuple3_inv hbrO
                    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
                    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht3
                    cases hst
                    refine ⟨rfl, rfl, m + 32, by omega, hvkEq,
                      ((0 : Nat) : F), (((a % 2 ^ 32) % 2 ^ (32 - m) * 2 ^ m : Nat) : F),
                      by simp only [hge64, ↓reduceIte]; push_cast; rfl, ?_⟩
                    rw [hmod]; exact U64Val.recombine (by decide) hrhiLt
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hh1)] at hselH
                cases hselH

theorem p_shr_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_shr"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a / 2 ^ b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a / 2 ^ b)) ∧
      IxCC.Lam.Prim.sem .natShr [a, b] = some (.nat (a / 2 ^ b)) := by
  have hsem : IxCC.Lam.Prim.sem .natShr [a, b] = some (.nat (a / 2 ^ b)) := by
    change some (IxCC.Src.PrimResult.nat (if a.log2 < b then 0 else a / 2 ^ b)) =
      some (.nat (a / 2 ^ b))
    rw [natShr_eval2_eq_div]
  have hbody := evalFn_fn_inv (hp.hasFn pShr (by simp [primFunctions])) hev
  simp only [pShr, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hbhi0 : ((0 : Nat) : F) = b_hi
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbhi0)] at hsel; simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hbhZ : b / 2 ^ 32 = 0 :=
        (sc.inj (by unfold castBound; omega) (by have := hb.hi_lt; unfold castBound; omega)
          (hbhi0.trans hb.2.2)).symm
      obtain ⟨ge64, hmg⟩ := evalExpr_hint1_inv hbr key_var_preserves
      cases hmg with
      | matchValue hscG hselG hbrG =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscG rfl
        simp only [selectArm, MutPattern.bindings] at hselG
        by_cases hg0 : ((0 : Nat) : F) = ge64
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hg0)] at hselG
          simp only [Option.some.injEq, Prod.mk.injEq] at hselG
          obtain ⟨rfl, rfl⟩ := hselG
          obtain ⟨_, _, _, _, _, _, hv1, hv2, hv3, hfk⟩ := evalExpr_call3_inv hbrG
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
          obtain ⟨rfl, rfl, k, hk, hbkEq, r_lo, r_hi, rfl, hu⟩ := p_u64_shr_k_sound hp sc ha hfk
          have hbk : b = k := by
            have hmod : b % 2 ^ 32 = b := by omega
            exact sc.inj (by have := hb.lo_lt; unfold castBound; omega)
              (by unfold castBound; omega) (by rw [← hmod]; exact hb.2.1.symm.trans hbkEq)
          subst hbk
          exact ⟨rfl, rfl, hu.1, ⟨r_lo, r_hi, rfl, hu⟩, hsem⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hg0)] at hselG
          by_cases hg1 : ((1 : Nat) : F) = ge64
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hg1)] at hselG
            simp only [Option.some.injEq, Prod.mk.injEq] at hselG
            obtain ⟨rfl, rfl⟩ := hselG
            obtain ⟨_, _, hcr, hret⟩ := evalExpr_seq_inv hbrG
            obtain ⟨_, _, hsub_, hfr⟩ := evalExpr_call1_inv hcr
            obtain ⟨_, _, _, hs1, hs2, hops⟩ := evalExpr_binary_inv hsub_
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hs2
            simp only [evalBinOp, Except.ok.injEq] at hops; subst hops
            obtain ⟨rfl, _, d, hd, hdEq⟩ := evalFn_store_eq (range32_sound hp) hfr
            have hbGe : 64 ≤ b := by
              have hsumF : ((b % 2 ^ 32 : Nat) : F) = ((64 + d : Nat) : F) := by
                rw [← hb.2.1]; push_cast; rw [← hdEq]; ring
              have hsumN : b % 2 ^ 32 = 64 + d :=
                sc.inj (by have := hb.lo_lt; unfold castBound; omega)
                  (by unfold limbLimit castBound at *; omega) hsumF
              omega
            obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
            obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
            cases hst
            have hdiv0 : a / 2 ^ b = 0 :=
              Nat.div_eq_of_lt (lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) hbGe))
            exact ⟨rfl, rfl, by rw [hdiv0]; unfold natLimit; omega,
              ⟨((0 : Nat) : F), ((0 : Nat) : F), rfl, by rw [hdiv0]; exact U64Val.zero⟩, hsem⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hg1)] at hselG
            cases hselG
    · simp only [hbhi0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hbhPos : 1 ≤ b / 2 ^ 32 := by
        rcases Nat.eq_zero_or_pos (b / 2 ^ 32) with h0 | hp_
        · exact absurd (by rw [hb.2.2, h0]) hbhi0
        · exact hp_
      have hbGe : 64 ≤ b := by omega
      obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
      cases hst
      have hdiv0 : a / 2 ^ b = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) hbGe))
      exact ⟨rfl, rfl, by rw [hdiv0]; unfold natLimit; omega,
        ⟨((0 : Nat) : F), ((0 : Nat) : F), rfl, by rw [hdiv0]; exact U64Val.zero⟩, hsem⟩

theorem p_shl_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_shl"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a * 2 ^ b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a * 2 ^ b)) ∧
      IxCC.Lam.Prim.sem .natShl [a, b] = some (.nat (a * 2 ^ b)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pShl (by simp [primFunctions])) hev
  simp only [pShl, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  rcases evalExpr_match_tuple2_zero_inv rfl rfl hbody with ⟨halo0, hahi0, hbr0⟩ | ⟨_, hbr1⟩
  · have ha0 : a = 0 := (U64Val.lo_hi_eq_iff sc ha U64Val.zero).mp ⟨halo0, hahi0⟩
    subst ha0
    obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
    cases hst
    exact ⟨rfl, rfl, by simp [natLimit],
      ⟨((0 : Nat) : F), ((0 : Nat) : F), rfl, by simpa using U64Val.zero (F := F)⟩, rfl⟩
  · obtain ⟨_, _, hassB, hr1⟩ := evalExpr_seq_inv hbr1
    obtain ⟨_, _, _, hlx, hrx, hxyB, _⟩ := evalExpr_assertEq_inv hassB
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx
    simp only [MutValue.field.injEq] at hxyB
    have hbhZ : b / 2 ^ 32 = 0 :=
      sc.inj (by have := hb.hi_lt; unfold castBound; omega) (by unfold castBound; omega)
        (hb.2.2.symm.trans hxyB)
    obtain ⟨_, _, _, hcshl, hpshl, hr2⟩ := evalExpr_letTuple_inv hr1
    obtain ⟨_, _, _, _, _, _, hv1, hv2, hv3, hfshl⟩ := evalExpr_call3_inv hcshl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
    obtain ⟨rfl, k, hk, hbkEq, r_lo, r_hi, hresS, hu⟩ :=
      evalFn_store_eq (p_u64_shl_k_sound hp sc ha) hfshl
    have hbk : b = k := by
      have hmod : b % 2 ^ 32 = b := by omega
      exact sc.inj (by have := hb.lo_lt; unfold castBound; omega)
        (by unfold castBound; omega) (by rw [← hmod]; exact hb.2.1.symm.trans hbkEq)
    subst hbk
    simp only [MutValue.tuple.injEq] at hresS; subst hresS
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
      List.cons_append, List.nil_append, Option.some.injEq] at hpshl; subst hpshl
    obtain ⟨_, _, hassOvf, hret⟩ := evalExpr_seq_inv hr2
    obtain ⟨_, _, _, hlo_, hro_, hxyO, _⟩ := evalExpr_assertEq_inv hassOvf
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlo_ rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hro_
    simp only [MutValue.field.injEq] at hxyO
    have hovf0 : (if a * 2 ^ b < 2 ^ 64 then 0 else 1) = 0 :=
      sc.inj (by split_ifs <;> unfold castBound <;> omega) (by unfold castBound; omega) hxyO
    have hlt64 : a * 2 ^ b < 2 ^ 64 := by
      split at hovf0
      · assumption
      · omega
    obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
    cases hst
    rw [Nat.mod_eq_of_lt hlt64] at hu
    exact ⟨rfl, rfl, hlt64, ⟨r_lo, r_hi, rfl, hu⟩, rfl⟩

/-! ### Group C Soundness: Stage-W1 Word Masking, Width-Checking, and Wrapping Helpers -/

theorem p_mask8_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {lo hi : F} {a : Nat} (ha : U64Val lo hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mask8" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a % 2 ^ 8) := by
  have hbody := evalFn_fn_inv (hp.hasFn pMask8 (by simp [primFunctions])) hev
  simp only [pMask8, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨b0, b1, b2, b3, hr0⟩ := evalExpr_hint4_inv hbody key_var_preserves
  obtain ⟨_, _, hc0, hr1⟩ := evalExpr_seq_inv hr0
  obtain ⟨_, _, _, _, hv0, hv1, hfn0⟩ := evalExpr_call2_inv hc0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, _, n0, n1, hn0, hn1, hb0, hb1⟩ := u8_pair_range_sound hp hfn0
  simp only [MutValue.field.injEq] at hb0 hb1; subst hb0; subst hb1
  obtain ⟨_, _, hc2, hr3⟩ := evalExpr_seq_inv hr1
  obtain ⟨_, _, _, _, hv2, hv3, hfn2⟩ := evalExpr_call2_inv hc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, _, n2, n3, hn2, hn3, hb2, hb3⟩ := u8_pair_range_sound hp hfn2
  simp only [MutValue.field.injEq] at hb2 hb3; subst hb2; subst hb3
  obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hr3
  obtain ⟨lx, rx, _, hlx, hrx, heqxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrx
  simp only [MutValue.field.injEq] at heqxy
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
  cases hst
  have hloNat : a % 2 ^ 32 = n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 := by
    apply sc.inj (by have := ha.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
    rw [ha.2.1] at heqxy; push_cast; simpa using heqxy
  have hmod8 : a % 2 ^ 8 = n0 := by
    have : a % 2 ^ 8 = (a % 2 ^ 32) % 256 := (Nat.mod_mod_of_dvd a (by decide)).symm
    omega
  exact ⟨rfl, rfl, (n0 : F), ((0 : Nat) : F), rfl,
    by rw [hmod8]; exact U64Val.of_lt_limb (by omega)⟩

theorem p_mask16_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {lo hi : F} {a : Nat} (ha : U64Val lo hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mask16" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a % 2 ^ 16) := by
  have hbody := evalFn_fn_inv (hp.hasFn pMask16 (by simp [primFunctions])) hev
  simp only [pMask16, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, hvlo, hfn⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvlo rfl
  obtain ⟨rfl, rfl, lo16, hi16, hlo16, hhi16, hloEq, hres⟩ := p_split16_sound hp hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
  cases hst
  have hloNat : a % 2 ^ 32 = lo16 + 65536 * hi16 :=
    sc.inj (by have := ha.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
      (ha.2.1.symm.trans hloEq)
  have hmod16 : a % 2 ^ 16 = lo16 := by
    have : a % 2 ^ 16 = (a % 2 ^ 32) % 65536 := (Nat.mod_mod_of_dvd a (by decide)).symm
    omega
  exact ⟨rfl, rfl, (lo16 : F), ((0 : Nat) : F), rfl,
    by rw [hmod16]; exact U64Val.of_lt_limb (by omega)⟩

theorem p_mask32_sound {prog : MutProgram F} (hp : HasPrims prog)
    {lo hi : F} {a : Nat} (ha : U64Val lo hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mask32" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧ U64Val r_lo r_hi (a % 2 ^ 32) := by
  have hbody := evalFn_fn_inv (hp.hasFn pMask32 (by simp [primFunctions])) hev
  simp only [pMask32, MutFunction.map, MutExpr.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbody
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
  cases hst
  exact ⟨rfl, rfl, lo, ((0 : Nat) : F), rfl, by rw [ha.2.1]; exact U64Val.of_lt_limb ha.lo_lt⟩

theorem p_check_w8_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {lo hi : F} {a : Nat} (ha : U64Val lo hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_check_w8" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧ a < 2 ^ 8 := by
  have hbody := evalFn_fn_inv (hp.hasFn pCheckW8 (by simp [primFunctions])) hev
  simp only [pCheckW8, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, hass, hcall⟩ := evalExpr_seq_inv hbody
  obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx
  simp only [MutValue.field.injEq] at hxy
  obtain ⟨_, _, hvlo, hfn⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvlo rfl
  obtain ⟨hst, rfl, n, hn, hloEq⟩ := u8_range_sound hp hfn
  cases hst
  simp only [MutValue.field.injEq] at hloEq
  have haEq : a = n := U64Val.eq_of_eq sc ha
    (by rw [hloEq, hxy]; exact U64Val.of_lt_limb (by omega))
  exact ⟨rfl, rfl, rfl, by omega⟩

theorem p_check_w16_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {lo hi : F} {a : Nat} (ha : U64Val lo hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_check_w16" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧ a < 2 ^ 16 := by
  have hbody := evalFn_fn_inv (hp.hasFn pCheckW16 (by simp [primFunctions])) hev
  simp only [pCheckW16, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, hass, hcall⟩ := evalExpr_seq_inv hbody
  obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx
  simp only [MutValue.field.injEq] at hxy
  obtain ⟨_, _, hvlo, hfn⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvlo rfl
  obtain ⟨rfl, rfl, rfl, n, hn, hloEq⟩ := range16_sound hp hfn
  have haEq : a = n := U64Val.eq_of_eq sc ha
    (by rw [hloEq, hxy]; exact U64Val.of_lt_limb (by omega))
  exact ⟨rfl, rfl, rfl, by omega⟩

theorem p_check_w32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {lo hi : F} {a : Nat} (ha : U64Val lo hi a)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_check_w32" [.field lo, .field hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧ a < 2 ^ 32 := by
  have hbody := evalFn_fn_inv (hp.hasFn pCheckW32 (by simp [primFunctions])) hev
  simp only [pCheckW32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, hass, hcall⟩ := evalExpr_seq_inv hbody
  obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrx
  simp only [MutValue.field.injEq] at hxy
  obtain ⟨_, _, hvlo, hfn⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvlo rfl
  obtain ⟨rfl, rfl, rfl, n, hn, hloEq⟩ := range32_sound hp hfn
  have haEq : a = n := U64Val.eq_of_eq sc ha
    (by rw [hloEq, hxy]; exact U64Val.of_lt_limb hn)
  exact ⟨rfl, rfl, rfl, by unfold limbLimit at hn; omega⟩

theorem p_u64_add_wrap_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_add_wrap"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        U64Val r_lo r_hi ((a + b) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64AddWrap (by simp [primFunctions])) hev
  simp only [pU64AddWrap, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, hu⟩ := p_u64_add_c_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  exact ⟨rfl, rfl, r_lo, r_hi, rfl, hu⟩

theorem p_u64_sub_wrap_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_sub_wrap"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        U64Val r_lo r_hi ((2 ^ 64 - b + a) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64SubWrap (by simp [primFunctions])) hev
  simp only [pU64SubWrap, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, hu⟩ := p_u64_sub_b_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hwrap : (if a < b then 2 ^ 64 + a - b else a - b) = (2 ^ 64 - b + a) % 2 ^ 64 := by
    have ha1 := ha.1; have hb1 := hb.1
    split_ifs <;> omega
  rw [hwrap] at hu
  exact ⟨rfl, rfl, r_lo, r_hi, rfl, hu⟩

theorem p_u64_mul_wrap_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_mul_wrap"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        U64Val r_lo r_hi ((a * b) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64MulWrap (by simp [primFunctions])) hev
  simp only [pU64MulWrap, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, hcall, hpat, hret⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨_, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
  obtain ⟨rfl, rfl, r_lo, r_hi, hres, hu⟩ := p_u64_mul_w_sound hp sc ha hb hfn
  simp only [MutValue.tuple.injEq] at hres; subst hres
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  exact ⟨rfl, rfl, r_lo, r_hi, rfl, hu⟩

private theorem evalExpr_shift_mask_inv {prog : MutProgram F} (hp : HasPrims prog)
    (sc : SmallCast F) (w : IxCC.Src.Width) {a_lo a_hi b_lo b_hi : F} {b : Nat}
    (hb : U64Val b_lo b_hi b) {msg : String} {cont : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog
      [("a_lo", .field a_lo), ("a_hi", .field a_hi),
       ("b_lo", .field b_lo), ("b_hi", .field b_hi),
       ("mask", .field ((w.bits - 1 : Nat) : F))]
      (.letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (.var "b_lo") "prim.range32")
        (.letValue (.bind "k")
          (.matchValue (.tuple [.var "b1", .var "b2", .var "b3"])
            [ (.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F)],
                .letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                  (.call "u8_bitops" [.var "b_lo", .var "mask"])
                  (.var "k0")),
              (.wildcard,
                .letValue .wildcard (.call "u8_pair_range" [.var "b1", .var "b2"])
                  (.letValue .wildcard (.call "u8_range" [.var "b3"])
                    (.letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                      (.call "u8_bitops" [.var "b0", .var "mask"])
                      (.letValue .wildcard
                        (.assertEq { message := some msg, runtimeCheck := true } (.var "b_lo")
                          (.binary .add (.binary .add (.binary .add (.var "b0")
                            (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")))
                            (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2")))
                            (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3"))))
                        (.var "k0"))))) ])
          cont)) s res s') :
    ∃ b0 b1 b2 b3 : F,
      EvalExpr prog
        (("k", .field ((b % w.bits : Nat) : F)) ::
         ("b0", .field b0) :: ("b1", .field b1) :: ("b2", .field b2) :: ("b3", .field b3) ::
         [("a_lo", .field a_lo), ("a_hi", .field a_hi),
          ("b_lo", .field b_lo), ("b_hi", .field b_hi),
          ("mask", .field ((w.bits - 1 : Nat) : F))])
        cont s res s' := by
  obtain ⟨b0, b1, b2, b3, hr0⟩ := evalExpr_hint4_inv h key_var_preserves
  obtain ⟨vk, mid, hmk, hcont⟩ := evalExpr_letBind_inv hr0
  have hmaskLt : w.bits - 1 < 256 := by cases w <;> decide
  have hkEq : mid = s ∧ vk = .field ((b % w.bits : Nat) : F) := by
    rcases evalExpr_match_tuple3_zero_inv rfl rfl rfl hmk with ⟨_, _, _, hfast⟩ | ⟨_, hslow⟩
    · obtain ⟨_, _, _, hc0, hp0, hret⟩ := evalExpr_letTuple_inv hfast
      obtain ⟨_, _, _, _, hv1, hv2, hfb⟩ := evalExpr_call2_inv hc0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
      obtain ⟨rfl, bl, mN, hbl, hmN, hblEq, hmEq, hresB⟩ := u8_bitops_sound hp hfb
      simp only [MutValue.field.injEq] at hblEq hmEq
      have hblN : b % 2 ^ 32 = bl := sc.inj (by have := hb.lo_lt; unfold castBound; omega)
        (by unfold castBound; omega) (hb.2.1.symm.trans hblEq)
      have hmNat : w.bits - 1 = mN := sc.inj (by unfold castBound; omega)
        (by unfold castBound; omega) hmEq
      simp only [MutValue.tuple.injEq] at hresB; subst hresB
      simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hret rfl
      exact ⟨rfl, by rw [← hblN, ← hmNat, mod_limb_and_bits_sub_one]⟩
    · obtain ⟨_, _, hc12, hr1⟩ := evalExpr_seq_inv hslow
      obtain ⟨_, _, _, _, hv1, hv2, hf12⟩ := evalExpr_call2_inv hc12
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
      obtain ⟨rfl, _, n1, n2, hn1, hn2, hb1Eq, hb2Eq⟩ := u8_pair_range_sound hp hf12
      simp only [MutValue.field.injEq] at hb1Eq hb2Eq; subst hb1Eq; subst hb2Eq
      obtain ⟨_, _, hc3, hr2⟩ := evalExpr_seq_inv hr1
      obtain ⟨_, _, hv3, hf3⟩ := evalExpr_call1_inv hc3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
      obtain ⟨rfl, _, n3, hn3, hb3Eq⟩ := u8_range_sound hp hf3
      simp only [MutValue.field.injEq] at hb3Eq; subst hb3Eq
      obtain ⟨_, _, _, hc0, hp0, hr3⟩ := evalExpr_letTuple_inv hr2
      obtain ⟨_, _, _, _, hv0, hvm, hfb⟩ := evalExpr_call2_inv hc0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvm rfl
      obtain ⟨rfl, n0, mN, hn0, hmN, hb0Eq, hmEq, hresB⟩ := u8_bitops_sound hp hfb
      simp only [MutValue.field.injEq] at hb0Eq hmEq; subst hb0Eq
      have hmNat : w.bits - 1 = mN := sc.inj (by unfold castBound; omega)
        (by unfold castBound; omega) hmEq
      simp only [MutValue.tuple.injEq] at hresB; subst hresB
      simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
      obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hr3
      obtain ⟨_, _, _, hlx, hrx, heqxy, _⟩ := evalExpr_assertEq_inv hass
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrx
      simp only [MutValue.field.injEq] at heqxy
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hret rfl
      have hblN : b % 2 ^ 32 = n0 + 2 ^ 8 * (n1 + 256 * n2 + 65536 * n3) := by
        apply sc.inj (by have := hb.lo_lt; unfold castBound; omega) (by unfold castBound; omega)
        rw [hb.2.1] at heqxy; rw [heqxy]; push_cast; ring
      have handEq : (b % 2 ^ 32) &&& mN = n0 &&& mN := by
        have hm0 : mN = mN + 2 ^ 8 * 0 := by omega
        rw [hblN, hm0, land_limb_combine (w := 8) hn0 hmN]
        simp
      exact ⟨rfl, by rw [← handEq, ← hmNat, mod_limb_and_bits_sub_one]⟩
  obtain ⟨rfl, rfl⟩ := hkEq
  exact ⟨b0, b1, b2, b3, hcont⟩

theorem p_u64_shl_wrap_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    (w : IxCC.Src.Width)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_shl_wrap"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi, .field ((w.bits - 1 : Nat) : F)]
      (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        U64Val r_lo r_hi ((a <<< (b % w.bits)) % 2 ^ 64) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64ShlWrap (by simp [primFunctions])) hev
  simp only [pU64ShlWrap, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, _, hr1⟩ := evalExpr_shift_mask_inv hp sc w hb hbody
  obtain ⟨_, _, _, hcs, hps, hret⟩ := evalExpr_letTuple_inv hr1
  obtain ⟨_, _, _, _, _, _, hv1, hv2, hv3, hfs⟩ := evalExpr_call3_inv hcs
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, k, hk, hkEq, r_lo, r_hi, hresS, hu⟩ :=
    evalFn_store_eq (p_u64_shl_k_sound hp sc ha) hfs
  have hkMod : b % w.bits = k := sc.inj
    (by cases w <;> exact lt_of_lt_of_le (Nat.mod_lt b (by decide)) (by unfold castBound; decide))
    (by unfold castBound; omega) hkEq
  subst hkMod
  simp only [MutValue.tuple.injEq] at hresS; subst hresS
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hps; subst hps
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  rw [← Nat.shiftLeft_eq] at hu
  exact ⟨rfl, rfl, r_lo, r_hi, rfl, hu⟩

theorem p_u64_shr_wrap_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    (w : IxCC.Src.Width)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : U64Val a_lo a_hi a) (hb : U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_u64_shr_wrap"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi, .field ((w.bits - 1 : Nat) : F)]
      (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      ∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        U64Val r_lo r_hi (a >>> (b % w.bits)) := by
  have hbody := evalFn_fn_inv (hp.hasFn pU64ShrWrap (by simp [primFunctions])) hev
  simp only [pU64ShrWrap, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨_, _, _, _, hr1⟩ := evalExpr_shift_mask_inv hp sc w hb hbody
  obtain ⟨_, _, _, _, _, _, hv1, hv2, hv3, hfs⟩ := evalExpr_call3_inv hr1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
  obtain ⟨rfl, rfl, k, hk, hkEq, r_lo, r_hi, rfl, hu⟩ := p_u64_shr_k_sound hp sc ha hfs
  have hkMod : b % w.bits = k := sc.inj
    (by cases w <;> exact lt_of_lt_of_le (Nat.mod_lt b (by decide)) (by unfold castBound; decide))
    (by unfold castBound; omega) hkEq
  subst hkMod
  rw [← Nat.shiftRight_eq_div_pow] at hu
  exact ⟨rfl, rfl, r_lo, r_hi, rfl, hu⟩

private theorem evalExpr_hint5_mid2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n2 n3 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.wildcard, .bind n2, .bind n3, .wildcard, .wildcard]) (.hint ty5 key ch) body)
      s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x2 x3 : F,
      EvalExpr prog ((n2, .field x2) :: (n3, .field x3) :: locals) body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨_, x2, x3, _, _, hval⟩ := constant_toValue_tuple5_of_wt hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x2, x3, hrest⟩

private theorem key_tuple3_var_lit_lit_preserves {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x : String} {c1 c2 : F} {s : MutStore F} :
    ∀ v mid, EvalExpr prog locals (.tuple [.var x, .literal c1, .literal c2]) s v mid → mid = s := by
  intro v mid h
  cases h with
  | tuple hitems =>
    cases hitems with
    | cons h1 hrest1 =>
      cases h1
      cases hrest1 with
      | cons h2 hrest2 =>
        cases h2
        cases hrest2 with
        | cons h3 hnil =>
          cases h3
          cases hnil
          rfl

omit [DecidableEq F] in
private theorem field_mul_self_eq_self {r : F} (h : r * r = r) :
    ∃ rN : Nat, rN < 2 ∧ r = (rN : F) := by
  have hfac : r * (r - 1) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    exact h
  rcases mul_eq_zero.mp hfac with rfl | h1
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨1, by decide, by rw [sub_eq_zero.mp h1]; simp⟩

private theorem evalExpr_match_lt4_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {r : F} {s s' : MutStore F} {v : MutSourceValue F}
    (hlu : locals.find? (·.1 == "r") = some ("r", .field r))
    (h : EvalExpr prog locals
      (.matchValue (.var "r")
        [ (.literal ((0 : Nat) : F), .tuple []),
          (.literal ((1 : Nat) : F), .tuple []),
          (.literal ((2 : Nat) : F), .tuple []),
          (.literal ((3 : Nat) : F), .tuple []) ])
      s v s') :
    s' = s ∧ ∃ rN : Nat, rN < 4 ∧ r = (rN : F) := by
  cases h with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hlu
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases h0 : ((0 : Nat) : F) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      cases hbr with | tuple hni => cases hni; exact ⟨rfl, 0, by decide, h0.symm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hsel
      by_cases h1 : ((1 : Nat) : F) = r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        cases hbr with | tuple hni => cases hni; exact ⟨rfl, 1, by decide, h1.symm⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hsel
        by_cases h2 : ((2 : Nat) : F) = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          cases hbr with | tuple hni => cases hni; exact ⟨rfl, 2, by decide, h2.symm⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hsel
          by_cases h3 : ((3 : Nat) : F) = r
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hsel
            simp only [Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            cases hbr with | tuple hni => cases hni; exact ⟨rfl, 3, by decide, h3.symm⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hsel
            cases hsel

theorem p_divmod2_u32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {x : Nat} (hx : x < limbLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_divmod2_u32" [.field (x : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      res = .tuple [.field ((x / 2 : Nat) : F), .field ((x % 2 : Nat) : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pDivMod2U32 (by simp [primFunctions])) hev
  simp only [pDivMod2U32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨q, r, hrest1⟩ := evalExpr_hint5_mid2_inv hbody key_tuple3_var_lit_lit_preserves
  obtain ⟨_, _, hassB, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨lxB, rxB, _, hlxB, hrxB, heqB, _⟩ := evalExpr_assertEq_inv hassB
  obtain ⟨m1, m2, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv hlxB
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrxB rfl
  simp only [MutValue.field.injEq] at heqB
  obtain ⟨rN, hrN, rfl⟩ := field_mul_self_eq_self heqB
  obtain ⟨_, _, hcallQ, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨_, _, hvQ, hfnQ⟩ := evalExpr_call1_inv hcallQ
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvQ rfl
  obtain ⟨rfl, rfl, _, qN, hqN, rfl⟩ := range32_sound hp hfnQ
  obtain ⟨_, _, hassEq, hret⟩ := evalExpr_seq_inv hrest3
  obtain ⟨lxE, rxE, _, hlxE, hrxE, heqE, _⟩ := evalExpr_assertEq_inv hassEq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxE rfl
  obtain ⟨a1, a2, _, ha1, ha2, haop⟩ := evalExpr_binary_inv hrxE
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
  obtain ⟨b1, b2, _, hb1, hb2, hbop⟩ := evalExpr_binary_inv ha2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hb2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hbop; subst hbop
  simp only [evalBinOp, Except.ok.injEq] at haop; subst haop
  simp only [MutValue.field.injEq] at heqE
  have hnat : x = rN + 2 * qN := sc.inj (by unfold limbLimit castBound at *; omega)
    (by unfold limbLimit castBound at *; omega) (by push_cast; exact heqE)
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hqEq : qN = x / 2 := by omega
  have hrEq : rN = x % 2 := by omega
  subst hqEq; subst hrEq
  exact ⟨rfl, rfl, rfl⟩

theorem p_divmod4_u32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {x : Nat} (hx : x < limbLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_divmod4_u32" [.field (x : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      res = .tuple [.field ((x / 4 : Nat) : F), .field ((x % 4 : Nat) : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pDivMod4U32 (by simp [primFunctions])) hev
  simp only [pDivMod4U32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨q, r, hrest1⟩ := evalExpr_hint5_mid2_inv hbody key_tuple3_var_lit_lit_preserves
  obtain ⟨_, _, hmatchR, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨rfl, rN, hrN, rfl⟩ := evalExpr_match_lt4_inv rfl hmatchR
  obtain ⟨_, _, hcallQ, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨_, _, hvQ, hfnQ⟩ := evalExpr_call1_inv hcallQ
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvQ rfl
  obtain ⟨rfl, rfl, _, qN, hqN, rfl⟩ := range32_sound hp hfnQ
  obtain ⟨_, _, hassEq, hret⟩ := evalExpr_seq_inv hrest3
  obtain ⟨lxE, rxE, _, hlxE, hrxE, heqE, _⟩ := evalExpr_assertEq_inv hassEq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxE rfl
  obtain ⟨a1, a2, _, ha1, ha2, haop⟩ := evalExpr_binary_inv hrxE
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
  obtain ⟨b1, b2, _, hb1, hb2, hbop⟩ := evalExpr_binary_inv ha2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hb2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hbop; subst hbop
  simp only [evalBinOp, Except.ok.injEq] at haop; subst haop
  simp only [MutValue.field.injEq] at heqE
  have hnat : x = rN + 4 * qN := sc.inj (by unfold limbLimit castBound at *; omega)
    (by unfold limbLimit castBound at *; omega) (by push_cast; exact heqE)
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hqEq : qN = x / 4 := by omega
  have hrEq : rN = x % 4 := by omega
  subst hqEq; subst hrEq
  exact ⟨rfl, rfl, rfl⟩

theorem p_divmod2_u16_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {x : Nat} (hx : x < 2 ^ 16)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_divmod2_u16" [.field (x : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      res = .tuple [.field ((x / 2 : Nat) : F), .field ((x % 2 : Nat) : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pDivMod2U16 (by simp [primFunctions])) hev
  simp only [pDivMod2U16, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨q, r, hrest1⟩ := evalExpr_hint5_mid2_inv hbody key_tuple3_var_lit_lit_preserves
  obtain ⟨_, _, hassB, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨lxB, rxB, _, hlxB, hrxB, heqB, _⟩ := evalExpr_assertEq_inv hassB
  obtain ⟨m1, m2, _, hm1, hm2, hmop⟩ := evalExpr_binary_inv hlxB
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hmop; subst hmop
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hrxB rfl
  simp only [MutValue.field.injEq] at heqB
  obtain ⟨rN, hrN, rfl⟩ := field_mul_self_eq_self heqB
  obtain ⟨_, _, hcallQ, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨_, _, hvQ, hfnQ⟩ := evalExpr_call1_inv hcallQ
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvQ rfl
  obtain ⟨rfl, rfl, _, qN, hqN, rfl⟩ := range16_sound hp hfnQ
  obtain ⟨_, _, hassEq, hret⟩ := evalExpr_seq_inv hrest3
  obtain ⟨lxE, rxE, _, hlxE, hrxE, heqE, _⟩ := evalExpr_assertEq_inv hassEq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxE rfl
  obtain ⟨a1, a2, _, ha1, ha2, haop⟩ := evalExpr_binary_inv hrxE
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
  obtain ⟨b1, b2, _, hb1, hb2, hbop⟩ := evalExpr_binary_inv ha2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hb2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hbop; subst hbop
  simp only [evalBinOp, Except.ok.injEq] at haop; subst haop
  simp only [MutValue.field.injEq] at heqE
  have hnat : x = rN + 2 * qN := sc.inj (by unfold castBound; omega)
    (by unfold castBound; omega) (by push_cast; exact heqE)
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hqEq : qN = x / 2 := by omega
  have hrEq : rN = x % 2 := by omega
  subst hqEq; subst hrEq
  exact ⟨rfl, rfl, rfl⟩

theorem p_divmod4_u16_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {x : Nat} (hx : x < 2 ^ 16)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_divmod4_u16" [.field (x : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      res = .tuple [.field ((x / 4 : Nat) : F), .field ((x % 4 : Nat) : F)] := by
  have hbody := evalFn_fn_inv (hp.hasFn pDivMod4U16 (by simp [primFunctions])) hev
  simp only [pDivMod4U16, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨q, r, hrest1⟩ := evalExpr_hint5_mid2_inv hbody key_tuple3_var_lit_lit_preserves
  obtain ⟨_, _, hmatchR, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨rfl, rN, hrN, rfl⟩ := evalExpr_match_lt4_inv rfl hmatchR
  obtain ⟨_, _, hcallQ, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨_, _, hvQ, hfnQ⟩ := evalExpr_call1_inv hcallQ
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvQ rfl
  obtain ⟨rfl, rfl, _, qN, hqN, rfl⟩ := range16_sound hp hfnQ
  obtain ⟨_, _, hassEq, hret⟩ := evalExpr_seq_inv hrest3
  obtain ⟨lxE, rxE, _, hlxE, hrxE, heqE, _⟩ := evalExpr_assertEq_inv hassEq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlxE rfl
  obtain ⟨a1, a2, _, ha1, ha2, haop⟩ := evalExpr_binary_inv hrxE
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1 rfl
  obtain ⟨b1, b2, _, hb1, hb2, hbop⟩ := evalExpr_binary_inv ha2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hb2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hbop; subst hbop
  simp only [evalBinOp, Except.ok.injEq] at haop; subst haop
  simp only [MutValue.field.injEq] at heqE
  have hnat : x = rN + 4 * qN := sc.inj (by unfold castBound; omega)
    (by unfold castBound; omega) (by push_cast; exact heqE)
  obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
  obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
  cases hst
  have hqEq : qN = x / 4 := by omega
  have hrEq : rN = x % 4 := by omega
  subst hqEq; subst hrEq
  exact ⟨rfl, rfl, rfl⟩

theorem p_mask_u8_u32_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {x m : Nat} (hx : x < limbLimit) (hm : m < 256)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mask_u8_u32" [.field (x : F), .field (m : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .field ((x &&& m : Nat) : F) := by
  have hbody := evalFn_fn_inv (hp.hasFn pMaskU8U32 (by simp [primFunctions])) hev
  simp only [pMaskU8U32, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨b0, b1, b2, b3, hmatch⟩ := evalExpr_hint4_inv hbody key_var_preserves
  rcases evalExpr_match_tuple3_zero_inv rfl rfl rfl hmatch with ⟨_, _, _, hfast⟩ | ⟨_, hslow⟩
  · obtain ⟨_, _, _, hc0, hp0, hret⟩ := evalExpr_letTuple_inv hfast
    obtain ⟨_, _, _, _, hvx, hvm, hfn⟩ := evalExpr_call2_inv hc0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvx rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvm rfl
    obtain ⟨rfl, xN, mN, hxN, hmN, hxEq, hmEq, hresB⟩ := u8_bitops_sound hp hfn
    simp only [MutValue.field.injEq] at hxEq hmEq
    have hxNat : x = xN := sc.inj (by unfold limbLimit castBound at *; omega)
      (by unfold castBound; omega) hxEq
    have hmNat : m = mN := sc.inj (by unfold castBound; omega)
      (by unfold castBound; omega) hmEq
    subst hxNat; subst hmNat
    simp only [MutValue.tuple.injEq] at hresB; subst hresB
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
      List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
    cases hst
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, hc12, hr1⟩ := evalExpr_seq_inv hslow
    obtain ⟨_, _, _, _, hvb1, hvb2, hfn12⟩ := evalExpr_call2_inv hc12
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvb1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvb2 rfl
    obtain ⟨rfl, _, n1, n2, hn1, hn2, hb1Eq, hb2Eq⟩ := u8_pair_range_sound hp hfn12
    simp only [MutValue.field.injEq] at hb1Eq hb2Eq; subst hb1Eq; subst hb2Eq
    obtain ⟨_, _, hc3, hr2⟩ := evalExpr_seq_inv hr1
    obtain ⟨_, _, hvb3, hfn3⟩ := evalExpr_call1_inv hc3
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvb3 rfl
    obtain ⟨rfl, _, n3, hn3, hb3Eq⟩ := u8_range_sound hp hfn3
    simp only [MutValue.field.injEq] at hb3Eq; subst hb3Eq
    obtain ⟨_, _, _, hc0, hp0, hr3⟩ := evalExpr_letTuple_inv hr2
    obtain ⟨_, _, _, _, hvb0, hvm, hfn0⟩ := evalExpr_call2_inv hc0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvb0 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvm rfl
    obtain ⟨rfl, n0, mN, hn0, hmN, hb0Eq, hmEq, hresB⟩ := u8_bitops_sound hp hfn0
    simp only [MutValue.field.injEq] at hb0Eq hmEq; subst hb0Eq
    have hmNat : m = mN := sc.inj (by unfold castBound; omega)
      (by unfold castBound; omega) hmEq
    subst hmNat
    simp only [MutValue.tuple.injEq] at hresB; subst hresB
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
      List.cons_append, List.nil_append, Option.some.injEq] at hp0; subst hp0
    obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hr3
    obtain ⟨_, _, _, hlx, hrx, heqxy, _⟩ := evalExpr_assertEq_inv hass
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_byte4_inv rfl rfl rfl rfl hrx
    simp only [MutValue.field.injEq] at heqxy
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
    cases hst
    have hxEq : x = n0 + 2 ^ 8 * (n1 + 256 * n2 + 65536 * n3) := by
      apply sc.inj (by unfold limbLimit castBound at *; omega) (by unfold castBound; omega)
      rw [heqxy]; push_cast; ring
    have handEq : x &&& m = n0 &&& m := by
      have hm0 : m = m + 2 ^ 8 * 0 := by omega
      rw [hxEq, hm0, land_limb_combine (w := 8) hn0 hm]
      simp
    exact ⟨rfl, rfl, by rw [handEq]⟩

end Soundness


/-! ## Executable `MutHintProvider` & Completeness (`primHints_valid`) -/

/-- Host hint dispatcher covering all 17 `PrimSpec` hint channels (15 active + 2 legacy),
parameterized by a canonical field-to-`Nat` decoder `toNat`:
- `"prim.range16"` (`x` → `(b0, b1)`)
- `"prim.split16"` (`x` → `(lo16, hi16)`, legacy)
- `"prim.range31"` (`x` → `(b0, b1, b2, b3)` with `b3 < 128`)
- `"prim.range32"` (`x` → `(b0, b1, b2, b3)` with `b3 < 256`; also used by `p_split16`, `p_mask8`, `p_u64_shl_wrap`, `p_u64_shr_wrap`)
- `"prim.sub31"` (`(a, b)` → `(lt, diff)`)
- `"prim.blt31"` (`(a, b)` → `(lt, diff)`)
- `"prim.u64_of_field"` (`x` → `(lo, hi)` with `hi < 2^31`)
- `"prim.u64_add_c"` (`(a_lo, a_hi, b_lo, b_hi)` → `(r_lo, c_lo, r_hi, c_hi)`)
- `"prim.u64_sub_b"` (`(a_lo, a_hi, b_lo, b_hi)` → `(r_lo, br0, r_hi, br1)`)
- `"prim.u64_mul_w"` (`(a_lo, a_hi, b_lo, b_hi)` → `(r_lo, k1, r_hi, k2)`)
- `"prim.u64_divmod"` (`(a_lo, a_hi, b_lo, b_hi)` → `(q_lo, q_hi, r_lo, r_hi)`)
- `"prim.u8_bitops"` (`(a, b)` → `(a0, a1, b0, b1)` nibbles, legacy)
- `"prim.u32_bitops"` (`(a, b)` → `(a0, a1, a2, a3, b0, b1, b2, b3)` bytes; also used by `p_land32`, `p_lor32`, `p_xor32`)
- `"prim.u64_pow2"` (`k` → `hi_half ∈ {0, 1}`)
- `"prim.u64_shr_k"` (`(a_lo, a_hi, k)` → `(hi_half, q0, r0, q1, r1)`)
- `"prim.u64_shl_k"` (`(a_lo, a_hi, k)` → `(hi_half, lo_keep, lo_carry, hi_keep, hi_ovf)`)
- `"prim.u32_ge64"` (`b` → `ge64 ∈ {0, 1}`)
-/
def primDispatcherWith {F : Type} [NatCast F] (toNat : F → Nat) : MutHintDispatcher F
  | "prim.range16", .field x =>
      let n := toNat x
      .ok (.tuple [.field ((n % 256 : Nat) : F), .field (((n / 256) % 256 : Nat) : F)])
  | "prim.split16", .field x =>
      let n := toNat x
      .ok (.tuple [.field ((n % 65536 : Nat) : F), .field (((n / 65536) % 65536 : Nat) : F)])
  | "prim.range31", .field x =>
      let n := toNat x
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F),
        .field (((n / 16777216) % 128 : Nat) : F)
      ])
  | "prim.range32", .field x =>
      let n := toNat x
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F),
        .field (((n / 16777216) % 256 : Nat) : F)
      ])
  | "prim.sub31", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      if an < bn then .ok (.tuple [.field ((1 : Nat) : F), .field ((bn - an - 1 : Nat) : F)])
      else .ok (.tuple [.field ((0 : Nat) : F), .field ((an - bn : Nat) : F)])
  | "prim.blt31", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      if an < bn then .ok (.tuple [.field ((1 : Nat) : F), .field ((bn - an - 1 : Nat) : F)])
      else .ok (.tuple [.field ((0 : Nat) : F), .field ((an - bn : Nat) : F)])
  | "prim.u64_of_field", .field x =>
      let n := toNat x
      .ok (.tuple [
        .field ((n % 4294967296 : Nat) : F),
        .field (((n / 4294967296) % 2147483648 : Nat) : F)
      ])
  | "prim.u64_add_c", .tuple [.field a_lo, .field a_hi, .field b_lo, .field b_hi] =>
      let s0 := toNat a_lo + toNat b_lo
      let r_lo := s0 % 4294967296
      let c_lo := s0 / 4294967296
      let s1 := toNat a_hi + toNat b_hi + c_lo
      let r_hi := s1 % 4294967296
      let c_hi := s1 / 4294967296
      .ok (.tuple [
        .field ((r_lo : Nat) : F), .field ((c_lo : Nat) : F),
        .field ((r_hi : Nat) : F), .field ((c_hi : Nat) : F)
      ])
  | "prim.u64_sub_b", .tuple [.field a_lo, .field a_hi, .field b_lo, .field b_hi] =>
      let al := toNat a_lo
      let ah := toNat a_hi
      let bl := toNat b_lo
      let bh := toNat b_hi
      let br0 := if al < bl then 1 else 0
      let r_lo := al + 4294967296 * br0 - bl
      let br1 := if ah < bh + br0 then 1 else 0
      let r_hi := ah + 4294967296 * br1 - (bh + br0)
      .ok (.tuple [
        .field ((r_lo : Nat) : F), .field ((br0 : Nat) : F),
        .field ((r_hi : Nat) : F), .field ((br1 : Nat) : F)
      ])
  | "prim.u64_mul_w", .tuple [.field a_lo, .field a_hi, .field b_lo, .field b_hi] =>
      let al := toNat a_lo
      let ah := toNat a_hi
      let bl := toNat b_lo
      let bh := toNat b_hi
      let a0 := al % 65536; let a1 := al / 65536
      let a2 := ah % 65536; let a3 := ah / 65536
      let b0 := bl % 65536; let b1 := bl / 65536
      let b2 := bh % 65536; let b3 := bh / 65536
      let s0 := a0 * b0 + 65536 * (a0 * b1 + a1 * b0)
      let r_lo := s0 % 4294967296
      let k1 := s0 / 4294967296
      let s1 := k1 + (a0 * b2 + a1 * b1 + a2 * b0) +
        65536 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)
      let r_hi := s1 % 4294967296
      let k2 := s1 / 4294967296
      .ok (.tuple [
        .field ((r_lo : Nat) : F), .field ((k1 : Nat) : F),
        .field ((r_hi : Nat) : F), .field ((k2 : Nat) : F)
      ])
  | "prim.u64_divmod", .tuple [.field a_lo, .field a_hi, .field b_lo, .field b_hi] =>
      let a := toNat a_lo + 4294967296 * toNat a_hi
      let b := toNat b_lo + 4294967296 * toNat b_hi
      let q := a / b
      let r := a % b
      .ok (.tuple [
        .field ((q % 4294967296 : Nat) : F), .field ((q / 4294967296 : Nat) : F),
        .field ((r % 4294967296 : Nat) : F), .field ((r / 4294967296 : Nat) : F)
      ])
  | "prim.u8_bitops", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      .ok (.tuple [
        .field ((an % 16 : Nat) : F), .field (((an / 16) % 16 : Nat) : F),
        .field ((bn % 16 : Nat) : F), .field (((bn / 16) % 16 : Nat) : F)
      ])
  | "prim.u32_bitops", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      .ok (.tuple [
        .field ((an % 256 : Nat) : F), .field (((an / 256) % 256 : Nat) : F),
        .field (((an / 65536) % 256 : Nat) : F), .field (((an / 16777216) % 256 : Nat) : F),
        .field ((bn % 256 : Nat) : F), .field (((bn / 256) % 256 : Nat) : F),
        .field (((bn / 65536) % 256 : Nat) : F), .field (((bn / 16777216) % 256 : Nat) : F)
      ])
  | "prim.u64_pow2", .field k =>
      let kn := toNat k
      .ok (.field ((if kn < 32 then 0 else 1 : Nat) : F))
  | "prim.u64_shr_k", .tuple [.field a_lo, .field a_hi, .field k] =>
      let al := toNat a_lo
      let ah := toNat a_hi
      let kn := toNat k
      if kn < 32 then
        let p := 2 ^ kn
        .ok (.tuple [
          .field ((0 : Nat) : F),
          .field ((al / p : Nat) : F), .field ((al % p : Nat) : F),
          .field ((ah / p : Nat) : F), .field ((ah % p : Nat) : F)
        ])
      else
        let m := (kn - 32) % 32
        let p := 2 ^ m
        .ok (.tuple [
          .field ((1 : Nat) : F),
          .field ((0 : Nat) : F), .field ((0 : Nat) : F),
          .field ((ah / p : Nat) : F), .field ((ah % p : Nat) : F)
        ])
  | "prim.u64_shl_k", .tuple [.field a_lo, .field a_hi, .field k] =>
      let al := toNat a_lo
      let ah := toNat a_hi
      let kn := toNat k
      if kn < 32 then
        if kn == 0 then
          .ok (.tuple [
            .field ((0 : Nat) : F),
            .field ((al : Nat) : F), .field ((0 : Nat) : F),
            .field ((ah : Nat) : F), .field ((0 : Nat) : F)
          ])
        else
          let pc := 2 ^ (32 - kn)
          .ok (.tuple [
            .field ((0 : Nat) : F),
            .field ((al % pc : Nat) : F), .field ((al / pc : Nat) : F),
            .field ((ah % pc : Nat) : F), .field ((ah / pc : Nat) : F)
          ])
      else
        let m := (kn - 32) % 32
        if m == 0 then
          .ok (.tuple [
            .field ((1 : Nat) : F),
            .field ((al : Nat) : F), .field ((0 : Nat) : F),
            .field ((0 : Nat) : F), .field ((0 : Nat) : F)
          ])
        else
          let pc := 2 ^ (32 - m)
          .ok (.tuple [
            .field ((1 : Nat) : F),
            .field ((al % pc : Nat) : F), .field ((al / pc : Nat) : F),
            .field ((0 : Nat) : F), .field ((0 : Nat) : F)
          ])
  | "prim.u32_ge64", .field b =>
      let bn := toNat b
      .ok (.field ((if bn < 64 then 0 else 1 : Nat) : F))
  | _, _ => .error .unavailable

/-- Checked `MutHintProvider` for any field `F` and enum declarations `decls`. -/
def primHintsWith {F : Type} [NatCast F] (toNat : F → Nat) (decls : MutDeclarations := []) :
    MutHintProvider F decls :=
  MutHintProvider.checked decls (primDispatcherWith toNat)

/-- Checked Goldilocks `MutHintProvider` for `Aiur.Mutable.eval` / `Aiur.Mutable.run`. -/
def primHints (decls : MutDeclarations := []) : MutHintProvider GF decls :=
  primHintsWith ZMod.val decls

theorem goldilocks_val_natCast_lt {n : Nat} (hn : n < castBound) :
    ZMod.val (n : GF) = n :=
  ZMod.val_natCast_of_lt (lt_trans hn (by decide : castBound < Aiur.Library.U32.Goldilocks.modulus))

section Completeness

variable {F : Type} [Field F] [DecidableEq F]

/-- Fuel-threshold evaluation predicate: `expr` evaluates cleanly to `(res, store)` for every
`fuel ≥ minFuel`. Eliminates manual fuel-arithmetic threading across nested primitive calls. -/
private def EvalOk (prog : MutProgram F) (hints : MutHintProvider F prog.enums)
    (natDec : MutNatDecoder F) (locals : MutEnvironment F Nat)
    (expr : MutExpr F) (store : MutStore F) (res : MutSourceValue F) (minFuel : Nat) : Prop :=
  ∀ fuel, minFuel ≤ fuel →
    evalExprWith prog hints natDec locals fuel expr store = .ok (res, store)

private theorem EvalOk.mono {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {expr : MutExpr F}
    {s : MutStore F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : EvalOk prog hints natDec locals expr s res k1) :
    EvalOk prog hints natDec locals expr s res k2 :=
  fun fuel hf => h fuel (le_trans hle hf)

private theorem EvalOk.unit {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F} :
    EvalOk prog hints natDec locals (.tuple []) s (.tuple []) 1 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ _ => rfl

private theorem EvalOk.lit {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F} (v : F) :
    EvalOk prog hints natDec locals (.literal v) s (.field v) 1 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ _ => rfl

private theorem EvalOk.var {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {x : String} {v : MutSourceValue F}
    (h : locals.find? (·.1 == x) = some (x, v)) :
    EvalOk prog hints natDec locals (.var x) s v 1 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ _ => simp [evalExprWith, h, pure, StateT.pure, Except.pure]

private theorem EvalOk.tuple2 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {e1 e2 : MutExpr F} {v1 v2 : MutSourceValue F} {k1 k2 : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2) :
    EvalOk prog hints natDec locals (.tuple [e1, e2]) s (.tuple [v1, v2]) (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hf1 : k1 ≤ fuel := by omega
    have hf2 : k2 ≤ fuel := by omega
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel hf1, h2 fuel hf2]

private theorem EvalOk.tuple3 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {e1 e2 e3 : MutExpr F} {v1 v2 v3 : MutSourceValue F} {k1 k2 k3 : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2)
    (h3 : EvalOk prog hints natDec locals e3 s v3 k3) :
    EvalOk prog hints natDec locals (.tuple [e1, e2, e3]) s (.tuple [v1, v2, v3])
      (max k1 (max k2 k3) + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), h2 fuel (by omega), h3 fuel (by omega)]

private theorem EvalOk.tuple4 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {e1 e2 e3 e4 : MutExpr F} {v1 v2 v3 v4 : MutSourceValue F} {k1 k2 k3 k4 : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2)
    (h3 : EvalOk prog hints natDec locals e3 s v3 k3)
    (h4 : EvalOk prog hints natDec locals e4 s v4 k4) :
    EvalOk prog hints natDec locals (.tuple [e1, e2, e3, e4]) s (.tuple [v1, v2, v3, v4])
      (max (max k1 k2) (max k3 k4) + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), h2 fuel (by omega),
      h3 fuel (by omega), h4 fuel (by omega)]

private theorem EvalOk.bin {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {op : Aiur.BinOp} {l r : MutExpr F} {x y res : MutSourceValue F} {k1 k2 : Nat}
    (hl : EvalOk prog hints natDec locals l s x k1)
    (hr : EvalOk prog hints natDec locals r s y k2)
    (hop : evalBinOp op x y = .ok res) :
    EvalOk prog hints natDec locals (.binary op l r) s res (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, bind, StateT.bind, Except.bind,
      hl fuel (by omega), hr fuel (by omega), MutEvaluation.lift_apply, hop, Except.map]

private theorem EvalOk.add {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {l r : MutExpr F} {x y : F} {k1 k2 : Nat}
    (hl : EvalOk prog hints natDec locals l s (.field x) k1)
    (hr : EvalOk prog hints natDec locals r s (.field y) k2) :
    EvalOk prog hints natDec locals (.binary .add l r) s (.field (x + y)) (max k1 k2 + 1) :=
  EvalOk.bin hl hr rfl

private theorem EvalOk.sub {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {l r : MutExpr F} {x y : F} {k1 k2 : Nat}
    (hl : EvalOk prog hints natDec locals l s (.field x) k1)
    (hr : EvalOk prog hints natDec locals r s (.field y) k2) :
    EvalOk prog hints natDec locals (.binary .sub l r) s (.field (x - y)) (max k1 k2 + 1) :=
  EvalOk.bin hl hr rfl

private theorem EvalOk.mul {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {l r : MutExpr F} {x y : F} {k1 k2 : Nat}
    (hl : EvalOk prog hints natDec locals l s (.field x) k1)
    (hr : EvalOk prog hints natDec locals r s (.field y) k2) :
    EvalOk prog hints natDec locals (.binary .mul l r) s (.field (x * y)) (max k1 k2 + 1) :=
  EvalOk.bin hl hr rfl

private theorem EvalOk.assertEq_field {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {a : Aiur.Assertion} {l r : MutExpr F} {x y : F} {k1 k2 : Nat}
    (hl : EvalOk prog hints natDec locals l s (.field x) k1)
    (hr : EvalOk prog hints natDec locals r s (.field y) k2)
    (hxy : x = y) :
    EvalOk prog hints natDec locals (.assertEq a l r) s (.tuple []) (max k1 k2 + 1) := by
  subst hxy
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, bind, StateT.bind, Except.bind,
      hl fuel (by omega), hr fuel (by omega), MutEvaluation.lift_apply, evalAssertEq,
      MutValue.pointerFree, Bool.and_self, ↓reduceIte, Except.map]

private theorem EvalOk.letVal {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {pat : MutPattern F} {e body : MutExpr F} {v res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {k1 k2 : Nat}
    (he : EvalOk prog hints natDec locals e s v k1)
    (hpat : pat.bindings v = some bs)
    (hb : EvalOk prog hints natDec (bs ++ locals) body s res k2) :
    EvalOk prog hints natDec locals (.letValue pat e body) s res (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, bind, StateT.bind, Except.bind,
      he fuel (by omega), hpat, hb fuel (by omega)]

private theorem EvalOk.seq {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {e1 e2 : MutExpr F} {v1 res : MutSourceValue F} {k1 k2 : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s res k2) :
    EvalOk prog hints natDec locals (.letValue .wildcard e1 e2) s res (max k1 k2 + 1) :=
  EvalOk.letVal (bs := []) h1 (by simp [MutPattern.bindings]) (by simpa using h2)

private theorem EvalOk.letBind {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {name : String} {e body : MutExpr F} {v res : MutSourceValue F} {k1 k2 : Nat}
    (he : EvalOk prog hints natDec locals e s v k1)
    (hb : EvalOk prog hints natDec ((name, v) :: locals) body s res k2) :
    EvalOk prog hints natDec locals (.letValue (.bind name) e body) s res (max k1 k2 + 1) :=
  EvalOk.letVal (bs := [(name, v)]) he (by simp [MutPattern.bindings]) hb

private theorem EvalOk.hint {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {ty : MutTy} {key : MutExpr F} {ch : String} {kval : MutSourceValue F}
    {c : MutConstant F} {hwt : c.WellTyped prog.enums ty} {k : Nat}
    (hk : EvalOk prog hints natDec locals key s kval k)
    (hh : hints ch kval ty = .ok ⟨c, hwt⟩) :
    EvalOk prog hints natDec locals (.hint ty key ch) s c.toValue (k + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
      hk fuel (by omega), MutEvaluation.lift_apply, hh, Except.mapError, Except.map]

private theorem EvalOk.match_arm0 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 x : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.field x) k1)
    (heq : c0 = x)
    (hb : EvalOk prog hints natDec locals body0 s res k2) :
    EvalOk prog hints natDec locals (.matchValue scrut ((.literal c0, body0) :: rest)) s res
      (max k1 k2 + 1) := by
  subst heq
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.field c0 : MutSourceValue F) ((.literal c0, body0) :: rest) =
        some ([], body0) := by simp [selectArm, MutPattern.bindings]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_arm1_lit {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 body1 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 x : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.field x) k1)
    (hne : c0 ≠ x) (heq : c1 = x)
    (hb : EvalOk prog hints natDec locals body1 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.literal c0, body0) :: (.literal c1, body1) :: rest)) s res
      (max k1 k2 + 1) := by
  subst heq
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.field c1 : MutSourceValue F)
        ((.literal c0, body0) :: (.literal c1, body1) :: rest) = some ([], body1) := by
      simp [selectArm, MutPattern.bindings, hne]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_arm1_wild {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 body1 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 x : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.field x) k1)
    (hne : c0 ≠ x)
    (hb : EvalOk prog hints natDec locals body1 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.literal c0, body0) :: (.wildcard, body1) :: rest)) s res
      (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.field x : MutSourceValue F)
        ((.literal c0, body0) :: (.wildcard, body1) :: rest) = some ([], body1) := by
      simp [selectArm, MutPattern.bindings, hne]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_arm2_lit {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 body1 body2 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 c2 x : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.field x) k1)
    (hne0 : c0 ≠ x) (hne1 : c1 ≠ x) (heq : c2 = x)
    (hb : EvalOk prog hints natDec locals body2 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.literal c0, body0) :: (.literal c1, body1) :: (.literal c2, body2) :: rest))
      s res (max k1 k2 + 1) := by
  subst heq
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.field c2 : MutSourceValue F)
        ((.literal c0, body0) :: (.literal c1, body1) :: (.literal c2, body2) :: rest) =
        some ([], body2) := by
      simp [selectArm, MutPattern.bindings, hne0, hne1]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_arm3_wild {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 body1 body2 body3 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 c2 x : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.field x) k1)
    (hne0 : c0 ≠ x) (hne1 : c1 ≠ x) (hne2 : c2 ≠ x)
    (hb : EvalOk prog hints natDec locals body3 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.literal c0, body0) :: (.literal c1, body1) :: (.literal c2, body2) ::
        (.wildcard, body3) :: rest))
      s res (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.field x : MutSourceValue F)
        ((.literal c0, body0) :: (.literal c1, body1) :: (.literal c2, body2) ::
         (.wildcard, body3) :: rest) = some ([], body3) := by
      simp [selectArm, MutPattern.bindings, hne0, hne1, hne2]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_tuple2_arm0 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 x0 x1 : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.tuple [.field x0, .field x1]) k1)
    (heq0 : c0 = x0) (heq1 : c1 = x1)
    (hb : EvalOk prog hints natDec locals body0 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.tuple [.literal c0, .literal c1], body0) :: rest)) s res
      (max k1 k2 + 1) := by
  subst heq0; subst heq1
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.tuple [.field c0, .field c1] : MutSourceValue F)
        ((.tuple [.literal c0, .literal c1], body0) :: rest) = some ([], body0) := by
      simp [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_tuple2_arm1_wild {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 body1 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 x0 x1 : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.tuple [.field x0, .field x1]) k1)
    (hne : c0 ≠ x0 ∨ c1 ≠ x1)
    (hb : EvalOk prog hints natDec locals body1 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.tuple [.literal c0, .literal c1], body0) :: (.wildcard, body1) :: rest))
      s res (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hnone : MutPattern.bindings (.tuple [.literal c0, .literal c1])
        (.tuple [.field x0, .field x1] : MutSourceValue F) = none := by
      rcases hne with h0 | h1
      · simp [MutPattern.bindings, MutPattern.bindingsList, h0]
      · by_cases h0 : c0 = x0
        · simp [MutPattern.bindings, MutPattern.bindingsList, h0, h1]
        · simp [MutPattern.bindings, MutPattern.bindingsList, h0]
    have hsel : selectArm (.tuple [.field x0, .field x1] : MutSourceValue F)
        ((.tuple [.literal c0, .literal c1], body0) :: (.wildcard, body1) :: rest) =
        some ([], body1) := by
      simp [selectArm, hnone, MutPattern.bindings]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_tuple3_arm0 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 c2 x0 x1 x2 : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.tuple [.field x0, .field x1, .field x2]) k1)
    (heq0 : c0 = x0) (heq1 : c1 = x1) (heq2 : c2 = x2)
    (hb : EvalOk prog hints natDec locals body0 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.tuple [.literal c0, .literal c1, .literal c2], body0) :: rest)) s res
      (max k1 k2 + 1) := by
  subst heq0; subst heq1; subst heq2
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hsel : selectArm (.tuple [.field c0, .field c1, .field c2] : MutSourceValue F)
        ((.tuple [.literal c0, .literal c1, .literal c2], body0) :: rest) = some ([], body0) := by
      simp [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.match_tuple3_arm1_wild {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {scrut body0 body1 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 c2 x0 x1 x2 : F} {res : MutSourceValue F} {k1 k2 : Nat}
    (hs : EvalOk prog hints natDec locals scrut s (.tuple [.field x0, .field x1, .field x2]) k1)
    (hne : c0 ≠ x0 ∨ c1 ≠ x1 ∨ c2 ≠ x2)
    (hb : EvalOk prog hints natDec locals body1 s res k2) :
    EvalOk prog hints natDec locals
      (.matchValue scrut ((.tuple [.literal c0, .literal c1, .literal c2], body0) ::
        (.wildcard, body1) :: rest))
      s res (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hnone : MutPattern.bindings (.tuple [.literal c0, .literal c1, .literal c2])
        (.tuple [.field x0, .field x1, .field x2] : MutSourceValue F) = none := by
      by_cases h0 : c0 = x0
      · by_cases h1 : c1 = x1
        · have h2 : c2 ≠ x2 := by rcases hne with hc | hc | hc <;> first | exact absurd h0 hc | exact absurd h1 hc | exact hc
          simp [MutPattern.bindings, MutPattern.bindingsList, h0, h1, h2]
        · simp [MutPattern.bindings, MutPattern.bindingsList, h0, h1]
      · simp [MutPattern.bindings, MutPattern.bindingsList, h0]
    have hsel : selectArm (.tuple [.field x0, .field x1, .field x2] : MutSourceValue F)
        ((.tuple [.literal c0, .literal c1, .literal c2], body0) :: (.wildcard, body1) :: rest) =
        some ([], body1) := by
      simp [selectArm, hnone, MutPattern.bindings]
    simp only [evalExprWith, bind, StateT.bind, Except.bind, hs fuel (by omega), hsel,
      List.nil_append, hb fuel (by omega)]

private theorem EvalOk.call1 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {name : String} {e1 : MutExpr F} {v1 res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F} {k1 k2 : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (hprep : prepareCall prog name [v1] = .ok (bs, body))
    (hb : EvalOk prog hints natDec bs body s res k2) :
    EvalOk prog hints natDec locals (.call name [e1]) s res (max k1 k2 + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), MutEvaluation.lift_apply,
      hprep, Except.map, hb fuel (by omega)]

private theorem EvalOk.call2 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {name : String} {e1 e2 : MutExpr F} {v1 v2 res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F} {k1 k2 kb : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2)
    (hprep : prepareCall prog name [v1, v2] = .ok (bs, body))
    (hb : EvalOk prog hints natDec bs body s res kb) :
    EvalOk prog hints natDec locals (.call name [e1, e2]) s res (max (max k1 k2) kb + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), h2 fuel (by omega),
      MutEvaluation.lift_apply, hprep, Except.map, hb fuel (by omega)]

private theorem EvalOk.call3 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {name : String} {e1 e2 e3 : MutExpr F} {v1 v2 v3 res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F} {k1 k2 k3 kb : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2)
    (h3 : EvalOk prog hints natDec locals e3 s v3 k3)
    (hprep : prepareCall prog name [v1, v2, v3] = .ok (bs, body))
    (hb : EvalOk prog hints natDec bs body s res kb) :
    EvalOk prog hints natDec locals (.call name [e1, e2, e3]) s res
      (max (max k1 (max k2 k3)) kb + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), h2 fuel (by omega),
      h3 fuel (by omega), MutEvaluation.lift_apply, hprep, Except.map, hb fuel (by omega)]

private theorem EvalOk.call4 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {name : String} {e1 e2 e3 e4 : MutExpr F} {v1 v2 v3 v4 res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F} {k1 k2 k3 k4 kb : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2)
    (h3 : EvalOk prog hints natDec locals e3 s v3 k3)
    (h4 : EvalOk prog hints natDec locals e4 s v4 k4)
    (hprep : prepareCall prog name [v1, v2, v3, v4] = .ok (bs, body))
    (hb : EvalOk prog hints natDec bs body s res kb) :
    EvalOk prog hints natDec locals (.call name [e1, e2, e3, e4]) s res
      (max (max (max k1 k2) (max k3 k4)) kb + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), h2 fuel (by omega),
      h3 fuel (by omega), h4 fuel (by omega), MutEvaluation.lift_apply,
      hprep, Except.map, hb fuel (by omega)]

private theorem EvalOk.call5 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {name : String} {e1 e2 e3 e4 e5 : MutExpr F} {v1 v2 v3 v4 v5 res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F} {k1 k2 k3 k4 k5 kb : Nat}
    (h1 : EvalOk prog hints natDec locals e1 s v1 k1)
    (h2 : EvalOk prog hints natDec locals e2 s v2 k2)
    (h3 : EvalOk prog hints natDec locals e3 s v3 k3)
    (h4 : EvalOk prog hints natDec locals e4 s v4 k4)
    (h5 : EvalOk prog hints natDec locals e5 s v5 k5)
    (hprep : prepareCall prog name [v1, v2, v3, v4, v5] = .ok (bs, body))
    (hb : EvalOk prog hints natDec bs body s res kb) :
    EvalOk prog hints natDec locals (.call name [e1, e2, e3, e4, e5]) s res
      (max (max (max k1 k2) (max k3 (max k4 k5))) kb + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure, h1 fuel (by omega), h2 fuel (by omega),
      h3 fuel (by omega), h4 fuel (by omega), h5 fuel (by omega), MutEvaluation.lift_apply,
      hprep, Except.map, hb fuel (by omega)]

private theorem EvalOk.byte4 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {n0 n1 n2 n3 : String} {x0 x1 x2 x3 : F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field x0))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field x1))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field x2))
    (h3 : locals.find? (·.1 == n3) = some (n3, .field x3)) :
    EvalOk prog hints natDec locals
      (.binary .add (.binary .add (.binary .add (.var n0)
        (.binary .mul (.literal ((256 : Nat) : F)) (.var n1)))
        (.binary .mul (.literal ((65536 : Nat) : F)) (.var n2)))
        (.binary .mul (.literal ((16777216 : Nat) : F)) (.var n3)))
      s (.field (x0 + ((256 : Nat) : F) * x1 + ((65536 : Nat) : F) * x2 +
        ((16777216 : Nat) : F) * x3)) 5 :=
  (EvalOk.add
    (EvalOk.add
      (EvalOk.add (EvalOk.var h0) (EvalOk.mul (EvalOk.lit _) (EvalOk.var h1)))
      (EvalOk.mul (EvalOk.lit _) (EvalOk.var h2)))
    (EvalOk.mul (EvalOk.lit _) (EvalOk.var h3))).mono (by decide)

/-! ### Forward Map Lookup Completeness -/

private theorem find?_zip_map_range {α β : Type} [DecidableEq α]
    (f : Nat → α) (g : Nat → β) (n k : Nat) (hk : k < n)
    (hinj : ∀ i < n, f i = f k → i = k) :
    (((List.range n).map f).zip ((List.range n).map g)).find?
      (fun row => decide (row.1 = f k)) = some (f k, g k) := by
  have hmem : (f k, g k) ∈ ((List.range n).map f).zip ((List.range n).map g) := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [hk], by simp⟩
  cases h : (((List.range n).map f).zip ((List.range n).map g)).find?
      (fun row => decide (row.1 = f k)) with
  | none =>
    have hf := (List.find?_eq_none.mp h) (f k, g k) hmem
    simp at hf
  | some pair =>
    obtain ⟨i, hi, hpEq⟩ := mem_zip_map_range n f g (List.mem_of_find?_eq_some h)
    have hpred : pair.1 = f k := by simpa using List.find?_some h
    subst hpEq
    have hik : i = k := hinj i hi hpred
    subst hik
    rfl

private theorem find?_zip_range_replicate {α β : Type} [DecidableEq α]
    (f : Nat → α) (v : β) (n k : Nat) (hk : k < n) :
    (((List.range n).map f).zip (List.replicate n v)).find?
      (fun row => decide (row.1 = f k)) = some (f k, v) := by
  have hmem : (f k, v) ∈ ((List.range n).map f).zip (List.replicate n v) := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [hk], by simp⟩
  cases h : (((List.range n).map f).zip (List.replicate n v)).find?
      (fun row => decide (row.1 = f k)) with
  | none =>
    have hf := (List.find?_eq_none.mp h) (f k, v) hmem
    simp at hf
  | some pair =>
    rcases pair with ⟨r1, r2⟩
    have hr1 : r1 = f k := by simpa using List.find?_some h
    have hr2 : r2 = v := (List.mem_replicate.mp (List.of_mem_zip (List.mem_of_find?_eq_some h)).2).2
    rw [hr1, hr2]

private theorem prepareCall_u8_range {prog : MutProgram F} (hp : HasPrims prog)
    {k : Nat} (hk : k < 256) :
    prepareCall prog "u8_range" ([.field (k : F)] : List (MutSourceValue F)) =
      .ok ([], .tuple []) := by
  have hfind : (prog.mapRows u8RangeMap).find?
      (fun row => decide (row.1 = (.tuple [.field (k : F)] : MutConstant F))) =
      some ((.tuple [.field (k : F)] : MutConstant F), (.tuple [] : MutConstant F)) := by
    simp only [MutProgram.mapRows, u8RangeMap, hp.u8InTable, hp.u8OutTable, mapTable,
      u8RangeInTable, u8RangeOutTable, rangeInRows, rangeOutRows, List.map_map,
      List.map_replicate, Function.comp_def, MutConstant.map, List.map_cons, List.map_nil]
    exact find?_zip_range_replicate (fun i => (.tuple [.field (i : F)] : MutConstant F))
      (.tuple [] : MutConstant F) 256 k hk
  simp [prepareCall, hp.u8NotFn, lookupMap, hp.u8Map,
    show u8RangeMap.params = [("x", .field)] from rfl,
    show u8RangeMap.result = .tuple [] from rfl,
    MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
    hfind, MutConstant.toExpr, bind, Except.bind, pure, Except.pure]

private theorem prepareCall_u7_range {prog : MutProgram F} (hp : HasPrims prog)
    {k : Nat} (hk : k < 128) :
    prepareCall prog "u7_range" ([.field (k : F)] : List (MutSourceValue F)) =
      .ok ([], .tuple []) := by
  have hfind : (prog.mapRows u7RangeMap).find?
      (fun row => decide (row.1 = (.tuple [.field (k : F)] : MutConstant F))) =
      some ((.tuple [.field (k : F)] : MutConstant F), (.tuple [] : MutConstant F)) := by
    simp only [MutProgram.mapRows, u7RangeMap, hp.u7InTable, hp.u7OutTable, mapTable,
      u7RangeInTable, u7RangeOutTable, rangeInRows, rangeOutRows, List.map_map,
      List.map_replicate, Function.comp_def, MutConstant.map, List.map_cons, List.map_nil]
    exact find?_zip_range_replicate (fun i => (.tuple [.field (i : F)] : MutConstant F))
      (.tuple [] : MutConstant F) 128 k hk
  simp [prepareCall, hp.u7NotFn, lookupMap, hp.u7Map,
    show u7RangeMap.params = [("x", .field)] from rfl,
    show u7RangeMap.result = .tuple [] from rfl,
    MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
    hfind, MutConstant.toExpr, bind, Except.bind, pure, Except.pure]

private theorem find?_zip_map {α β γ : Type} [DecidableEq β]
    (l : List α) (f : α → β) (g : α → γ) (x : α) (hx : x ∈ l)
    (hinj : ∀ y ∈ l, f y = f x → g y = g x) :
    ((l.map f).zip (l.map g)).find?
      (fun row => decide (row.1 = f x)) = some (f x, g x) := by
  have hmem : (f x, g x) ∈ (l.map f).zip (l.map g) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  cases h : ((l.map f).zip (l.map g)).find?
      (fun row => decide (row.1 = f x)) with
  | none =>
    have hf := (List.find?_eq_none.mp h) (f x, g x) hmem
    simp at hf
  | some pair =>
    obtain ⟨y, hy, hpEq⟩ := mem_zip_map l f g (List.mem_of_find?_eq_some h)
    have hpred : pair.1 = f x := by simpa using List.find?_some h
    subst hpEq
    simp only at hpred
    have hgy : g y = g x := hinj y hy hpred
    rw [hpred, hgy]

private theorem prepareCall_u8_pair_range {prog : MutProgram F} (hp : HasPrims prog)
    {b0 b1 : Nat} (hb0 : b0 < 256) (hb1 : b1 < 256) :
    prepareCall prog "u8_pair_range" ([.field (b0 : F), .field (b1 : F)] : List (MutSourceValue F)) =
      .ok ([], .tuple []) := by
  have hfind : (prog.mapRows u8PairRangeMap).find?
      (fun row => decide (row.1 = (.tuple [.field (b0 : F), .field (b1 : F)] : MutConstant F))) =
      some ((.tuple [.field (b0 : F), .field (b1 : F)] : MutConstant F),
            (.tuple [] : MutConstant F)) := by
    simp only [MutProgram.mapRows, u8PairRangeMap, hp.u8PairInTable, hp.u8PairUnitOutTable,
      mapTable, u8PairInTable, u8PairUnitOutTable, u8PairInRows, u8PairUnitOutRows,
      List.map_map, Function.comp_def, MutConstant.map, List.map_cons, List.map_nil]
    exact find?_zip_map u8Pairs
      (fun p => (.tuple [.field (p.1 : F), .field (p.2 : F)] : MutConstant F))
      (fun _ => (.tuple [] : MutConstant F))
      (b0, b1) (mem_u8Pairs.mpr ⟨hb0, hb1⟩) (fun _ _ _ => rfl)
  simp [prepareCall, hp.u8PairRangeNotFn, lookupMap, hp.u8PairRangeMap,
    show u8PairRangeMap.params = [("b0", .field), ("b1", .field)] from rfl,
    show u8PairRangeMap.result = .tuple [] from rfl,
    MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
    hfind, MutConstant.toExpr, bind, Except.bind, pure, Except.pure]

private theorem prepareCall_u8_bitops {prog : MutProgram F} (hp : HasPrims prog)
    (sc : SmallCast F) {a b : Nat} (ha : a < 256) (hb : b < 256) :
    prepareCall prog "u8_bitops" ([.field (a : F), .field (b : F)] : List (MutSourceValue F)) =
      .ok ([], .tuple [.literal ((a &&& b : Nat) : F), .literal ((a ||| b : Nat) : F),
                       .literal ((a ^^^ b : Nat) : F)]) := by
  have hfind : (prog.mapRows u8BitopsMap).find?
      (fun row => decide (row.1 = (.tuple [.field (a : F), .field (b : F)] : MutConstant F))) =
      some ((.tuple [.field (a : F), .field (b : F)] : MutConstant F),
            (.tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
                     .field ((a ^^^ b : Nat) : F)] : MutConstant F)) := by
    simp only [MutProgram.mapRows, u8BitopsMap, hp.u8PairInTable, hp.u8BitopsOutTable, mapTable,
      u8PairInTable, u8BitopsOutTable, u8PairInRows, u8BitopsOutRows,
      List.map_map, Function.comp_def, MutConstant.map, List.map_cons, List.map_nil]
    exact find?_zip_map u8Pairs
      (fun p => (.tuple [.field (p.1 : F), .field (p.2 : F)] : MutConstant F))
      (fun p => (.tuple [.field ((p.1 &&& p.2 : Nat) : F),
                         .field ((p.1 ||| p.2 : Nat) : F),
                         .field ((p.1 ^^^ p.2 : Nat) : F)] : MutConstant F))
      (a, b) (mem_u8Pairs.mpr ⟨ha, hb⟩) (by
        intro ⟨p1, p2⟩ hpMem heq
        rw [mem_u8Pairs] at hpMem
        simp only [MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
        have h1 : p1 = a :=
          sc.inj (by unfold castBound; omega) (by unfold castBound; omega) heq.1
        have h2 : p2 = b :=
          sc.inj (by unfold castBound; omega) (by unfold castBound; omega) heq.2
        subst h1; subst h2; rfl)
  simp [prepareCall, hp.u8BitopsNotFn, lookupMap, hp.u8BitopsMap,
    show u8BitopsMap.params = [("a", .field), ("b", .field)] from rfl,
    show u8BitopsMap.result = ty3 from rfl, ty3,
    MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
    hfind, MutConstant.toExpr, bind, Except.bind, pure, Except.pure]

private theorem prepareCall_pow2_u32 {prog : MutProgram F} (hp : HasPrims prog)
    (sc : SmallCast F) {k : Nat} (hk : k < 32) :
    prepareCall prog "pow2_u32" ([.field (k : F)] : List (MutSourceValue F)) =
      .ok ([], .literal ((2 ^ k : Nat) : F)) := by
  have hfind : (prog.mapRows pow2U32Map).find?
      (fun row => decide (row.1 = (.tuple [.field (k : F)] : MutConstant F))) =
      some ((.tuple [.field (k : F)] : MutConstant F), (.field ((2 ^ k : Nat) : F) : MutConstant F)) := by
    simp only [MutProgram.mapRows, pow2U32Map, hp.pow2InTable, hp.pow2OutTable, mapTable,
      pow2U32InTable, pow2U32OutTable, rangeInRows, pow2U32OutRows, List.map_map,
      Function.comp_def, MutConstant.map, List.map_cons, List.map_nil]
    exact find?_zip_map_range
      (fun i => (.tuple [.field (i : F)] : MutConstant F))
      (fun i => (.field ((2 ^ i : Nat) : F) : MutConstant F))
      32 k hk (by
        intro i hi heq
        simp only [MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
        exact sc.inj (by unfold castBound; omega) (by unfold castBound; omega) heq)
  simp [prepareCall, hp.pow2NotFn, lookupMap, hp.pow2Map,
    show pow2U32Map.params = [("k", .field)] from rfl,
    show pow2U32Map.result = .field from rfl,
    MutValue.type, MutValue.toConstant?, MutValue.hasType,
    hfind, MutConstant.toExpr, bind, Except.bind, pure, Except.pure]

private theorem EvalOk.u8_range {prog : MutProgram F} (hp : HasPrims prog)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {s : MutStore F} {e : MutExpr F} {k n : Nat}
    (he : EvalOk prog hints natDec locals e s (.field (n : F)) k) (hn : n < 256) :
    EvalOk prog hints natDec locals (.call "u8_range" [e]) s (.tuple []) (k + 2) :=
  (EvalOk.call1 he (prepareCall_u8_range hp hn) EvalOk.unit).mono (by omega)

private theorem EvalOk.u7_range {prog : MutProgram F} (hp : HasPrims prog)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {s : MutStore F} {e : MutExpr F} {k n : Nat}
    (he : EvalOk prog hints natDec locals e s (.field (n : F)) k) (hn : n < 128) :
    EvalOk prog hints natDec locals (.call "u7_range" [e]) s (.tuple []) (k + 2) :=
  (EvalOk.call1 he (prepareCall_u7_range hp hn) EvalOk.unit).mono (by omega)

private theorem EvalOk.u8_pair_range {prog : MutProgram F} (hp : HasPrims prog)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {s : MutStore F} {e0 e1 : MutExpr F} {k0 k1 b0 b1 : Nat}
    (h0 : EvalOk prog hints natDec locals e0 s (.field (b0 : F)) k0)
    (h1 : EvalOk prog hints natDec locals e1 s (.field (b1 : F)) k1)
    (hb0 : b0 < 256) (hb1 : b1 < 256) :
    EvalOk prog hints natDec locals (.call "u8_pair_range" [e0, e1]) s (.tuple [])
      (max k0 k1 + 2) :=
  (EvalOk.call2 h0 h1 (prepareCall_u8_pair_range hp hb0 hb1) EvalOk.unit).mono (by omega)

private theorem EvalOk.u8_bitops {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {s : MutStore F} {ea eb : MutExpr F} {ka kb a b : Nat}
    (hea : EvalOk prog hints natDec locals ea s (.field (a : F)) ka)
    (heb : EvalOk prog hints natDec locals eb s (.field (b : F)) kb)
    (ha : a < 256) (hb : b < 256) :
    EvalOk prog hints natDec locals (.call "u8_bitops" [ea, eb]) s
      (.tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
               .field ((a ^^^ b : Nat) : F)]) (max ka kb + 3) :=
  (EvalOk.call2 hea heb (prepareCall_u8_bitops hp sc ha hb)
    (EvalOk.tuple3 (EvalOk.lit _) (EvalOk.lit _) (EvalOk.lit _))).mono (by omega)

private theorem EvalOk.pow2_u32 {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {s : MutStore F} {ek : MutExpr F} {kk k : Nat}
    (hek : EvalOk prog hints natDec locals ek s (.field (k : F)) kk) (hk : k < 32) :
    EvalOk prog hints natDec locals (.call "pow2_u32" [ek]) s (.field ((2 ^ k : Nat) : F))
      (kk + 2) :=
  (EvalOk.call1 hek (prepareCall_pow2_u32 hp sc hk) (EvalOk.lit _)).mono (by omega)

/-! ### Forward `prepareCall` Helpers for 1-, 2-, 4-, 5-Argument Primitive Functions -/

private theorem prepareCall_fn1 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 : String} (hparams : func.params = [(p1, .field)]) (v1 : F) :
    prepareCall prog func.name ([.field v1] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1)], func.body.map Nat.cast) := by
  simp [prepareCall, hp.hasFn func hfunc, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

private theorem prepareCall_fn2 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 p2 : String} (hparams : func.params = [(p1, .field), (p2, .field)]) (v1 v2 : F) :
    prepareCall prog func.name ([.field v1, .field v2] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1), (p2, .field v2)], func.body.map Nat.cast) := by
  simp [prepareCall, hp.hasFn func hfunc, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

private theorem prepareCall_fn3 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 p2 p3 : String}
    (hparams : func.params = [(p1, .field), (p2, .field), (p3, .field)])
    (v1 v2 v3 : F) :
    prepareCall prog func.name
      ([.field v1, .field v2, .field v3] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1), (p2, .field v2), (p3, .field v3)],
           func.body.map Nat.cast) := by
  simp [prepareCall, hp.hasFn func hfunc, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

private theorem prepareCall_fn4 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 p2 p3 p4 : String}
    (hparams : func.params = [(p1, .field), (p2, .field), (p3, .field), (p4, .field)])
    (v1 v2 v3 v4 : F) :
    prepareCall prog func.name
      ([.field v1, .field v2, .field v3, .field v4] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1), (p2, .field v2), (p3, .field v3), (p4, .field v4)],
           func.body.map Nat.cast) := by
  simp [prepareCall, hp.hasFn func hfunc, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

private theorem prepareCall_fn5 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 p2 p3 p4 p5 : String}
    (hparams : func.params = [(p1, .field), (p2, .field), (p3, .field), (p4, .field), (p5, .field)])
    (v1 v2 v3 v4 v5 : F) :
    prepareCall prog func.name
      ([.field v1, .field v2, .field v3, .field v4, .field v5] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1), (p2, .field v2), (p3, .field v3), (p4, .field v4), (p5, .field v5)],
           func.body.map Nat.cast) := by
  simp [prepareCall, hp.hasFn func hfunc, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

/-! ### Forward Completeness of All 47 Pure Helpers -/

private theorem evalOk_range16_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < 2 ^ 16) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec [("x", .field (x : F))]
      (range16.body.map Nat.cast) s (.tuple []) 8 := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hsum : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) := by
    have : b0 + 256 * b1 = x := by dsimp [b0, b1]; omega
    rw [← this]; push_cast; ring
  have hhint : primHintsWith toNat prog.enums "prim.range16" (.field (x : F)) ty2 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F)],
        by simp [ty2, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty2,
      hto x (by unfold castBound; omega), b0, b1, bind, Except.bind, pure, Except.pure]
  simp only [range16, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb0 hb1)
      (EvalOk.assertEq_field (EvalOk.var rfl)
        (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) hsum))).mono (by decide)

private theorem evalOk_range16_call {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {e : MutExpr F}
    {x k : Nat} (hx : x < 2 ^ 16) {s : MutStore F}
    (he : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e s (.field (x : F)) k) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_range16" [e]) s (.tuple []) (max k 8 + 1) :=
  EvalOk.call1 he (prepareCall_fn1 hp range16 (by simp [primFunctions]) rfl _)
    (evalOk_range16_body hp hto hx s)

private theorem evalOk_split16_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec [("x", .field (x : F))]
      (pSplit16.body.map Nat.cast) s
      (.tuple [.field ((x % 65536 : Nat) : F), .field ((x / 65536 : Nat) : F)]) 13 := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256; let b3 := (x / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hloEq : (b0 : F) + ((256 : Nat) : F) * (b1 : F) = ((x % 65536 : Nat) : F) := by
    have : b0 + 256 * b1 = x % 65536 := by dsimp [b0, b1]; omega
    rw [← this]; push_cast; ring
  have hhiEq : (b2 : F) + ((256 : Nat) : F) * (b3 : F) = ((x / 65536 : Nat) : F) := by
    have : b2 + 256 * b3 = x / 65536 := by dsimp [b2, b3]; unfold limbLimit at hx; omega
    rw [← this]; push_cast; ring
  have hsum : (x : F) = ((x % 65536 : Nat) : F) + ((65536 : Nat) : F) * ((x / 65536 : Nat) : F) := by
    have : x % 65536 + 65536 * (x / 65536) = x := by omega
    conv_lhs => rw [← this]
    push_cast; ring
  have hhint : primHintsWith toNat prog.enums "prim.range32" (.field (x : F)) ty4 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hto x (by unfold limbLimit castBound at *; omega), b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  simp only [pSplit16, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb0 hb1)
      (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb2 hb3)
        (EvalOk.letBind
          (by rw [← hloEq]; exact EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
          (EvalOk.letBind
            (by rw [← hhiEq]; exact EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
            (EvalOk.seq
              (EvalOk.assertEq_field (EvalOk.var rfl)
                (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) hsum)
              (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))))).mono (by decide)

private theorem evalOk_split16_call {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {e : MutExpr F}
    {x k : Nat} (hx : x < limbLimit) {s : MutStore F}
    (he : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e s (.field (x : F)) k) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_split16" [e]) s
      (.tuple [.field ((x % 65536 : Nat) : F), .field ((x / 65536 : Nat) : F)]) (max k 13 + 1) :=
  EvalOk.call1 he (prepareCall_fn1 hp pSplit16 (by simp [primFunctions]) rfl _)
    (evalOk_split16_body hp hto hx s)

private theorem evalOk_range31_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < rcLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec [("x", .field (x : F))]
      (range31.body.map Nat.cast) s (.tuple []) 10 := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256; let b3 := (x / 16777216) % 128
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 128 := Nat.mod_lt _ (by decide)
  have hsum : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) +
      ((65536 : Nat) : F) * (b2 : F) + ((16777216 : Nat) : F) * (b3 : F) := by
    have : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by
      dsimp [b0, b1, b2, b3]; unfold rcLimit at hx; omega
    rw [← this]; push_cast; ring
  have hhint : primHintsWith toNat prog.enums "prim.range31" (.field (x : F)) ty4 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hto x (by unfold rcLimit castBound at *; omega), b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  simp only [range31, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb0 hb1)
      (EvalOk.seq (EvalOk.u8_range hp (EvalOk.var rfl) hb2)
        (EvalOk.seq (EvalOk.u7_range hp (EvalOk.var rfl) hb3)
          (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl) hsum))))).mono (by decide)

private theorem evalOk_range31_call {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {e : MutExpr F}
    {x k : Nat} (hx : x < rcLimit) {s : MutStore F}
    (he : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e s (.field (x : F)) k) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_range31" [e]) s (.tuple []) (max k 10 + 1) :=
  EvalOk.call1 he (prepareCall_fn1 hp range31 (by simp [primFunctions]) rfl _)
    (evalOk_range31_body hp hto hx s)

private theorem evalOk_range32_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec [("x", .field (x : F))]
      (range32.body.map Nat.cast) s (.tuple []) 10 := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256; let b3 := (x / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hsum : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) +
      ((65536 : Nat) : F) * (b2 : F) + ((16777216 : Nat) : F) * (b3 : F) := by
    have : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by
      dsimp [b0, b1, b2, b3]; unfold limbLimit at hx; omega
    rw [← this]; push_cast; ring
  have hhint : primHintsWith toNat prog.enums "prim.range32" (.field (x : F)) ty4 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hto x (by unfold limbLimit castBound at *; omega), b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  simp only [range32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb0 hb1)
      (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb2 hb3)
        (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl) hsum)))).mono (by decide)

private theorem evalOk_range32_call {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {e : MutExpr F}
    {x k : Nat} (hx : x < limbLimit) {s : MutStore F}
    (he : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e s (.field (x : F)) k) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_range32" [e]) s (.tuple []) (max k 10 + 1) :=
  EvalOk.call1 he (prepareCall_fn1 hp range32 (by simp [primFunctions]) rfl _)
    (evalOk_range32_body hp hto hx s)

/-- Reusable forward completeness lemma for the 4-step Euclidean division check block used in
`p_u64_shr_k` and `p_u64_shl_k`:
`p_range32(r); p_range32(p - 1 - r); p_range32(q); assertEq(x, r + q * p); body`. -/
private theorem EvalOk.divpow_check {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat} {s : MutStore F}
    {tag xName rName qName pName : String} {x r q p kb : Nat}
    {body : MutExpr F} {res : MutSourceValue F}
    (hx : locals.find? (·.1 == xName) = some (xName, .field (x : F)))
    (hr : locals.find? (·.1 == rName) = some (rName, .field (r : F)))
    (hq : locals.find? (·.1 == qName) = some (qName, .field (q : F)))
    (hpv : locals.find? (·.1 == pName) = some (pName, .field (p : F)))
    (hrLt : r < p) (hpLt : p < limbLimit) (hqLt : q < limbLimit)
    (hEq : x = r + q * p)
    (hbody : EvalOk prog (primHintsWith toNat prog.enums) natDec locals body s res kb) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.letValue .wildcard (.call "p_range32" [.var rName])
        (.letValue .wildcard (.call "p_range32"
            [.binary .sub (.binary .sub (.var pName) (.literal ((1 : Nat) : F))) (.var rName)])
          (.letValue .wildcard (.call "p_range32" [.var qName])
            (.letValue .wildcard (.assertEq { message := some tag } (.var xName)
                (.binary .add (.var rName) (.binary .mul (.var qName) (.var pName))))
              body))))
      s res (max kb 11 + 4) := by
  have hr32 : r < limbLimit := lt_trans hrLt hpLt
  have hd32 : p - 1 - r < limbLimit := by omega
  have hdF : (p : F) - ((1 : Nat) : F) - (r : F) = ((p - 1 - r : Nat) : F) := by
    have h1 : ((p - 1 - r : Nat) : F) + ((1 : Nat) : F) + (r : F) = (p : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show p - 1 - r + 1 + r = p by omega]
    linear_combination -h1
  have hEqF : (x : F) = (r : F) + (q : F) * (p : F) := by rw [hEq]; push_cast; ring
  exact (EvalOk.seq (evalOk_range32_call hp hto hr32 (EvalOk.var hr))
    (EvalOk.seq (evalOk_range32_call hp hto hd32
        (by rw [← hdF]; exact EvalOk.sub (EvalOk.sub (EvalOk.var hpv) (EvalOk.lit _)) (EvalOk.var hr)))
      (EvalOk.seq (evalOk_range32_call hp hto hqLt (EvalOk.var hq))
        (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var hx)
            (EvalOk.add (EvalOk.var hr) (EvalOk.mul (EvalOk.var hq) (EvalOk.var hpv))) hEqF)
          hbody)))).mono (by omega)

private theorem evalOk_add31_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (hsum : a + b < rcLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pAdd31.body.map Nat.cast) s (.field ((a + b : Nat) : F)) 16 := by
  simp only [pAdd31, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letBind
    (by simpa [Nat.cast_add] using EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl))
    (EvalOk.seq (evalOk_range31_call hp hto hsum (EvalOk.var rfl)) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_sub31_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pSub31.body.map Nat.cast) s (.field ((a - b : Nat) : F)) 17 := by
  simp only [pSub31, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hlt : a < b
  · have hd : b - a - 1 < rcLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.sub31"
        (.tuple [.field (a : F), .field (b : F)]) ty2 =
        .ok ⟨.tuple [.field ((1 : Nat) : F), .field ((b - a - 1 : Nat) : F)],
          by simp [ty2, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty2,
        hto a (by unfold rcLimit castBound at *; omega),
        hto b (by unfold rcLimit castBound at *; omega), hlt,
        bind, Except.bind, pure, Except.pure]
    have hsum : (b : F) = (a : F) + ((1 : Nat) : F) + ((b - a - 1 : Nat) : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show a + 1 + (b - a - 1) = b by omega]
    refine (EvalOk.letVal
      (bs := [("lt", .field ((1 : Nat) : F)), ("diff", .field ((b - a - 1 : Nat) : F))])
      (by simpa [MutConstant.toValue, MutValue.mapAddress] using
            EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.seq (evalOk_range31_call hp hto hd (EvalOk.var rfl))
        (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
          (EvalOk.seq
            (EvalOk.assertEq_field (EvalOk.var rfl)
              (EvalOk.add (EvalOk.add (EvalOk.var rfl) (EvalOk.lit _)) (EvalOk.var rfl)) hsum)
            (by rw [show a - b = 0 by omega]; exact EvalOk.lit _))))).mono (by decide)
  · have hd : a - b < rcLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.sub31"
        (.tuple [.field (a : F), .field (b : F)]) ty2 =
        .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((a - b : Nat) : F)],
          by simp [ty2, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty2,
        hto a (by unfold rcLimit castBound at *; omega),
        hto b (by unfold rcLimit castBound at *; omega), hlt,
        bind, Except.bind, pure, Except.pure]
    have hsum : (a : F) = (b : F) + ((a - b : Nat) : F) := by
      rw [← Nat.cast_add, show b + (a - b) = a by omega]
    refine (EvalOk.letVal
      (bs := [("lt", .field ((0 : Nat) : F)), ("diff", .field ((a - b : Nat) : F))])
      (by simpa [MutConstant.toValue, MutValue.mapAddress] using
            EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.seq (evalOk_range31_call hp hto hd (EvalOk.var rfl))
        (EvalOk.match_arm0 (EvalOk.var rfl) rfl
          (EvalOk.seq
            (EvalOk.assertEq_field (EvalOk.var rfl)
              (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) hsum)
            (EvalOk.var rfl))))).mono (by decide)

private theorem evalOk_blt31_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pBlt31.body.map Nat.cast) s (.field ((boolToNat (decide (a < b)) : Nat) : F)) 17 := by
  simp only [pBlt31, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hlt : a < b
  · have hd : b - a - 1 < rcLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.blt31"
        (.tuple [.field (a : F), .field (b : F)]) ty2 =
        .ok ⟨.tuple [.field ((1 : Nat) : F), .field ((b - a - 1 : Nat) : F)],
          by simp [ty2, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty2,
        hto a (by unfold rcLimit castBound at *; omega),
        hto b (by unfold rcLimit castBound at *; omega), hlt,
        bind, Except.bind, pure, Except.pure]
    have hsum : (b : F) = (a : F) + ((1 : Nat) : F) + ((b - a - 1 : Nat) : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show a + 1 + (b - a - 1) = b by omega]
    refine (EvalOk.letVal
      (bs := [("lt", .field ((1 : Nat) : F)), ("diff", .field ((b - a - 1 : Nat) : F))])
      (by simpa [MutConstant.toValue, MutValue.mapAddress] using
            EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.seq (evalOk_range31_call hp hto hd (EvalOk.var rfl))
        (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
          (EvalOk.seq
            (EvalOk.assertEq_field (EvalOk.var rfl)
              (EvalOk.add (EvalOk.add (EvalOk.var rfl) (EvalOk.lit _)) (EvalOk.var rfl)) hsum)
            (by simp [hlt, boolToNat]; exact EvalOk.lit _))))).mono (by decide)
  · have hd : a - b < rcLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.blt31"
        (.tuple [.field (a : F), .field (b : F)]) ty2 =
        .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((a - b : Nat) : F)],
          by simp [ty2, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty2,
        hto a (by unfold rcLimit castBound at *; omega),
        hto b (by unfold rcLimit castBound at *; omega), hlt,
        bind, Except.bind, pure, Except.pure]
    have hsum : (a : F) = (b : F) + ((a - b : Nat) : F) := by
      rw [← Nat.cast_add, show b + (a - b) = a by omega]
    refine (EvalOk.letVal
      (bs := [("lt", .field ((0 : Nat) : F)), ("diff", .field ((a - b : Nat) : F))])
      (by simpa [MutConstant.toValue, MutValue.mapAddress] using
            EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.seq (evalOk_range31_call hp hto hd (EvalOk.var rfl))
        (EvalOk.match_arm0 (EvalOk.var rfl) rfl
          (EvalOk.seq
            (EvalOk.assertEq_field (EvalOk.var rfl)
              (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) hsum)
            (by simp [hlt, boolToNat]; exact EvalOk.lit _))))).mono (by decide)

private theorem evalOk_ble31_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pBle31.body.map Nat.cast) s (.field ((boolToNat (decide (a ≤ b)) : Nat) : F)) 20 := by
  simp only [pBle31, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hsub : ((1 : Nat) : F) - ((boolToNat (decide (b < a)) : Nat) : F) =
      ((boolToNat (decide (a ≤ b)) : Nat) : F) := by
    by_cases h : a ≤ b
    · have hlt : ¬(b < a) := by omega
      simp [h, hlt, boolToNat]
    · have hlt : b < a := by omega
      simp [h, hlt, boolToNat]
  refine (EvalOk.letBind
    (EvalOk.call2 (EvalOk.var rfl) (EvalOk.var rfl)
      (prepareCall_fn2 hp pBlt31 (by simp [primFunctions]) rfl _ _)
      (evalOk_blt31_body hp hto hb ha s))
    (by rw [← hsub]; exact EvalOk.sub (EvalOk.lit _) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u64_of_field_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < castBound) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec [("x", .field (x : F))]
      (pU64OfField.body.map Nat.cast) s
      (.tuple [.field ((x % 2 ^ 32 : Nat) : F), .field ((x / 2 ^ 32 : Nat) : F)]) 17 := by
  have hlo : x % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hhi : x / 2 ^ 32 < rcLimit := by unfold rcLimit castBound at *; omega
  have hmodHi : (x / 4294967296) % 2147483648 = x / 2 ^ 32 := by
    have : x / 2 ^ 32 < 2147483648 := hhi
    exact Nat.mod_eq_of_lt this
  have hsum : (x : F) = ((x % 2 ^ 32 : Nat) : F) +
      ((4294967296 : Nat) : F) * ((x / 2 ^ 32 : Nat) : F) := by
    have : x % 2 ^ 32 + 4294967296 * (x / 2 ^ 32) = x := by omega
    conv_lhs => rw [← this]
    push_cast; ring
  have hhint : primHintsWith toNat prog.enums "prim.u64_of_field" (.field (x : F)) ty2 =
      .ok ⟨.tuple [.field ((x % 2 ^ 32 : Nat) : F), .field ((x / 2 ^ 32 : Nat) : F)],
        by simp [ty2, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty2,
      hto x hx, hmodHi, bind, Except.bind, pure, Except.pure]
  simp only [pU64OfField, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("lo", .field ((x % 2 ^ 32 : Nat) : F)), ("hi", .field ((x / 2 ^ 32 : Nat) : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (evalOk_range32_call hp hto hlo (EvalOk.var rfl))
      (EvalOk.seq (evalOk_range31_call hp hto hhi (EvalOk.var rfl))
        (EvalOk.seq
          (EvalOk.assertEq_field (EvalOk.var rfl)
            (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) hsum)
          (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))).mono (by decide)

private theorem evalOk_field_of_u64_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {n : Nat} (hn : n < castBound) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("lo", .field ((n % 2 ^ 32 : Nat) : F)), ("hi", .field ((n / 2 ^ 32 : Nat) : F))]
      (pFieldOfU64.body.map Nat.cast) s (.field (n : F)) 15 := by
  have hhi : n / 2 ^ 32 < rcLimit := by unfold rcLimit castBound at *; omega
  have hsum : ((n % 2 ^ 32 : Nat) : F) +
      ((4294967296 : Nat) : F) * ((n / 2 ^ 32 : Nat) : F) = (n : F) := by
    have : n % 2 ^ 32 + 4294967296 * (n / 2 ^ 32) = n := by omega
    conv_rhs => rw [← this]
    push_cast; ring
  simp only [pFieldOfU64, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.seq (evalOk_range31_call hp hto hhi (EvalOk.var rfl))
    (by rw [← hsum]; exact EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))).mono (by decide)

private theorem evalOk_u64_add_c_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64AddC.body.map Nat.cast) s
      (.tuple [.field ((((a + b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a + b) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
               .field ((if a + b < 2 ^ 64 then 0 else 1 : Nat) : F)]) 20 := by
  let s0 := a % 2 ^ 32 + b % 2 ^ 32
  let r_lo := s0 % 2 ^ 32; let c_lo := s0 / 2 ^ 32
  let s1 := a / 2 ^ 32 + b / 2 ^ 32 + c_lo
  let r_hi := s1 % 2 ^ 32; let c_hi := s1 / 2 ^ 32
  have hrlo : r_lo < limbLimit := Nat.mod_lt _ (by decide)
  have hrhi : r_hi < limbLimit := Nat.mod_lt _ (by decide)
  have hclo : c_lo < 2 := by dsimp [c_lo, s0]; omega
  have hchi : c_hi < 2 := by dsimp [c_hi, s1]; unfold natLimit at ha hb; omega
  have hcloSq : (c_lo : F) * (c_lo : F) = (c_lo : F) := by
    have : c_lo = 0 ∨ c_lo = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hchiSq : (c_hi : F) * (c_hi : F) = (c_hi : F) := by
    have : c_hi = 0 ∨ c_hi = 1 := by omega
    rcases this with h | h <;> simp [h]
  have heqLo : ((a % 2 ^ 32 : Nat) : F) + ((b % 2 ^ 32 : Nat) : F) =
      (r_lo : F) + ((4294967296 : Nat) : F) * (c_lo : F) := by
    have : a % 2 ^ 32 + b % 2 ^ 32 = r_lo + 4294967296 * c_lo := by dsimp [r_lo, c_lo, s0]; omega
    rw [← Nat.cast_add, this]; push_cast; ring
  have heqHi : ((a / 2 ^ 32 : Nat) : F) + ((b / 2 ^ 32 : Nat) : F) + (c_lo : F) =
      (r_hi : F) + ((4294967296 : Nat) : F) * (c_hi : F) := by
    have : a / 2 ^ 32 + b / 2 ^ 32 + c_lo = r_hi + 4294967296 * c_hi := by
      dsimp [r_hi, c_hi, s1]; omega
    rw [← Nat.cast_add, ← Nat.cast_add, this]; push_cast; ring
  have hresLo : r_lo = ((a + b) % 2 ^ 64) % 2 ^ 32 := by
    dsimp [r_lo, s0]; unfold natLimit at ha hb; omega
  have hresHi : r_hi = ((a + b) % 2 ^ 64) / 2 ^ 32 := by
    dsimp [r_hi, s1, c_lo, s0]; unfold natLimit at ha hb; omega
  have hresC : c_hi = if a + b < 2 ^ 64 then 0 else 1 := by
    dsimp [c_hi, s1, c_lo, s0]; unfold natLimit at ha hb; split_ifs <;> omega
  have hhint : primHintsWith toNat prog.enums "prim.u64_add_c"
      (.tuple [.field ((a % 2 ^ 32 : Nat) : F), .field ((a / 2 ^ 32 : Nat) : F),
               .field ((b % 2 ^ 32 : Nat) : F), .field ((b / 2 ^ 32 : Nat) : F)]) ty4 =
      .ok ⟨.tuple [.field (r_lo : F), .field (c_lo : F), .field (r_hi : F), .field (c_hi : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    have hal := hto (a % 4294967296) (by unfold castBound; omega)
    have hah := hto (a / 4294967296) (by unfold natLimit castBound at *; omega)
    have hbl := hto (b % 4294967296) (by unfold castBound; omega)
    have hbh := hto (b / 4294967296) (by unfold natLimit castBound at *; omega)
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hal, hah, hbl, hbh, r_lo, c_lo, r_hi, c_hi, s0, s1,
      bind, Except.bind, pure, Except.pure]
  simp only [pU64AddC, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hhi : a / 2 ^ 32 = 0 ∧ b / 2 ^ 32 = 0
  · rcases hhi with ⟨hah0, hbh0⟩
    have hrhi0 : r_hi = c_lo := by dsimp [r_hi, s1]; omega
    have hchi0 : c_hi = 0 := by dsimp [c_hi, s1]; omega
    refine (EvalOk.match_tuple2_arm0 (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))
      (by rw [hah0]) (by rw [hbh0])
      (EvalOk.letVal
        (bs := [("r_lo", .field (r_lo : F)), ("c_lo", .field (c_lo : F))])
        (by simpa [MutConstant.toValue, MutValue.mapAddress] using
              EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
        (EvalOk.seq (evalOk_range32_call hp hto hrlo (EvalOk.var rfl))
          (EvalOk.seq (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hcloSq)
            (EvalOk.seq
              (EvalOk.assertEq_field (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl))
                (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heqLo)
              (by rw [← hresLo, ← hresHi, ← hresC, hrhi0, hchi0]
                  exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))))))).mono (by decide)
  · have hne : ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) ∨
        ((0 : Nat) : F) ≠ ((b / 2 ^ 32 : Nat) : F) := by
      by_cases hah0 : a / 2 ^ 32 = 0
      · right; intro h
        exact hhi ⟨hah0, (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) h).symm⟩
      · left; intro h
        exact hah0 (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) h).symm
    refine (EvalOk.match_tuple2_arm1_wild (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hne
      (EvalOk.letVal
        (bs := [("r_lo", .field (r_lo : F)), ("c_lo", .field (c_lo : F)),
                ("r_hi", .field (r_hi : F)), ("c_hi", .field (c_hi : F))])
        (by simpa [MutConstant.toValue, MutValue.mapAddress] using
              EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
        (EvalOk.seq (evalOk_range32_call hp hto hrlo (EvalOk.var rfl))
          (EvalOk.seq (evalOk_range32_call hp hto hrhi (EvalOk.var rfl))
            (EvalOk.seq (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hcloSq)
              (EvalOk.seq (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hchiSq)
                (EvalOk.seq
                  (EvalOk.assertEq_field (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl))
                    (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heqLo)
                  (EvalOk.seq
                    (EvalOk.assertEq_field (EvalOk.add (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl))
                      (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heqHi)
                    (by rw [← hresLo, ← hresHi, ← hresC]
                        exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)))))))))).mono (by decide)

private theorem evalOk_u64_add_c_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 e4 : MutExpr F} {a b k1 k2 k3 k4 : Nat}
    (ha : a < natLimit) (hb : b < natLimit) {s : MutStore F}
    (h1 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e3 s (.field ((b % 2 ^ 32 : Nat) : F)) k3)
    (h4 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e4 s (.field ((b / 2 ^ 32 : Nat) : F)) k4) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_u64_add_c" [e1, e2, e3, e4]) s
      (.tuple [.field ((((a + b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a + b) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
               .field ((if a + b < 2 ^ 64 then 0 else 1 : Nat) : F)])
      (max (max (max k1 k2) (max k3 k4)) 20 + 1) :=
  EvalOk.call4 h1 h2 h3 h4 (prepareCall_fn4 hp pU64AddC (by simp [primFunctions]) rfl _ _ _ _)
    (evalOk_u64_add_c_body hp sc hto ha hb s)

private theorem evalOk_add_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (hsum : a + b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pAdd.body.map Nat.cast) s
      (.tuple [.field (((a + b) % 2 ^ 32 : Nat) : F), .field (((a + b) / 2 ^ 32 : Nat) : F)]) 24 := by
  have ha : a < natLimit := by omega
  have hb : b < natLimit := by omega
  have hmod : (a + b) % 2 ^ 64 = a + b := Nat.mod_eq_of_lt hsum
  have hlt : a + b < 2 ^ 64 := hsum
  simp only [pAdd, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("r_lo", .field (((a + b) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field (((a + b) / 2 ^ 32 : Nat) : F)),
            ("carry", .field ((0 : Nat) : F))])
    (by simpa only [hmod, hlt, ↓reduceIte] using
          evalOk_u64_add_c_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) rfl)
      (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)

private theorem evalOk_u64_sub_b_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64SubB.body.map Nat.cast) s
      (.tuple [.field (((if a < b then 2 ^ 64 + a - b else a - b) % 2 ^ 32 : Nat) : F),
               .field (((if a < b then 2 ^ 64 + a - b else a - b) / 2 ^ 32 : Nat) : F),
               .field ((if a < b then 1 else 0 : Nat) : F)]) 20 := by
  let al := a % 2 ^ 32; let ah := a / 2 ^ 32
  let bl := b % 2 ^ 32; let bh := b / 2 ^ 32
  let br0 := if al < bl then 1 else 0
  let r_lo := al + 4294967296 * br0 - bl
  let br1 := if ah < bh + br0 then 1 else 0
  let r_hi := ah + 4294967296 * br1 - (bh + br0)
  have hrlo : r_lo < limbLimit := by dsimp [r_lo, br0, al, bl]; unfold limbLimit; split_ifs <;> omega
  have hrhi : r_hi < limbLimit := by
    dsimp [r_hi, br1, br0, ah, bh]; unfold natLimit limbLimit at *; split_ifs <;> omega
  have hbr0Sq : (br0 : F) * (br0 : F) = (br0 : F) := by dsimp [br0]; split_ifs <;> simp
  have hbr1Sq : (br1 : F) * (br1 : F) = (br1 : F) := by dsimp [br1]; split_ifs <;> simp
  have heqLo : (al : F) + ((4294967296 : Nat) : F) * (br0 : F) = (bl : F) + (r_lo : F) := by
    have : al + 4294967296 * br0 = bl + r_lo := by dsimp [r_lo, br0]; split_ifs <;> omega
    rw [← Nat.cast_mul, ← Nat.cast_add, this]; push_cast; ring
  have heqHi : (ah : F) + ((4294967296 : Nat) : F) * (br1 : F) = (bh : F) + (br0 : F) + (r_hi : F) := by
    have : ah + 4294967296 * br1 = bh + br0 + r_hi := by
      dsimp [r_hi, br1, br0]; unfold natLimit at ha hb; split_ifs <;> omega
    rw [← Nat.cast_mul, ← Nat.cast_add, this]; push_cast; ring
  have hbr1Eq : br1 = if a < b then 1 else 0 := by
    dsimp [br1, br0, al, ah, bl, bh]; unfold natLimit at ha hb; split_ifs <;> omega
  have hrloEq : r_lo = (if a < b then 2 ^ 64 + a - b else a - b) % 2 ^ 32 := by
    dsimp [r_lo, br0, al, bl]; unfold natLimit at ha hb; split_ifs <;> omega
  have hrhiEq : r_hi = (if a < b then 2 ^ 64 + a - b else a - b) / 2 ^ 32 := by
    dsimp [r_hi, br1, br0, al, ah, bl, bh]; unfold natLimit at ha hb; split_ifs <;> omega
  have hhint : primHintsWith toNat prog.enums "prim.u64_sub_b"
      (.tuple [.field (al : F), .field (ah : F), .field (bl : F), .field (bh : F)]) ty4 =
      .ok ⟨.tuple [.field (r_lo : F), .field (br0 : F), .field (r_hi : F), .field (br1 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    have hal := hto al (by dsimp [al]; unfold castBound; omega)
    have hah := hto ah (by dsimp [ah]; unfold natLimit castBound at *; omega)
    have hbl := hto bl (by dsimp [bl]; unfold castBound; omega)
    have hbh := hto bh (by dsimp [bh]; unfold natLimit castBound at *; omega)
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hal, hah, hbl, hbh, r_lo, br0, r_hi, br1, bind, Except.bind, pure, Except.pure]
  simp only [pU64SubB, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hhi : ah = 0 ∧ bh = 0
  · rcases hhi with ⟨hah0, hbh0⟩
    have hbrEq : br1 = br0 := by
      dsimp [br1, br0]; rw [hah0, hbh0]; by_cases h : al < bl <;> simp [h]
    have hrhiMul : (br0 : F) * ((4294967295 : Nat) : F) = (r_hi : F) := by
      have : br0 * 4294967295 = r_hi := by
        dsimp [r_hi, br1, br0]; rw [hah0, hbh0]; by_cases h : al < bl <;> simp [h]
      rw [← this]; push_cast; ring
    refine (EvalOk.match_tuple2_arm0 (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))
      (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
      (by change ((0 : Nat) : F) = (bh : F); rw [hbh0])
      (EvalOk.letVal
        (bs := [("r_lo", .field (r_lo : F)), ("br0", .field (br0 : F))])
        (by simpa [MutConstant.toValue, MutValue.mapAddress] using
              EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
        (EvalOk.seq (evalOk_range32_call hp hto hrlo (EvalOk.var rfl))
          (EvalOk.seq (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hbr0Sq)
            (EvalOk.seq
              (EvalOk.assertEq_field
                (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) heqLo)
              (by rw [← hrloEq, ← hrhiEq, ← hbr1Eq, hbrEq, ← hrhiMul]
                  exact EvalOk.tuple3 (EvalOk.var rfl)
                    (EvalOk.mul (EvalOk.var rfl) (EvalOk.lit _)) (EvalOk.var rfl))))))).mono (by decide)
  · have hne : ((0 : Nat) : F) ≠ (ah : F) ∨ ((0 : Nat) : F) ≠ (bh : F) := by
      by_cases hah0 : ah = 0
      · right; intro h
        exact hhi ⟨hah0, (sc.inj (by unfold castBound; omega) (by dsimp [bh]; unfold natLimit castBound at *; omega) h).symm⟩
      · left; intro h
        exact hah0 (sc.inj (by unfold castBound; omega) (by dsimp [ah]; unfold natLimit castBound at *; omega) h).symm
    refine (EvalOk.match_tuple2_arm1_wild (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hne
      (EvalOk.letVal
        (bs := [("r_lo", .field (r_lo : F)), ("br0", .field (br0 : F)),
                ("r_hi", .field (r_hi : F)), ("br1", .field (br1 : F))])
        (by simpa [MutConstant.toValue, MutValue.mapAddress] using
              EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
        (EvalOk.seq (evalOk_range32_call hp hto hrlo (EvalOk.var rfl))
          (EvalOk.seq (evalOk_range32_call hp hto hrhi (EvalOk.var rfl))
            (EvalOk.seq (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hbr0Sq)
              (EvalOk.seq (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hbr1Sq)
                (EvalOk.seq
                  (EvalOk.assertEq_field
                    (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                    (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) heqLo)
                  (EvalOk.seq
                    (EvalOk.assertEq_field
                      (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                      (EvalOk.add (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl)) heqHi)
                    (by rw [← hrloEq, ← hrhiEq, ← hbr1Eq]
                        exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)))))))))).mono (by decide)

private theorem evalOk_u64_sub_b_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 e4 : MutExpr F} {a b k1 k2 k3 k4 : Nat}
    (ha : a < natLimit) (hb : b < natLimit) {s : MutStore F}
    (h1 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e3 s (.field ((b % 2 ^ 32 : Nat) : F)) k3)
    (h4 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e4 s (.field ((b / 2 ^ 32 : Nat) : F)) k4) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_u64_sub_b" [e1, e2, e3, e4]) s
      (.tuple [.field (((if a < b then 2 ^ 64 + a - b else a - b) % 2 ^ 32 : Nat) : F),
               .field (((if a < b then 2 ^ 64 + a - b else a - b) / 2 ^ 32 : Nat) : F),
               .field ((if a < b then 1 else 0 : Nat) : F)])
      (max (max (max k1 k2) (max k3 k4)) 20 + 1) :=
  EvalOk.call4 h1 h2 h3 h4 (prepareCall_fn4 hp pU64SubB (by simp [primFunctions]) rfl _ _ _ _)
    (evalOk_u64_sub_b_body hp sc hto ha hb s)

private theorem evalOk_sub_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pSub.body.map Nat.cast) s
      (.tuple [.field (((a - b) % 2 ^ 32 : Nat) : F), .field (((a - b) / 2 ^ 32 : Nat) : F)]) 24 := by
  simp only [pSub, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hlt : a < b
  · have hsub0 : a - b = 0 := by omega
    refine (EvalOk.letVal
      (bs := [("r_lo", .field (((2 ^ 64 + a - b) % 2 ^ 32 : Nat) : F)),
              ("r_hi", .field (((2 ^ 64 + a - b) / 2 ^ 32 : Nat) : F)),
              ("borrow", .field ((1 : Nat) : F))])
      (by simpa only [hlt, ↓reduceIte] using
            evalOk_u64_sub_b_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
        (by rw [hsub0]; exact EvalOk.tuple2 (EvalOk.lit _) (EvalOk.lit _)))).mono (by decide)
  · refine (EvalOk.letVal
      (bs := [("r_lo", .field (((a - b) % 2 ^ 32 : Nat) : F)),
              ("r_hi", .field (((a - b) / 2 ^ 32 : Nat) : F)),
              ("borrow", .field ((0 : Nat) : F))])
      (by simpa only [hlt, ↓reduceIte] using
            evalOk_u64_sub_b_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.match_arm0 (EvalOk.var rfl) rfl
        (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)

set_option maxHeartbeats 600000 in
private theorem evalOk_u64_mul_w_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64MulW.body.map Nat.cast) s
      (.tuple [.field ((((a * b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a * b) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
               .field ((if a * b < 2 ^ 64 then 0 else 1 : Nat) : F)]) 36 := by
  let al := a % 2 ^ 32; let ah := a / 2 ^ 32
  let bl := b % 2 ^ 32; let bh := b / 2 ^ 32
  have hal : al < limbLimit := Nat.mod_lt _ (by decide)
  have hah : ah < limbLimit := by dsimp [ah]; unfold natLimit limbLimit at *; omega
  have hbl : bl < limbLimit := Nat.mod_lt _ (by decide)
  have hbh : bh < limbLimit := by dsimp [bh]; unfold natLimit limbLimit at *; omega
  let a0 := al % 65536; let a1 := al / 65536
  let a2 := ah % 65536; let a3 := ah / 65536
  let b0 := bl % 65536; let b1 := bl / 65536
  let b2 := bh % 65536; let b3 := bh / 65536
  have ha0 : a0 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2 ^ 16 := by dsimp [a1]; unfold limbLimit at hal; omega
  have ha2 : a2 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have ha3 : a3 < 2 ^ 16 := by dsimp [a3]; unfold limbLimit at hah; omega
  have hb0 : b0 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 ^ 16 := by dsimp [b1]; unfold limbLimit at hbl; omega
  have hb2 : b2 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 2 ^ 16 := by dsimp [b3]; unfold limbLimit at hbh; omega
  let nd0 := a0 * b0
  let nd1 := a0 * b1 + a1 * b0
  let nd2 := a0 * b2 + a1 * b1 + a2 * b0
  let nd3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  let nd4 := a1 * b3 + a2 * b2 + a3 * b1
  let nd5 := a2 * b3 + a3 * b2
  let nd6 := a3 * b3
  have hmul16 : ∀ x y, x < 2 ^ 16 → y < 2 ^ 16 → x * y < 2 ^ 32 := fun x y hx hy =>
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide)
  have hnd0 : nd0 < 2 ^ 32 := hmul16 _ _ ha0 hb0
  have hnd1 : nd1 < 2 * 2 ^ 32 := by have := hmul16 _ _ ha0 hb1; have := hmul16 _ _ ha1 hb0; omega
  have hnd2 : nd2 < 3 * 2 ^ 32 := by
    have := hmul16 _ _ ha0 hb2; have := hmul16 _ _ ha1 hb1; have := hmul16 _ _ ha2 hb0; omega
  have hnd3 : nd3 < 4 * 2 ^ 32 := by
    have := hmul16 _ _ ha0 hb3; have := hmul16 _ _ ha1 hb2
    have := hmul16 _ _ ha2 hb1; have := hmul16 _ _ ha3 hb0; omega
  have hnd4 : nd4 < 3 * 2 ^ 32 := by
    have := hmul16 _ _ ha1 hb3; have := hmul16 _ _ ha2 hb2; have := hmul16 _ _ ha3 hb1; omega
  have hnd5 : nd5 < 2 * 2 ^ 32 := by have := hmul16 _ _ ha2 hb3; have := hmul16 _ _ ha3 hb2; omega
  have hnd6 : nd6 < 2 ^ 32 := hmul16 _ _ ha3 hb3
  let s0 := nd0 + 65536 * nd1
  let r_lo := s0 % 4294967296; let k1 := s0 / 4294967296
  let s1 := k1 + nd2 + 65536 * nd3
  let r_hi := s1 % 4294967296; let k2 := s1 / 4294967296
  have hrlo : r_lo < limbLimit := Nat.mod_lt _ (by decide)
  have hk1 : k1 < rcLimit := by dsimp [k1, s0]; unfold rcLimit; omega
  have hrhi : r_hi < limbLimit := Nat.mod_lt _ (by decide)
  have hk2 : k2 < rcLimit := by dsimp [k2, s1]; unfold rcLimit at hk1 ⊢; omega
  have hc0F : (nd0 : F) + ((65536 : Nat) : F) * (nd1 : F) =
      (r_lo : F) + ((4294967296 : Nat) : F) * (k1 : F) := by
    have : nd0 + 65536 * nd1 = r_lo + 4294967296 * k1 := by dsimp [r_lo, k1, s0]; omega
    rw [← Nat.cast_mul, ← Nat.cast_add, this]; push_cast; ring
  have hc1F : (k1 : F) + (nd2 : F) + ((65536 : Nat) : F) * (nd3 : F) =
      (r_hi : F) + ((4294967296 : Nat) : F) * (k2 : F) := by
    have : k1 + nd2 + 65536 * nd3 = r_hi + 4294967296 * k2 := by dsimp [r_hi, k2, s1]; omega
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, this]; push_cast; ring
  have hprod : a * b = (r_lo + 2 ^ 32 * r_hi) +
      2 ^ 64 * (k2 + nd4 + 65536 * nd5 + 4294967296 * nd6) := by
    have haR : a = a0 + 65536 * a1 + 4294967296 * a2 + 281474976710656 * a3 := by
      dsimp [a0, a1, a2, a3, al, ah]; omega
    have hbR : b = b0 + 65536 * b1 + 4294967296 * b2 + 281474976710656 * b3 := by
      dsimp [b0, b1, b2, b3, bl, bh]; omega
    have h1 : a * b = (nd0 + 65536 * nd1) + 4294967296 * (nd2 + 65536 * nd3) +
        2 ^ 64 * (nd4 + 65536 * nd5 + 4294967296 * nd6) := by
      rw [haR, hbR]; dsimp [nd0, nd1, nd2, nd3, nd4, nd5, nd6]; ring
    have hc0N : nd0 + 65536 * nd1 = r_lo + 4294967296 * k1 := by dsimp [r_lo, k1, s0]; omega
    have hc1N : k1 + nd2 + 65536 * nd3 = r_hi + 4294967296 * k2 := by dsimp [r_hi, k2, s1]; omega
    rw [h1, hc0N]
    have h2 : r_lo + 4294967296 * k1 + 4294967296 * (nd2 + 65536 * nd3) =
        r_lo + 4294967296 * (k1 + nd2 + 65536 * nd3) := by ring
    rw [h2, hc1N]; ring
  have hrLt : r_lo + 2 ^ 32 * r_hi < 2 ^ 64 := by unfold limbLimit at hrlo hrhi; omega
  have hresLo : r_lo = ((a * b) % 2 ^ 64) % 2 ^ 32 := by
    rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLt]; unfold limbLimit at hrlo; omega
  have hresHi : r_hi = ((a * b) % 2 ^ 64) / 2 ^ 32 := by
    rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLt]; unfold limbLimit at hrlo; omega
  have hhint : primHintsWith toNat prog.enums "prim.u64_mul_w"
      (.tuple [.field (al : F), .field (ah : F), .field (bl : F), .field (bh : F)]) ty4 =
      .ok ⟨.tuple [.field (r_lo : F), .field (k1 : F), .field (r_hi : F), .field (k2 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    have h1 := hto al (by unfold limbLimit castBound at *; omega)
    have h2 := hto ah (by unfold limbLimit castBound at *; omega)
    have h3 := hto bl (by unfold limbLimit castBound at *; omega)
    have h4 := hto bh (by unfold limbLimit castBound at *; omega)
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      h1, h2, h3, h4, r_lo, k1, r_hi, k2, s0, s1, nd0, nd1, nd2, nd3, a0, a1, a2, a3, b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  let env : MutEnvironment F Nat :=
    [("d6", .field (nd6 : F)), ("d5", .field (nd5 : F)), ("d4", .field (nd4 : F)),
     ("d3", .field (nd3 : F)), ("d2", .field (nd2 : F)), ("d1", .field (nd1 : F)),
     ("d0", .field (nd0 : F))] ++
    ([("r_lo", .field (r_lo : F)), ("k1", .field (k1 : F)),
      ("r_hi", .field (r_hi : F)), ("k2", .field (k2 : F))] ++
     ([("b2", .field (b2 : F)), ("b3", .field (b3 : F))] ++
      ([("b0", .field (b0 : F)), ("b1", .field (b1 : F))] ++
       ([("a2", .field (a2 : F)), ("a3", .field (a3 : F))] ++
        ([("a0", .field (a0 : F)), ("a1", .field (a1 : F))] ++
         [("a_lo", .field (al : F)), ("a_hi", .field (ah : F)),
          ("b_lo", .field (bl : F)), ("b_hi", .field (bh : F))])))))
  have htail : EvalOk prog (primHintsWith toNat prog.enums) natDec env
      (.matchValue
        (.binary .add (.binary .add (.binary .add (.var "k2") (.var "d4")) (.var "d5")) (.var "d6"))
        [(.literal ((0 : Nat) : F), .tuple [.var "r_lo", .var "r_hi", .literal ((0 : Nat) : F)]),
         (.wildcard, .tuple [.var "r_lo", .var "r_hi", .literal ((1 : Nat) : F)])])
      s (.tuple [.field ((((a * b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
                 .field ((((a * b) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
                 .field ((if a * b < 2 ^ 64 then 0 else 1 : Nat) : F)]) 6 := by
    have hscrut : EvalOk prog (primHintsWith toNat prog.enums) natDec env
        (.binary .add (.binary .add (.binary .add (.var "k2") (.var "d4")) (.var "d5")) (.var "d6"))
        s (.field ((k2 + nd4 + nd5 + nd6 : Nat) : F)) 4 := by
      simpa [Nat.cast_add] using
        (EvalOk.add (EvalOk.add (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl))
          (EvalOk.var rfl)).mono (by decide)
    by_cases hovf : a * b < 2 ^ 64
    · have hsum0 : k2 + nd4 + nd5 + nd6 = 0 := by
        have : k2 + nd4 + 65536 * nd5 + 4294967296 * nd6 = 0 := by
          by_contra hne
          have hge : 1 ≤ k2 + nd4 + 65536 * nd5 + 4294967296 * nd6 := by omega
          have : 2 ^ 64 ≤ 2 ^ 64 * (k2 + nd4 + 65536 * nd5 + 4294967296 * nd6) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        omega
      exact (EvalOk.match_arm0 hscrut (by rw [hsum0])
        (by rw [← hresLo, ← hresHi, ite_eq_left_iff.mpr (fun hc => absurd hovf hc)]
            exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
    · have hsumPos : k2 + nd4 + nd5 + nd6 ≠ 0 := by
        intro h0
        have : k2 = 0 ∧ nd4 = 0 ∧ nd5 = 0 ∧ nd6 = 0 := by omega
        rcases this with ⟨e0, e1, e2, e3⟩
        rw [hprod, e0, e1, e2, e3] at hovf
        omega
      have hne : ((0 : Nat) : F) ≠ ((k2 + nd4 + nd5 + nd6 : Nat) : F) := by
        intro heq
        exact hsumPos (sc.inj (by unfold castBound; omega) (by unfold rcLimit castBound at *; omega) heq).symm
      exact (EvalOk.match_arm1_wild hscrut hne
        (by rw [← hresLo, ← hresHi, ite_eq_right_iff.mpr (fun hc => absurd hc hovf)]
            exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
  simp only [pU64MulW, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hhi : ah = 0 ∧ bh = 0
  · rcases hhi with ⟨hah0, hbh0⟩
    have ha20 : a2 = 0 := by dsimp [a2]; omega
    have ha30 : a3 = 0 := by dsimp [a3]; omega
    have hb20 : b2 = 0 := by dsimp [b2]; omega
    have hb30 : b3 = 0 := by dsimp [b3]; omega
    have hnd2Eq : nd2 = a1 * b1 := by dsimp [nd2]; rw [ha20, hb20]; ring
    have hnd30 : nd3 = 0 := by dsimp [nd3]; rw [ha20, ha30, hb20, hb30]; ring
    have hnd40 : nd4 = 0 := by dsimp [nd4]; rw [ha20, ha30, hb20, hb30]; ring
    have hnd50 : nd5 = 0 := by dsimp [nd5]; rw [ha20, ha30, hb20, hb30]
    have hnd60 : nd6 = 0 := by dsimp [nd6]; rw [ha30, hb30]
    have habLt : a * b < 2 ^ 64 := by
      have ha32 : a < 2 ^ 32 := by dsimp [ah] at hah0; omega
      have hb32 : b < 2 ^ 32 := by dsimp [bh] at hbh0; omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha32 hb32) (by decide)
    have hk20 : k2 = 0 := by
      have h1 := hprod
      rw [hnd40, hnd50, hnd60] at h1
      by_contra hk2ne
      have : 2 ^ 64 ≤ 2 ^ 64 * (k2 + 0 + 65536 * 0 + 4294967296 * 0) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hrhiEq : (k1 : F) + ((a1 * b1 : Nat) : F) = (r_hi : F) := by
      have : k1 + a1 * b1 = r_hi := by
        dsimp [r_hi, s1]; rw [hnd2Eq, hnd30]
        have : k2 = (k1 + a1 * b1) / 4294967296 := by dsimp [k2, s1]; rw [hnd2Eq, hnd30]; simp
        omega
      rw [← this]; push_cast; ring
    refine (EvalOk.match_tuple2_arm0 (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))
      (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
      (by change ((0 : Nat) : F) = (bh : F); rw [hbh0])
      (EvalOk.letVal (bs := [("a0", .field (a0 : F)), ("a1", .field (a1 : F))])
        (evalOk_split16_call hp hto hal (EvalOk.var rfl))
        (by simp [MutPattern.bindings, MutPattern.bindingsList, a0, a1, bind, Option.bind, pure])
        (EvalOk.letVal (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F))])
          (evalOk_split16_call hp hto hbl (EvalOk.var rfl))
          (by simp [MutPattern.bindings, MutPattern.bindingsList, b0, b1, bind, Option.bind, pure])
          (EvalOk.letVal (bs := [("r_lo", .field (r_lo : F)), ("k1", .field (k1 : F))])
            (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                  EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.seq (evalOk_range32_call hp hto hrlo (EvalOk.var rfl))
              (EvalOk.seq (evalOk_range31_call hp hto hk1 (EvalOk.var rfl))
                (EvalOk.letBind (by simpa [nd0] using EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                  (EvalOk.letBind
                    (by simpa [nd1] using
                          EvalOk.add (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                            (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                    (EvalOk.letBind (v := .field ((a1 * b1 : Nat) : F))
                      (by rw [show ((a1 * b1 : Nat) : F) = (a1 : F) * (b1 : F) from Nat.cast_mul a1 b1]
                          exact EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                      (EvalOk.seq
                        (EvalOk.assertEq_field
                          (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                          (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) hc0F)
                        (by rw [← hresLo, ← hresHi, ite_eq_left_iff.mpr (fun hc => absurd habLt hc), ← hrhiEq]
                            exact EvalOk.tuple3 (EvalOk.var rfl)
                              (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.lit _)))))))))))).mono (by decide)
  · have hne : ((0 : Nat) : F) ≠ (ah : F) ∨ ((0 : Nat) : F) ≠ (bh : F) := by
      by_cases hah0 : ah = 0
      · right; intro h
        exact hhi ⟨hah0, (sc.inj (by unfold castBound; omega) (by dsimp [bh]; unfold natLimit castBound at *; omega) h).symm⟩
      · left; intro h
        exact hah0 (sc.inj (by unfold castBound; omega) (by dsimp [ah]; unfold natLimit castBound at *; omega) h).symm
    refine (EvalOk.match_tuple2_arm1_wild (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hne
      (EvalOk.letVal (bs := [("a0", .field (a0 : F)), ("a1", .field (a1 : F))])
        (evalOk_split16_call hp hto hal (EvalOk.var rfl))
        (by simp [MutPattern.bindings, MutPattern.bindingsList, a0, a1, bind, Option.bind, pure])
        (EvalOk.letVal (bs := [("a2", .field (a2 : F)), ("a3", .field (a3 : F))])
          (evalOk_split16_call hp hto hah (EvalOk.var rfl))
          (by simp [MutPattern.bindings, MutPattern.bindingsList, a2, a3, bind, Option.bind, pure])
          (EvalOk.letVal (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F))])
            (evalOk_split16_call hp hto hbl (EvalOk.var rfl))
            (by simp [MutPattern.bindings, MutPattern.bindingsList, b0, b1, bind, Option.bind, pure])
            (EvalOk.letVal (bs := [("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
              (evalOk_split16_call hp hto hbh (EvalOk.var rfl))
              (by simp [MutPattern.bindings, MutPattern.bindingsList, b2, b3, bind, Option.bind, pure])
              (EvalOk.letVal
                (bs := [("r_lo", .field (r_lo : F)), ("k1", .field (k1 : F)),
                        ("r_hi", .field (r_hi : F)), ("k2", .field (k2 : F))])
                (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                      EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
                (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                (EvalOk.seq (evalOk_range32_call hp hto hrlo (EvalOk.var rfl))
                  (EvalOk.seq (evalOk_range31_call hp hto hk1 (EvalOk.var rfl))
                    (EvalOk.seq (evalOk_range32_call hp hto hrhi (EvalOk.var rfl))
                      (EvalOk.seq (evalOk_range31_call hp hto hk2 (EvalOk.var rfl))
                        (EvalOk.letBind
                          (by simpa [nd0] using EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                          (EvalOk.letBind
                            (by simpa [nd1] using
                                  EvalOk.add (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                                    (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                            (EvalOk.letBind
                              (by simpa [nd2] using
                                    EvalOk.add (EvalOk.add (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                                      (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                      (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                              (EvalOk.letBind
                                (by simpa [nd3] using
                                      EvalOk.add (EvalOk.add (EvalOk.add (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                                        (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                        (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                        (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                (EvalOk.seq
                                  (EvalOk.assertEq_field
                                    (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                                    (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) hc0F)
                                  (EvalOk.seq
                                    (EvalOk.assertEq_field
                                      (EvalOk.add (EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl))
                                        (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                                      (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) hc1F)
                                    (EvalOk.letBind
                                      (by simpa [nd4] using
                                            EvalOk.add (EvalOk.add (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                                              (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                              (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                      (EvalOk.letBind
                                        (by simpa [nd5] using
                                              EvalOk.add (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                                                (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                                        (EvalOk.letBind
                                          (by simpa [nd6] using EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                                          htail))))))))))))))))))).mono (by decide)

private theorem evalOk_u64_mul_w_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 e4 : MutExpr F} {a b k1 k2 k3 k4 : Nat}
    (ha : a < natLimit) (hb : b < natLimit) {s : MutStore F}
    (h1 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e3 s (.field ((b % 2 ^ 32 : Nat) : F)) k3)
    (h4 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e4 s (.field ((b / 2 ^ 32 : Nat) : F)) k4) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_u64_mul_w" [e1, e2, e3, e4]) s
      (.tuple [.field ((((a * b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a * b) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
               .field ((if a * b < 2 ^ 64 then 0 else 1 : Nat) : F)])
      (max (max (max k1 k2) (max k3 k4)) 36 + 1) :=
  EvalOk.call4 h1 h2 h3 h4 (prepareCall_fn4 hp pU64MulW (by simp [primFunctions]) rfl _ _ _ _)
    (evalOk_u64_mul_w_body hp sc hto ha hb s)

private theorem evalOk_mul_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    (hprod : a * b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pMul.body.map Nat.cast) s
      (.tuple [.field (((a * b) % 2 ^ 32 : Nat) : F), .field (((a * b) / 2 ^ 32 : Nat) : F)]) 40 := by
  have hmod : (a * b) % 2 ^ 64 = a * b := Nat.mod_eq_of_lt hprod
  have hlt : a * b < 2 ^ 64 := hprod
  simp only [pMul, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("r_lo", .field (((a * b) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field (((a * b) / 2 ^ 32 : Nat) : F)),
            ("ovf", .field ((0 : Nat) : F))])
    (by simpa only [hmod, hlt, ↓reduceIte] using
          evalOk_u64_mul_w_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) rfl)
      (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)

private theorem evalOk_pred_body {prog : MutProgram F} (sc : SmallCast F)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {a : Nat} (ha : a < natLimit) (s : MutStore F) :
    EvalOk prog hints natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pPred.body.map Nat.cast) s
      (.tuple [.field (((a - 1) % 2 ^ 32 : Nat) : F), .field (((a - 1) / 2 ^ 32 : Nat) : F)]) 6 := by
  simp only [pPred, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hlo0 : a % 2 ^ 32 = 0
  · by_cases hhi0 : a / 2 ^ 32 = 0
    · have ha0 : a = 0 := by omega
      exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hlo0])
        (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hhi0])
          (by rw [ha0]; exact EvalOk.tuple2 (EvalOk.lit _) (EvalOk.lit _)))).mono (by decide)
    · have hne : ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) := fun h =>
        hhi0 (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) h).symm
      have hsub : ((a / 2 ^ 32 : Nat) : F) - ((1 : Nat) : F) = (((a - 1) / 2 ^ 32 : Nat) : F) := by
        have hpos : 1 ≤ a / 2 ^ 32 := Nat.pos_of_ne_zero hhi0
        have heq : (a - 1) / 2 ^ 32 = a / 2 ^ 32 - 1 := by omega
        rw [heq]
        have h1 : (((a / 2 ^ 32 - 1 : Nat) : F)) + ((1 : Nat) : F) = ((a / 2 ^ 32 : Nat) : F) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hpos]
        linear_combination -h1
      have hmodEq : (a - 1) % 2 ^ 32 = 4294967295 := by omega
      exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hlo0])
        (EvalOk.match_arm1_wild (EvalOk.var rfl) hne
          (by rw [hmodEq, ← hsub]
              exact EvalOk.tuple2 (EvalOk.lit _) (EvalOk.sub (EvalOk.var rfl) (EvalOk.lit _))))).mono (by decide)
  · have hne : ((0 : Nat) : F) ≠ ((a % 2 ^ 32 : Nat) : F) := fun h =>
      hlo0 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
    have hsub : ((a % 2 ^ 32 : Nat) : F) - ((1 : Nat) : F) = (((a - 1) % 2 ^ 32 : Nat) : F) := by
      have hpos : 1 ≤ a % 2 ^ 32 := Nat.pos_of_ne_zero hlo0
      have heq : (a - 1) % 2 ^ 32 = a % 2 ^ 32 - 1 := by omega
      rw [heq]
      have h1 : (((a % 2 ^ 32 - 1 : Nat) : F)) + ((1 : Nat) : F) = ((a % 2 ^ 32 : Nat) : F) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hpos]
      linear_combination -h1
    have hdivEq : (a - 1) / 2 ^ 32 = a / 2 ^ 32 := by omega
    exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hne
      (by rw [← hsub, hdivEq]
          exact EvalOk.tuple2 (EvalOk.sub (EvalOk.var rfl) (EvalOk.lit _)) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_beq_body {prog : MutProgram F} (sc : SmallCast F)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog hints natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pBeq.body.map Nat.cast) s (.field ((boolToNat (a == b) : Nat) : F)) 6 := by
  simp only [pBeq, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hlo : a % 2 ^ 32 = b % 2 ^ 32
  · by_cases hhi : a / 2 ^ 32 = b / 2 ^ 32
    · have hab : a = b := by omega
      exact (EvalOk.match_arm0 (EvalOk.sub (EvalOk.var rfl) (EvalOk.var rfl)) (by rw [hlo]; simp)
        (EvalOk.match_arm0 (EvalOk.sub (EvalOk.var rfl) (EvalOk.var rfl)) (by rw [hhi]; simp)
          (by subst hab; simpa [boolToNat] using EvalOk.lit ((1 : Nat) : F)))).mono (by decide)
    · have hne : ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) - ((b / 2 ^ 32 : Nat) : F) := fun h =>
        hhi (sc.inj (by unfold natLimit castBound at *; omega) (by unfold natLimit castBound at *; omega)
          (sub_eq_zero.mp (by simpa using h.symm)))
      have habNe : a ≠ b := fun h => hhi (by rw [h])
      exact (EvalOk.match_arm0 (EvalOk.sub (EvalOk.var rfl) (EvalOk.var rfl)) (by rw [hlo]; simp)
        (EvalOk.match_arm1_wild (EvalOk.sub (EvalOk.var rfl) (EvalOk.var rfl)) hne
          (by simpa [beq_false_of_ne habNe, boolToNat] using EvalOk.lit ((0 : Nat) : F)))).mono (by decide)
  · have hne : ((0 : Nat) : F) ≠ ((a % 2 ^ 32 : Nat) : F) - ((b % 2 ^ 32 : Nat) : F) := fun h =>
      hlo (sc.inj (by unfold castBound; omega) (by unfold castBound; omega)
        (sub_eq_zero.mp (by simpa using h.symm)))
    have habNe : a ≠ b := fun h => hlo (by rw [h])
    exact (EvalOk.match_arm1_wild (EvalOk.sub (EvalOk.var rfl) (EvalOk.var rfl)) hne
      (by simpa [beq_false_of_ne habNe, boolToNat] using EvalOk.lit ((0 : Nat) : F))).mono (by decide)

private theorem evalOk_beq_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {e1 e2 e3 e4 : MutExpr F} {a b k1 k2 k3 k4 : Nat}
    (ha : a < natLimit) (hb : b < natLimit) {s : MutStore F}
    (h1 : EvalOk prog hints natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog hints natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog hints natDec locals e3 s (.field ((b % 2 ^ 32 : Nat) : F)) k3)
    (h4 : EvalOk prog hints natDec locals e4 s (.field ((b / 2 ^ 32 : Nat) : F)) k4) :
    EvalOk prog hints natDec locals (.call "p_beq" [e1, e2, e3, e4]) s
      (.field ((boolToNat (a == b) : Nat) : F)) (max (max (max k1 k2) (max k3 k4)) 6 + 1) :=
  EvalOk.call4 h1 h2 h3 h4 (prepareCall_fn4 hp pBeq (by simp [primFunctions]) rfl _ _ _ _)
    (evalOk_beq_body sc ha hb s)

private theorem evalOk_blt_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pBlt.body.map Nat.cast) s (.field ((boolToNat (decide (a < b)) : Nat) : F)) 23 := by
  simp only [pBlt, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hbr : ((if a < b then 1 else 0 : Nat) : F) = ((boolToNat (decide (a < b)) : Nat) : F) := by
    by_cases h : a < b <;> simp [h, boolToNat]
  refine (EvalOk.letVal
    (bs := [("borrow", .field ((if a < b then 1 else 0 : Nat) : F))])
    (evalOk_u64_sub_b_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (by rw [← hbr]; exact EvalOk.var rfl)).mono (by decide)

private theorem evalOk_blt_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 e4 : MutExpr F} {a b k1 k2 k3 k4 : Nat}
    (ha : a < natLimit) (hb : b < natLimit) {s : MutStore F}
    (h1 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e3 s (.field ((b % 2 ^ 32 : Nat) : F)) k3)
    (h4 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e4 s (.field ((b / 2 ^ 32 : Nat) : F)) k4) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals (.call "p_blt" [e1, e2, e3, e4]) s
      (.field ((boolToNat (decide (a < b)) : Nat) : F))
      (max (max (max k1 k2) (max k3 k4)) 23 + 1) :=
  EvalOk.call4 h1 h2 h3 h4 (prepareCall_fn4 hp pBlt (by simp [primFunctions]) rfl _ _ _ _)
    (evalOk_blt_body hp sc hto ha hb s)

private theorem evalOk_ble_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pBle.body.map Nat.cast) s (.field ((boolToNat (decide (a ≤ b)) : Nat) : F)) 24 := by
  simp only [pBle, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hsub : ((1 : Nat) : F) - ((if b < a then 1 else 0 : Nat) : F) =
      ((boolToNat (decide (a ≤ b)) : Nat) : F) := by
    by_cases h : a ≤ b
    · have hlt : ¬(b < a) := by omega
      simp [h, hlt, boolToNat]
    · have hlt : b < a := by omega
      simp [h, hlt, boolToNat]
  refine (EvalOk.letVal
    (bs := [("gt", .field ((if b < a then 1 else 0 : Nat) : F))])
    (evalOk_u64_sub_b_call hp sc hto hb ha (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (by rw [← hsub]; exact EvalOk.sub (EvalOk.lit _) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u64_divmod_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64DivMod.body.map Nat.cast) s
      (.tuple [.field (((a / b) % 2 ^ 32 : Nat) : F), .field (((a / b) / 2 ^ 32 : Nat) : F),
               .field (((a % b) % 2 ^ 32 : Nat) : F), .field (((a % b) / 2 ^ 32 : Nat) : F)]) 54 := by
  simp only [pU64DivMod, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hb0 : b = 0
  · subst hb0
    exact (EvalOk.letBind
      (evalOk_beq_call hp sc (a := 0) (b := 0) hb (by unfold natLimit; decide)
        (EvalOk.var rfl) (EvalOk.var rfl)
        (by simpa using EvalOk.lit ((0 : Nat) : F)) (by simpa using EvalOk.lit ((0 : Nat) : F)))
      (EvalOk.match_arm0 (EvalOk.var rfl) (by simp [boolToNat])
        (by simpa using EvalOk.tuple4 (EvalOk.lit _) (EvalOk.lit _) (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)
  · have hne : ((1 : Nat) : F) ≠ ((boolToNat (b == 0) : Nat) : F) := by
      simp [beq_false_of_ne hb0, boolToNat]
    let q := a / b; let r := a % b
    have hq : q < natLimit := lt_of_le_of_lt (Nat.div_le_self a b) ha
    have hr : r < natLimit := lt_of_le_of_lt (Nat.mod_le a b) ha
    have hrb : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    have hqb : q * b < 2 ^ 64 := by
      have : q * b ≤ a := by
        dsimp [q]; have := Nat.div_add_mod a b; rw [Nat.mul_comm] at this; omega
      unfold natLimit at ha; omega
    have hsum : q * b + r = a := by
      have := Nat.div_add_mod a b; rw [Nat.mul_comm] at this; exact this
    have hhint : primHintsWith toNat prog.enums "prim.u64_divmod"
        (.tuple [.field ((a % 2 ^ 32 : Nat) : F), .field ((a / 2 ^ 32 : Nat) : F),
                 .field ((b % 2 ^ 32 : Nat) : F), .field ((b / 2 ^ 32 : Nat) : F)]) ty4 =
        .ok ⟨.tuple [.field ((q % 2 ^ 32 : Nat) : F), .field ((q / 2 ^ 32 : Nat) : F),
                     .field ((r % 2 ^ 32 : Nat) : F), .field ((r / 2 ^ 32 : Nat) : F)],
          by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      have h1 := hto (a % 4294967296) (by unfold castBound; omega)
      have h2 := hto (a / 4294967296) (by unfold natLimit castBound at *; omega)
      have h3 := hto (b % 4294967296) (by unfold castBound; omega)
      have h4 := hto (b / 4294967296) (by unfold natLimit castBound at *; omega)
      have haR : a % 4294967296 + 4294967296 * (a / 4294967296) = a := by omega
      have hbR : b % 4294967296 + 4294967296 * (b / 4294967296) = b := by omega
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
        h1, h2, h3, h4, haR, hbR, q, r, bind, Except.bind, pure, Except.pure]
    have hql : q % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
    have hqh : q / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
    have hrl : r % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
    have hrh : r / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
    exact (EvalOk.letBind
      (evalOk_beq_call hp sc (a := b) (b := 0) hb (by unfold natLimit; decide)
        (EvalOk.var rfl) (EvalOk.var rfl)
        (by simpa using EvalOk.lit ((0 : Nat) : F)) (by simpa using EvalOk.lit ((0 : Nat) : F)))
      (EvalOk.match_arm1_wild (EvalOk.var rfl) hne
        (EvalOk.letVal
          (bs := [("q_lo", .field ((q % 2 ^ 32 : Nat) : F)), ("q_hi", .field ((q / 2 ^ 32 : Nat) : F)),
                  ("r_lo", .field ((r % 2 ^ 32 : Nat) : F)), ("r_hi", .field ((r / 2 ^ 32 : Nat) : F))])
          (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                EvalOk.hint (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
          (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
          (EvalOk.seq (evalOk_range32_call hp hto hql (EvalOk.var rfl))
            (EvalOk.seq (evalOk_range32_call hp hto hqh (EvalOk.var rfl))
              (EvalOk.seq (evalOk_range32_call hp hto hrl (EvalOk.var rfl))
                (EvalOk.seq (evalOk_range32_call hp hto hrh (EvalOk.var rfl))
                  (EvalOk.letBind
                    (evalOk_blt_call hp sc hto hr hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
                    (EvalOk.seq
                      (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) (by simp [hrb, boolToNat]))
                      (EvalOk.letVal
                        (bs := [("p_lo", .field (((q * b) % 2 ^ 32 : Nat) : F)),
                                ("p_hi", .field (((q * b) / 2 ^ 32 : Nat) : F)),
                                ("ovf", .field ((0 : Nat) : F))])
                        (by simpa only [Nat.mod_eq_of_lt hqb, hqb, ↓reduceIte] using
                              evalOk_u64_mul_w_call hp sc hto hq hb
                                (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
                        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                        (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) rfl)
                          (EvalOk.letVal
                            (bs := [("s_lo", .field ((a % 2 ^ 32 : Nat) : F)),
                                    ("s_hi", .field ((a / 2 ^ 32 : Nat) : F)),
                                    ("c", .field ((0 : Nat) : F))])
                            (by have ha' : a < 2 ^ 64 := ha
                                simpa only [hsum, Nat.mod_eq_of_lt ha', ha', ↓reduceIte] using
                                  evalOk_u64_add_c_call hp sc hto hqb hr
                                    (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
                            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                            (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) rfl)
                              (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.var rfl) rfl)
                                (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.var rfl) rfl)
                                  (EvalOk.tuple4 (EvalOk.var rfl) (EvalOk.var rfl)
                                    (EvalOk.var rfl) (EvalOk.var rfl))))))))))))))))).mono (by decide)

private theorem evalOk_div_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pDiv.body.map Nat.cast) s
      (.tuple [.field (((a / b) % 2 ^ 32 : Nat) : F), .field (((a / b) / 2 ^ 32 : Nat) : F)]) 57 := by
  simp only [pDiv, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("q_lo", .field (((a / b) % 2 ^ 32 : Nat) : F)),
            ("q_hi", .field (((a / b) / 2 ^ 32 : Nat) : F))])
    (EvalOk.call4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)
      (prepareCall_fn4 hp pU64DivMod (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_divmod_body hp sc hto ha hb s))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_mod_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pMod.body.map Nat.cast) s
      (.tuple [.field (((a % b) % 2 ^ 32 : Nat) : F), .field (((a % b) / 2 ^ 32 : Nat) : F)]) 57 := by
  simp only [pMod, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("r_lo", .field (((a % b) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field (((a % b) / 2 ^ 32 : Nat) : F))])
    (EvalOk.call4 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)
      (prepareCall_fn4 hp pU64DivMod (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_divmod_body hp sc hto ha hb s))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u8_bitops_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (_hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < 256) (hb : b < 256) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pU8Bitops.body.map Nat.cast) s
      (.tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
               .field ((a ^^^ b : Nat) : F)]) 5 := by
  simp only [pU8Bitops, MutExpr.map, List.map_cons, List.map_nil]
  exact (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha hb).mono (by decide)

private theorem evalOk_u32_bitops_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pU32Bitops.body.map Nat.cast) s
      (.tuple [.field ((a &&& b : Nat) : F), .field ((a ||| b : Nat) : F),
               .field ((a ^^^ b : Nat) : F)]) 15 := by
  let a0 := a % 256; let a1 := (a / 256) % 256
  let a2 := (a / 65536) % 256; let a3 := (a / 16777216) % 256
  let b0 := b % 256; let b1 := (b / 256) % 256
  let b2 := (b / 65536) % 256; let b3 := (b / 16777216) % 256
  have ha0 : a0 < 256 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 256 := Nat.mod_lt _ (by decide)
  have ha2 : a2 < 256 := Nat.mod_lt _ (by decide)
  have ha3 : a3 < 256 := Nat.mod_lt _ (by decide)
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
    dsimp [a0, a1, a2, a3]; unfold limbLimit at ha; omega
  have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
    dsimp [b0, b1, b2, b3]; unfold limbLimit at hb; omega
  have hAnd : ((a0 &&& b0 : Nat) : F) + ((256 : Nat) : F) * ((a1 &&& b1 : Nat) : F) +
      ((65536 : Nat) : F) * ((a2 &&& b2 : Nat) : F) +
      ((16777216 : Nat) : F) * ((a3 &&& b3 : Nat) : F) = ((a &&& b : Nat) : F) := by
    have h : a &&& b = (a0 &&& b0) + 256 * (a1 &&& b1) + 65536 * (a2 &&& b2) + 16777216 * (a3 &&& b3) := by
      rw [haRec, hbRec, land_limb_combine (w := 8) ha0 hb0,
          land_limb_combine (w := 8) ha1 hb1, land_limb_combine (w := 8) ha2 hb2]; ring
    rw [h]; push_cast; ring
  have hOr : ((a0 ||| b0 : Nat) : F) + ((256 : Nat) : F) * ((a1 ||| b1 : Nat) : F) +
      ((65536 : Nat) : F) * ((a2 ||| b2 : Nat) : F) +
      ((16777216 : Nat) : F) * ((a3 ||| b3 : Nat) : F) = ((a ||| b : Nat) : F) := by
    have h : a ||| b = (a0 ||| b0) + 256 * (a1 ||| b1) + 65536 * (a2 ||| b2) + 16777216 * (a3 ||| b3) := by
      rw [haRec, hbRec, lor_limb_combine (w := 8) ha0 hb0,
          lor_limb_combine (w := 8) ha1 hb1, lor_limb_combine (w := 8) ha2 hb2]; ring
    rw [h]; push_cast; ring
  have hXor : ((a0 ^^^ b0 : Nat) : F) + ((256 : Nat) : F) * ((a1 ^^^ b1 : Nat) : F) +
      ((65536 : Nat) : F) * ((a2 ^^^ b2 : Nat) : F) +
      ((16777216 : Nat) : F) * ((a3 ^^^ b3 : Nat) : F) = ((a ^^^ b : Nat) : F) := by
    have h : a ^^^ b = (a0 ^^^ b0) + 256 * (a1 ^^^ b1) + 65536 * (a2 ^^^ b2) + 16777216 * (a3 ^^^ b3) := by
      rw [haRec, hbRec, xor_limb_combine (w := 8) ha0 hb0,
          xor_limb_combine (w := 8) ha1 hb1, xor_limb_combine (w := 8) ha2 hb2]; ring
    rw [h]; push_cast; ring
  have hhint : primHintsWith toNat prog.enums "prim.u32_bitops"
      (.tuple [.field (a : F), .field (b : F)]) ty8 =
      .ok ⟨.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                   .field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty8, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty8,
      hto a (by unfold limbLimit castBound at *; omega),
      hto b (by unfold limbLimit castBound at *; omega),
      a0, a1, a2, a3, b0, b1, b2, b3, bind, Except.bind, pure, Except.pure]
  simp only [pU32Bitops, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("a0", .field (a0 : F)), ("a1", .field (a1 : F)),
            ("a2", .field (a2 : F)), ("a3", .field (a3 : F)),
            ("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using
          EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.letVal
      (bs := [("and0", .field ((a0 &&& b0 : Nat) : F)), ("or0", .field ((a0 ||| b0 : Nat) : F)),
              ("xor0", .field ((a0 ^^^ b0 : Nat) : F))])
      (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha0 hb0)
      (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
      (EvalOk.letVal
        (bs := [("and1", .field ((a1 &&& b1 : Nat) : F)), ("or1", .field ((a1 ||| b1 : Nat) : F)),
                ("xor1", .field ((a1 ^^^ b1 : Nat) : F))])
        (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha1 hb1)
        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
        (EvalOk.letVal
          (bs := [("and2", .field ((a2 &&& b2 : Nat) : F)), ("or2", .field ((a2 ||| b2 : Nat) : F)),
                  ("xor2", .field ((a2 ^^^ b2 : Nat) : F))])
          (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha2 hb2)
          (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
          (EvalOk.letVal
            (bs := [("and3", .field ((a3 &&& b3 : Nat) : F)), ("or3", .field ((a3 ||| b3 : Nat) : F)),
                    ("xor3", .field ((a3 ^^^ b3 : Nat) : F))])
            (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha3 hb3)
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.seq
              (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                (by rw [haRec]; push_cast; ring))
              (EvalOk.seq
                (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                  (by rw [hbRec]; push_cast; ring))
                (by rw [← hAnd, ← hOr, ← hXor]
                    exact EvalOk.tuple3
                      (EvalOk.byte4 rfl rfl rfl rfl)
                      (EvalOk.byte4 rfl rfl rfl rfl)
                      (EvalOk.byte4 rfl rfl rfl rfl))))))))).mono (by decide)

private theorem evalOk_land32_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pLand32.body.map Nat.cast) s (.field ((a &&& b : Nat) : F)) 16 := by
  simp only [pLand32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases ha0 : a = 0
  · subst ha0
    exact (EvalOk.match_arm0 (EvalOk.var rfl) rfl (by simpa using EvalOk.lit ((0 : Nat) : F))).mono (by decide)
  · have hneA : ((0 : Nat) : F) ≠ (a : F) := fun h =>
      ha0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
    by_cases hb0 : b = 0
    · subst hb0
      exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
        (EvalOk.match_arm0 (EvalOk.var rfl) rfl (by simpa using EvalOk.lit ((0 : Nat) : F)))).mono (by decide)
    · have hneB : ((0 : Nat) : F) ≠ (b : F) := fun h =>
        hb0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
      let a0 := a % 256; let a1 := (a / 256) % 256
      let a2 := (a / 65536) % 256; let a3 := (a / 16777216) % 256
      let b0 := b % 256; let b1 := (b / 256) % 256
      let b2 := (b / 65536) % 256; let b3 := (b / 16777216) % 256
      have ha0Lt : a0 < 256 := Nat.mod_lt _ (by decide)
      have ha1Lt : a1 < 256 := Nat.mod_lt _ (by decide)
      have ha2Lt : a2 < 256 := Nat.mod_lt _ (by decide)
      have ha3Lt : a3 < 256 := Nat.mod_lt _ (by decide)
      have hb0Lt : b0 < 256 := Nat.mod_lt _ (by decide)
      have hb1Lt : b1 < 256 := Nat.mod_lt _ (by decide)
      have hb2Lt : b2 < 256 := Nat.mod_lt _ (by decide)
      have hb3Lt : b3 < 256 := Nat.mod_lt _ (by decide)
      have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
        dsimp [a0, a1, a2, a3]; unfold limbLimit at ha; omega
      have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
        dsimp [b0, b1, b2, b3]; unfold limbLimit at hb; omega
      have hAnd : ((a0 &&& b0 : Nat) : F) + ((256 : Nat) : F) * ((a1 &&& b1 : Nat) : F) +
          ((65536 : Nat) : F) * ((a2 &&& b2 : Nat) : F) +
          ((16777216 : Nat) : F) * ((a3 &&& b3 : Nat) : F) = ((a &&& b : Nat) : F) := by
        have h : a &&& b = (a0 &&& b0) + 256 * (a1 &&& b1) + 65536 * (a2 &&& b2) + 16777216 * (a3 &&& b3) := by
          rw [haRec, hbRec, land_limb_combine (w := 8) ha0Lt hb0Lt,
              land_limb_combine (w := 8) ha1Lt hb1Lt, land_limb_combine (w := 8) ha2Lt hb2Lt]; ring
        rw [h]; push_cast; ring
      have hhint : primHintsWith toNat prog.enums "prim.u32_bitops"
          (.tuple [.field (a : F), .field (b : F)]) ty8 =
          .ok ⟨.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                       .field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
            by simp [ty8, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
        simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
          MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty8,
          hto a (by unfold limbLimit castBound at *; omega),
          hto b (by unfold limbLimit castBound at *; omega),
          a0, a1, a2, a3, b0, b1, b2, b3, bind, Except.bind, pure, Except.pure]
      refine (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
        (EvalOk.match_arm1_wild (EvalOk.var rfl) hneB
          (EvalOk.letVal
            (bs := [("a0", .field (a0 : F)), ("a1", .field (a1 : F)),
                    ("a2", .field (a2 : F)), ("a3", .field (a3 : F)),
                    ("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
                    ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
            (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                  EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.letVal (bs := [("r0", .field ((a0 &&& b0 : Nat) : F))])
              (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha0Lt hb0Lt)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.letVal (bs := [("r1", .field ((a1 &&& b1 : Nat) : F))])
                (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha1Lt hb1Lt)
                (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                (EvalOk.letVal (bs := [("r2", .field ((a2 &&& b2 : Nat) : F))])
                  (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha2Lt hb2Lt)
                  (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                  (EvalOk.letVal (bs := [("r3", .field ((a3 &&& b3 : Nat) : F))])
                    (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha3Lt hb3Lt)
                    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                    (EvalOk.seq
                      (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                        (by rw [haRec]; push_cast; ring))
                      (EvalOk.seq
                        (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                          (by rw [hbRec]; push_cast; ring))
                        (by rw [← hAnd]; exact EvalOk.byte4 rfl rfl rfl rfl)))))))))).mono (by decide)

private theorem evalOk_land32_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {ea eb : MutExpr F} {a b ka kb : Nat} (ha : a < limbLimit) (hb : b < limbLimit) {s : MutStore F}
    (hea : EvalOk prog (primHintsWith toNat prog.enums) natDec locals ea s (.field (a : F)) ka)
    (heb : EvalOk prog (primHintsWith toNat prog.enums) natDec locals eb s (.field (b : F)) kb) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals (.call "p_land32" [ea, eb]) s
      (.field ((a &&& b : Nat) : F)) (max (max ka kb) 16 + 1) :=
  EvalOk.call2 hea heb (prepareCall_fn2 hp pLand32 (by simp [primFunctions]) rfl _ _)
    (evalOk_land32_body hp sc hto ha hb s)

private theorem evalOk_lor32_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pLor32.body.map Nat.cast) s (.field ((a ||| b : Nat) : F)) 16 := by
  simp only [pLor32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases ha0 : a = 0
  · subst ha0
    exact (EvalOk.match_arm0 (EvalOk.var rfl) rfl (by simpa using EvalOk.var rfl)).mono (by decide)
  · have hneA : ((0 : Nat) : F) ≠ (a : F) := fun h =>
      ha0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
    by_cases hb0 : b = 0
    · subst hb0
      exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
        (EvalOk.match_arm0 (EvalOk.var rfl) rfl (by simpa using EvalOk.var rfl))).mono (by decide)
    · have hneB : ((0 : Nat) : F) ≠ (b : F) := fun h =>
        hb0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
      let a0 := a % 256; let a1 := (a / 256) % 256
      let a2 := (a / 65536) % 256; let a3 := (a / 16777216) % 256
      let b0 := b % 256; let b1 := (b / 256) % 256
      let b2 := (b / 65536) % 256; let b3 := (b / 16777216) % 256
      have ha0Lt : a0 < 256 := Nat.mod_lt _ (by decide)
      have ha1Lt : a1 < 256 := Nat.mod_lt _ (by decide)
      have ha2Lt : a2 < 256 := Nat.mod_lt _ (by decide)
      have ha3Lt : a3 < 256 := Nat.mod_lt _ (by decide)
      have hb0Lt : b0 < 256 := Nat.mod_lt _ (by decide)
      have hb1Lt : b1 < 256 := Nat.mod_lt _ (by decide)
      have hb2Lt : b2 < 256 := Nat.mod_lt _ (by decide)
      have hb3Lt : b3 < 256 := Nat.mod_lt _ (by decide)
      have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
        dsimp [a0, a1, a2, a3]; unfold limbLimit at ha; omega
      have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
        dsimp [b0, b1, b2, b3]; unfold limbLimit at hb; omega
      have hOr : ((a0 ||| b0 : Nat) : F) + ((256 : Nat) : F) * ((a1 ||| b1 : Nat) : F) +
          ((65536 : Nat) : F) * ((a2 ||| b2 : Nat) : F) +
          ((16777216 : Nat) : F) * ((a3 ||| b3 : Nat) : F) = ((a ||| b : Nat) : F) := by
        have h : a ||| b = (a0 ||| b0) + 256 * (a1 ||| b1) + 65536 * (a2 ||| b2) + 16777216 * (a3 ||| b3) := by
          rw [haRec, hbRec, lor_limb_combine (w := 8) ha0Lt hb0Lt,
              lor_limb_combine (w := 8) ha1Lt hb1Lt, lor_limb_combine (w := 8) ha2Lt hb2Lt]; ring
        rw [h]; push_cast; ring
      have hhint : primHintsWith toNat prog.enums "prim.u32_bitops"
          (.tuple [.field (a : F), .field (b : F)]) ty8 =
          .ok ⟨.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                       .field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
            by simp [ty8, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
        simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
          MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty8,
          hto a (by unfold limbLimit castBound at *; omega),
          hto b (by unfold limbLimit castBound at *; omega),
          a0, a1, a2, a3, b0, b1, b2, b3, bind, Except.bind, pure, Except.pure]
      refine (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
        (EvalOk.match_arm1_wild (EvalOk.var rfl) hneB
          (EvalOk.letVal
            (bs := [("a0", .field (a0 : F)), ("a1", .field (a1 : F)),
                    ("a2", .field (a2 : F)), ("a3", .field (a3 : F)),
                    ("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
                    ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
            (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                  EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.letVal (bs := [("r0", .field ((a0 ||| b0 : Nat) : F))])
              (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha0Lt hb0Lt)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.letVal (bs := [("r1", .field ((a1 ||| b1 : Nat) : F))])
                (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha1Lt hb1Lt)
                (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                (EvalOk.letVal (bs := [("r2", .field ((a2 ||| b2 : Nat) : F))])
                  (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha2Lt hb2Lt)
                  (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                  (EvalOk.letVal (bs := [("r3", .field ((a3 ||| b3 : Nat) : F))])
                    (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha3Lt hb3Lt)
                    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                    (EvalOk.seq
                      (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                        (by rw [haRec]; push_cast; ring))
                      (EvalOk.seq
                        (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                          (by rw [hbRec]; push_cast; ring))
                        (by rw [← hOr]; exact EvalOk.byte4 rfl rfl rfl rfl)))))))))).mono (by decide)

private theorem evalOk_lor32_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {ea eb : MutExpr F} {a b ka kb : Nat} (ha : a < limbLimit) (hb : b < limbLimit) {s : MutStore F}
    (hea : EvalOk prog (primHintsWith toNat prog.enums) natDec locals ea s (.field (a : F)) ka)
    (heb : EvalOk prog (primHintsWith toNat prog.enums) natDec locals eb s (.field (b : F)) kb) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals (.call "p_lor32" [ea, eb]) s
      (.field ((a ||| b : Nat) : F)) (max (max ka kb) 16 + 1) :=
  EvalOk.call2 hea heb (prepareCall_fn2 hp pLor32 (by simp [primFunctions]) rfl _ _)
    (evalOk_lor32_body hp sc hto ha hb s)

private theorem evalOk_xor32_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a", .field (a : F)), ("b", .field (b : F))]
      (pXor32.body.map Nat.cast) s (.field ((a ^^^ b : Nat) : F)) 16 := by
  simp only [pXor32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases ha0 : a = 0
  · subst ha0
    exact (EvalOk.match_arm0 (EvalOk.var rfl) rfl (by simpa using EvalOk.var rfl)).mono (by decide)
  · have hneA : ((0 : Nat) : F) ≠ (a : F) := fun h =>
      ha0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
    by_cases hb0 : b = 0
    · subst hb0
      exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
        (EvalOk.match_arm0 (EvalOk.var rfl) rfl (by simpa using EvalOk.var rfl))).mono (by decide)
    · have hneB : ((0 : Nat) : F) ≠ (b : F) := fun h =>
        hb0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
      let a0 := a % 256; let a1 := (a / 256) % 256
      let a2 := (a / 65536) % 256; let a3 := (a / 16777216) % 256
      let b0 := b % 256; let b1 := (b / 256) % 256
      let b2 := (b / 65536) % 256; let b3 := (b / 16777216) % 256
      have ha0Lt : a0 < 256 := Nat.mod_lt _ (by decide)
      have ha1Lt : a1 < 256 := Nat.mod_lt _ (by decide)
      have ha2Lt : a2 < 256 := Nat.mod_lt _ (by decide)
      have ha3Lt : a3 < 256 := Nat.mod_lt _ (by decide)
      have hb0Lt : b0 < 256 := Nat.mod_lt _ (by decide)
      have hb1Lt : b1 < 256 := Nat.mod_lt _ (by decide)
      have hb2Lt : b2 < 256 := Nat.mod_lt _ (by decide)
      have hb3Lt : b3 < 256 := Nat.mod_lt _ (by decide)
      have haRec : a = a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * a3)) := by
        dsimp [a0, a1, a2, a3]; unfold limbLimit at ha; omega
      have hbRec : b = b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3)) := by
        dsimp [b0, b1, b2, b3]; unfold limbLimit at hb; omega
      have hXor : ((a0 ^^^ b0 : Nat) : F) + ((256 : Nat) : F) * ((a1 ^^^ b1 : Nat) : F) +
          ((65536 : Nat) : F) * ((a2 ^^^ b2 : Nat) : F) +
          ((16777216 : Nat) : F) * ((a3 ^^^ b3 : Nat) : F) = ((a ^^^ b : Nat) : F) := by
        have h : a ^^^ b = (a0 ^^^ b0) + 256 * (a1 ^^^ b1) + 65536 * (a2 ^^^ b2) + 16777216 * (a3 ^^^ b3) := by
          rw [haRec, hbRec, xor_limb_combine (w := 8) ha0Lt hb0Lt,
              xor_limb_combine (w := 8) ha1Lt hb1Lt, xor_limb_combine (w := 8) ha2Lt hb2Lt]; ring
        rw [h]; push_cast; ring
      have hhint : primHintsWith toNat prog.enums "prim.u32_bitops"
          (.tuple [.field (a : F), .field (b : F)]) ty8 =
          .ok ⟨.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
                       .field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
            by simp [ty8, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
        simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
          MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty8,
          hto a (by unfold limbLimit castBound at *; omega),
          hto b (by unfold limbLimit castBound at *; omega),
          a0, a1, a2, a3, b0, b1, b2, b3, bind, Except.bind, pure, Except.pure]
      refine (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
        (EvalOk.match_arm1_wild (EvalOk.var rfl) hneB
          (EvalOk.letVal
            (bs := [("a0", .field (a0 : F)), ("a1", .field (a1 : F)),
                    ("a2", .field (a2 : F)), ("a3", .field (a3 : F)),
                    ("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
                    ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
            (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                  EvalOk.hint (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.letVal (bs := [("r0", .field ((a0 ^^^ b0 : Nat) : F))])
              (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha0Lt hb0Lt)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.letVal (bs := [("r1", .field ((a1 ^^^ b1 : Nat) : F))])
                (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha1Lt hb1Lt)
                (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                (EvalOk.letVal (bs := [("r2", .field ((a2 ^^^ b2 : Nat) : F))])
                  (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha2Lt hb2Lt)
                  (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                  (EvalOk.letVal (bs := [("r3", .field ((a3 ^^^ b3 : Nat) : F))])
                    (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) ha3Lt hb3Lt)
                    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                    (EvalOk.seq
                      (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                        (by rw [haRec]; push_cast; ring))
                      (EvalOk.seq
                        (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl)
                          (by rw [hbRec]; push_cast; ring))
                        (by rw [← hXor]; exact EvalOk.byte4 rfl rfl rfl rfl)))))))))).mono (by decide)

private theorem evalOk_xor32_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {ea eb : MutExpr F} {a b ka kb : Nat} (ha : a < limbLimit) (hb : b < limbLimit) {s : MutStore F}
    (hea : EvalOk prog (primHintsWith toNat prog.enums) natDec locals ea s (.field (a : F)) ka)
    (heb : EvalOk prog (primHintsWith toNat prog.enums) natDec locals eb s (.field (b : F)) kb) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals (.call "p_xor32" [ea, eb]) s
      (.field ((a ^^^ b : Nat) : F)) (max (max ka kb) 16 + 1) :=
  EvalOk.call2 hea heb (prepareCall_fn2 hp pXor32 (by simp [primFunctions]) rfl _ _)
    (evalOk_xor32_body hp sc hto ha hb s)

private theorem evalOk_land_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pLand.body.map Nat.cast) s
      (.tuple [.field (((a &&& b) % 2 ^ 32 : Nat) : F), .field (((a &&& b) / 2 ^ 32 : Nat) : F)]) 25 := by
  have hal : a % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hbl : b % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hah : a / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
  have hbh : b / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
  have hcomb : a &&& b = (a % 2 ^ 32 &&& b % 2 ^ 32) + 2 ^ 32 * (a / 2 ^ 32 &&& b / 2 ^ 32) := by
    have haR : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
    have hbR : b = b % 2 ^ 32 + 2 ^ 32 * (b / 2 ^ 32) := by omega
    conv_lhs => rw [haR, hbR]
    exact land_limb_combine (w := 32) hal hbl
  have hloLt : a % 2 ^ 32 &&& b % 2 ^ 32 < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hal
  have hresLo : (a &&& b) % 2 ^ 32 = a % 2 ^ 32 &&& b % 2 ^ 32 := by rw [hcomb]; omega
  have hresHi : (a &&& b) / 2 ^ 32 = a / 2 ^ 32 &&& b / 2 ^ 32 := by rw [hcomb]; omega
  simp only [pLand, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letBind (evalOk_land32_call hp sc hto hal hbl (EvalOk.var rfl) (EvalOk.var rfl))
    (EvalOk.letBind (v := .field (((a / 2 ^ 32 &&& b / 2 ^ 32) : Nat) : F)) (k1 := 20)
      (by
        by_cases hah0 : a / 2 ^ 32 = 0
        · exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hah0])
            (by rw [hah0]; simpa using EvalOk.lit ((0 : Nat) : F))).mono (by decide)
        · have hneA : ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) := fun h =>
            hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
          by_cases hbh0 : b / 2 ^ 32 = 0
          · exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
              (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hbh0])
                (by rw [hbh0]; simpa using EvalOk.lit ((0 : Nat) : F)))).mono (by decide)
          · have hneB : ((0 : Nat) : F) ≠ ((b / 2 ^ 32 : Nat) : F) := fun h =>
              hbh0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
              (EvalOk.match_arm1_wild (EvalOk.var rfl) hneB
                (evalOk_land32_call hp sc hto hah hbh (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide))
      (by rw [hresLo, hresHi]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)

private theorem evalOk_lor_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pLor.body.map Nat.cast) s
      (.tuple [.field (((a ||| b) % 2 ^ 32 : Nat) : F), .field (((a ||| b) / 2 ^ 32 : Nat) : F)]) 25 := by
  have hal : a % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hbl : b % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hah : a / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
  have hbh : b / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
  have hcomb : a ||| b = (a % 2 ^ 32 ||| b % 2 ^ 32) + 2 ^ 32 * (a / 2 ^ 32 ||| b / 2 ^ 32) := by
    have haR : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
    have hbR : b = b % 2 ^ 32 + 2 ^ 32 * (b / 2 ^ 32) := by omega
    conv_lhs => rw [haR, hbR]
    exact lor_limb_combine (w := 32) hal hbl
  have hloLt : a % 2 ^ 32 ||| b % 2 ^ 32 < 2 ^ 32 := Nat.or_lt_two_pow hal hbl
  have hresLo : (a ||| b) % 2 ^ 32 = a % 2 ^ 32 ||| b % 2 ^ 32 := by rw [hcomb]; omega
  have hresHi : (a ||| b) / 2 ^ 32 = a / 2 ^ 32 ||| b / 2 ^ 32 := by rw [hcomb]; omega
  simp only [pLor, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letBind (evalOk_lor32_call hp sc hto hal hbl (EvalOk.var rfl) (EvalOk.var rfl))
    (EvalOk.letBind (v := .field (((a / 2 ^ 32 ||| b / 2 ^ 32) : Nat) : F)) (k1 := 20)
      (by
        by_cases hah0 : a / 2 ^ 32 = 0
        · exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hah0])
            (by rw [hah0]; simpa using EvalOk.var rfl)).mono (by decide)
        · have hneA : ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) := fun h =>
            hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
          by_cases hbh0 : b / 2 ^ 32 = 0
          · exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
              (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hbh0])
                (by rw [hbh0]; simpa using EvalOk.var rfl))).mono (by decide)
          · have hneB : ((0 : Nat) : F) ≠ ((b / 2 ^ 32 : Nat) : F) := fun h =>
              hbh0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
              (EvalOk.match_arm1_wild (EvalOk.var rfl) hneB
                (evalOk_lor32_call hp sc hto hah hbh (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide))
      (by rw [hresLo, hresHi]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)

private theorem evalOk_xor_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pXor.body.map Nat.cast) s
      (.tuple [.field (((a ^^^ b) % 2 ^ 32 : Nat) : F), .field (((a ^^^ b) / 2 ^ 32 : Nat) : F)]) 25 := by
  have hal : a % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hbl : b % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hah : a / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
  have hbh : b / 2 ^ 32 < limbLimit := by unfold natLimit limbLimit at *; omega
  have hcomb : a ^^^ b = (a % 2 ^ 32 ^^^ b % 2 ^ 32) + 2 ^ 32 * (a / 2 ^ 32 ^^^ b / 2 ^ 32) := by
    have haR : a = a % 2 ^ 32 + 2 ^ 32 * (a / 2 ^ 32) := by omega
    have hbR : b = b % 2 ^ 32 + 2 ^ 32 * (b / 2 ^ 32) := by omega
    conv_lhs => rw [haR, hbR]
    exact xor_limb_combine (w := 32) hal hbl
  have hloLt : a % 2 ^ 32 ^^^ b % 2 ^ 32 < 2 ^ 32 := Nat.xor_lt_two_pow hal hbl
  have hresLo : (a ^^^ b) % 2 ^ 32 = a % 2 ^ 32 ^^^ b % 2 ^ 32 := by rw [hcomb]; omega
  have hresHi : (a ^^^ b) / 2 ^ 32 = a / 2 ^ 32 ^^^ b / 2 ^ 32 := by rw [hcomb]; omega
  simp only [pXor, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letBind (evalOk_xor32_call hp sc hto hal hbl (EvalOk.var rfl) (EvalOk.var rfl))
    (EvalOk.letBind (v := .field (((a / 2 ^ 32 ^^^ b / 2 ^ 32) : Nat) : F)) (k1 := 20)
      (by
        by_cases hah0 : a / 2 ^ 32 = 0
        · exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hah0])
            (by rw [hah0]; simpa using EvalOk.var rfl)).mono (by decide)
        · have hneA : ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) := fun h =>
            hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
          by_cases hbh0 : b / 2 ^ 32 = 0
          · exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
              (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hbh0])
                (by rw [hbh0]; simpa using EvalOk.var rfl))).mono (by decide)
          · have hneB : ((0 : Nat) : F) ≠ ((b / 2 ^ 32 : Nat) : F) := fun h =>
              hbh0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneA
              (EvalOk.match_arm1_wild (EvalOk.var rfl) hneB
                (evalOk_xor32_call hp sc hto hah hbh (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide))
      (by rw [hresLo, hresHi]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))).mono (by decide)

private theorem evalOk_u64_pow2_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {k : Nat} (hk : k < 64) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec [("k", .field (k : F))]
      (pU64Pow2.body.map Nat.cast) s
      (.tuple [.field (((2 ^ k) % 2 ^ 32 : Nat) : F), .field (((2 ^ k) / 2 ^ 32 : Nat) : F)]) 9 := by
  simp only [pU64Pow2, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hlt : k < 32
  · have hhint : primHintsWith toNat prog.enums "prim.u64_pow2" (.field (k : F)) .field =
        .ok ⟨.field ((0 : Nat) : F),
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type,
        hto k (by unfold castBound; omega), hlt, bind, Except.bind, pure, Except.pure]
    have hpowLt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlt
    refine (EvalOk.letBind
      (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
      (EvalOk.match_arm0 (EvalOk.var rfl) rfl
        (by rw [Nat.mod_eq_of_lt hpowLt, Nat.div_eq_of_lt hpowLt]
            exact EvalOk.tuple2 (EvalOk.pow2_u32 hp sc (EvalOk.var rfl) hlt) (EvalOk.lit _)))).mono (by decide)
  · have hsubLt : k - 32 < 32 := by omega
    have hhint : primHintsWith toNat prog.enums "prim.u64_pow2" (.field (k : F)) .field =
        .ok ⟨.field ((1 : Nat) : F),
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type,
        hto k (by unfold castBound; omega), hlt, bind, Except.bind, pure, Except.pure]
    have hsubF : (k : F) - ((32 : Nat) : F) = ((k - 32 : Nat) : F) := by
      have h1 : ((k - 32 : Nat) : F) + ((32 : Nat) : F) = (k : F) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      linear_combination -h1
    have hpowEq : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hmod0 : (2 ^ k) % 2 ^ 32 = 0 := by rw [hpowEq, Nat.mul_mod_right]
    have hdiv : (2 ^ k) / 2 ^ 32 = 2 ^ (k - 32) := by
      rw [hpowEq, Nat.mul_div_right _ (by decide)]
    refine (EvalOk.letBind
      (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
      (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
        (by rw [hmod0, hdiv]
            exact EvalOk.tuple2 (EvalOk.lit _)
              (EvalOk.pow2_u32 hp sc
                (by rw [← hsubF]; exact EvalOk.sub (EvalOk.var rfl) (EvalOk.lit _)) hsubLt)))).mono (by decide)

private theorem evalOk_u64_shr_k_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a k : Nat} (ha : a < natLimit) (hk : k < 64) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("k", .field (k : F))]
      (pU64ShrK.body.map Nat.cast) s
      (.tuple [.field (((a / 2 ^ k) % 2 ^ 32 : Nat) : F),
               .field (((a / 2 ^ k) / 2 ^ 32 : Nat) : F)]) 26 := by
  let al := a % 2 ^ 32; let ah := a / 2 ^ 32
  have hal : al < limbLimit := Nat.mod_lt _ (by decide)
  have hah : ah < limbLimit := by dsimp [ah]; unfold natLimit limbLimit at *; omega
  simp only [pU64ShrK, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hk0 : k = 0
  · subst hk0
    exact (EvalOk.match_arm0 (EvalOk.var rfl) rfl
      (by simpa using EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)
  · have hne0 : ((0 : Nat) : F) ≠ (k : F) := fun h =>
      hk0 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
    by_cases hk16 : k = 16
    · subst hk16
      by_cases hah0 : ah = 0
      · have hloEq : (a / 2 ^ 16) % 2 ^ 32 = al / 65536 := by
          dsimp [al, ah] at hah0 ⊢; omega
        have hhiEq : (a / 2 ^ 16) / 2 ^ 32 = 0 := by
          dsimp [ah] at hah0; omega
        exact (EvalOk.match_arm1_lit (EvalOk.var rfl) hne0 rfl
          (EvalOk.letVal (bs := [("q0", .field ((al / 65536 : Nat) : F))])
            (evalOk_split16_call hp hto hal (EvalOk.var rfl))
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.match_arm0 (EvalOk.var rfl) (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
              (by rw [hloEq, hhiEq]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _))))).mono (by decide)
      · have hneAh : ((0 : Nat) : F) ≠ (ah : F) := fun h =>
          hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
        have hloEq : ((al / 65536 : Nat) : F) + ((65536 : Nat) : F) * ((ah % 65536 : Nat) : F) =
            (((a / 2 ^ 16) % 2 ^ 32 : Nat) : F) := by
          have : al / 65536 + 65536 * (ah % 65536) = (a / 2 ^ 16) % 2 ^ 32 := by
            dsimp [al, ah]; unfold natLimit at ha; omega
          rw [← this]; push_cast; ring
        have hhiEq : (a / 2 ^ 16) / 2 ^ 32 = ah / 65536 := by
          dsimp [ah]; unfold natLimit at ha; omega
        exact (EvalOk.match_arm1_lit (EvalOk.var rfl) hne0 rfl
          (EvalOk.letVal (bs := [("q0", .field ((al / 65536 : Nat) : F))])
            (evalOk_split16_call hp hto hal (EvalOk.var rfl))
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.match_arm1_wild (EvalOk.var rfl) hneAh
              (EvalOk.letVal
                (bs := [("r1", .field ((ah % 65536 : Nat) : F)), ("q1", .field ((ah / 65536 : Nat) : F))])
                (evalOk_split16_call hp hto hah (EvalOk.var rfl))
                (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                (by rw [← hloEq, hhiEq]
                    exact EvalOk.tuple2
                      (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl)))
                      (EvalOk.var rfl)))))).mono (by decide)
    · have hne16 : ((16 : Nat) : F) ≠ (k : F) := fun h =>
        hk16 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
      by_cases hk32 : k = 32
      · subst hk32
        have hloEq : (a / 2 ^ 32) % 2 ^ 32 = ah := by
          dsimp [ah]; exact Nat.mod_eq_of_lt hah
        have hhiEq : (a / 2 ^ 32) / 2 ^ 32 = 0 := by
          exact Nat.div_eq_of_lt hah
        exact (EvalOk.match_arm2_lit (EvalOk.var rfl) hne0 hne16 rfl
          (by rw [hloEq, hhiEq]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
      · have hne32 : ((32 : Nat) : F) ≠ (k : F) := fun h =>
          hk32 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
        by_cases hlt32 : k < 32
        · let p := 2 ^ k
          let pc := 2 ^ (32 - k)
          let q0 := al / p; let r0 := al % p
          let q1 := ah / p; let r1 := ah % p
          have hpPos : 0 < p := Nat.pow_pos (by decide)
          have hpLt : p < limbLimit := Nat.pow_lt_pow_right (by decide) hlt32
          have hsubLt : 32 - k < 32 := by omega
          have hr0Lt : r0 < p := Nat.mod_lt _ hpPos
          have hq0Lt : q0 < limbLimit := lt_of_le_of_lt (Nat.div_le_self _ _) hal
          have hr1Lt : r1 < p := Nat.mod_lt _ hpPos
          have hq1Lt : q1 < limbLimit := lt_of_le_of_lt (Nat.div_le_self _ _) hah
          have halEq : al = r0 + q0 * p := by
            dsimp [r0, q0]; have := Nat.div_add_mod al p; rw [Nat.mul_comm] at this; omega
          have hahEq : ah = r1 + q1 * p := by
            dsimp [r1, q1]; have := Nat.div_add_mod ah p; rw [Nat.mul_comm] at this; omega
          have hhint : primHintsWith toNat prog.enums "prim.u64_shr_k"
              (.tuple [.field (al : F), .field (ah : F), .field (k : F)]) ty5 =
              .ok ⟨.tuple [.field ((0 : Nat) : F), .field (q0 : F), .field (r0 : F),
                           .field (q1 : F), .field (r1 : F)],
                by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
            have h1 := hto al (by unfold limbLimit castBound at *; omega)
            have h2 := hto ah (by unfold limbLimit castBound at *; omega)
            have h3 := hto k (by unfold castBound; omega)
            simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
              MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty5,
              h1, h2, h3, hlt32, p, q0, r0, q1, r1, bind, Except.bind, pure, Except.pure]
          have hsubF : ((32 : Nat) : F) - (k : F) = ((32 - k : Nat) : F) := by
            have h1 : ((32 - k : Nat) : F) + (k : F) = ((32 : Nat) : F) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
            linear_combination -h1
          have hpcP : pc * p = 2 ^ 32 := by
            dsimp [pc, p]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hq0Pc : q0 < pc := by
            dsimp [q0]; rw [Nat.div_lt_iff_lt_mul hpPos, hpcP]; exact hal
          have hcombLt : q0 + r1 * pc < 2 ^ 32 := by
            have h1 : r1 + 1 ≤ p := hr1Lt
            have h2 : (r1 + 1) * pc ≤ p * pc := Nat.mul_le_mul_right pc h1
            have h3 : p * pc = 2 ^ 32 := by rw [Nat.mul_comm]; exact hpcP
            have h4 : r1 * pc + pc ≤ 2 ^ 32 := by
              calc r1 * pc + pc = (r1 + 1) * pc := by ring
              _ ≤ 2 ^ 32 := by omega
            omega
          have haDiv : a / p = (q0 + r1 * pc) + 2 ^ 32 * q1 := by
            have haR : a = al + 2 ^ 32 * ah := by dsimp [al, ah]; omega
            have hbig : a = r0 + p * (q0 + r1 * pc + 2 ^ 32 * q1) := by
              calc a = (r0 + q0 * p) + 2 ^ 32 * (r1 + q1 * p) := by rw [haR, halEq, hahEq]
              _ = r0 + q0 * p + r1 * (pc * p) + 2 ^ 32 * q1 * p := by rw [hpcP]; ring
              _ = r0 + p * (q0 + r1 * pc + 2 ^ 32 * q1) := by ring
            rw [hbig, Nat.add_mul_div_left _ _ hpPos, Nat.div_eq_of_lt hr0Lt, Nat.zero_add]
          refine (EvalOk.match_arm3_wild (EvalOk.var rfl) hne0 hne16 hne32
            (EvalOk.letVal
              (bs := [("hi_half", .field ((0 : Nat) : F)), ("q0", .field (q0 : F)),
                      ("r0", .field (r0 : F)), ("q1", .field (q1 : F)), ("r1", .field (r1 : F))])
              (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                    EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.match_arm0 (EvalOk.var rfl) rfl
                (EvalOk.letBind (EvalOk.pow2_u32 hp sc (EvalOk.var rfl) hlt32)
                  (EvalOk.divpow_check hp hto rfl rfl rfl rfl hr0Lt hpLt hq0Lt halEq (kb := 17) ?_))))).mono (by decide)
          by_cases hah0 : ah = 0
          · have hr10 : r1 = 0 := by dsimp [r1]; rw [hah0]; simp
            have hq10 : q1 = 0 := by dsimp [q1]; rw [hah0]; simp
            have hq032 : q0 < 2 ^ 32 := hq0Lt
            have hloEq : (a / 2 ^ k) % 2 ^ 32 = q0 := by
              change (a / p) % 2 ^ 32 = q0
              rw [haDiv, hr10, hq10, Nat.zero_mul, Nat.mul_zero, Nat.add_zero,
                  Nat.mod_eq_of_lt hq032]
            have hhiEq : (a / 2 ^ k) / 2 ^ 32 = 0 := by
              change (a / p) / 2 ^ 32 = 0
              rw [haDiv, hr10, hq10, Nat.zero_mul, Nat.mul_zero, Nat.add_zero,
                  Nat.div_eq_of_lt hq032]
            exact (EvalOk.match_arm0 (EvalOk.var rfl) (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
              (by rw [hloEq, hhiEq]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
          · have hneAh : ((0 : Nat) : F) ≠ (ah : F) := fun h =>
              hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            have hloEq : (q0 : F) + (r1 : F) * (pc : F) = (((a / 2 ^ k) % 2 ^ 32 : Nat) : F) := by
              have : (a / p) % 2 ^ 32 = q0 + r1 * pc := by
                rw [haDiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcombLt]
              change (q0 : F) + (r1 : F) * (pc : F) = (((a / p) % 2 ^ 32 : Nat) : F)
              rw [this]; push_cast; ring
            have hhiEq : (a / 2 ^ k) / 2 ^ 32 = q1 := by
              change (a / p) / 2 ^ 32 = q1
              rw [haDiv, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hcombLt, Nat.zero_add]
            exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneAh
              (EvalOk.letBind
                (EvalOk.pow2_u32 hp sc (by rw [← hsubF]; exact EvalOk.sub (EvalOk.lit _) (EvalOk.var rfl)) hsubLt)
                (EvalOk.divpow_check hp hto rfl rfl rfl rfl hr1Lt hpLt hq1Lt hahEq
                  (by rw [← hloEq, hhiEq]
                      exact EvalOk.tuple2
                        (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                        (EvalOk.var rfl))))).mono (by decide)
        · let m := k - 32
          have hmLt : m < 32 := by dsimp [m]; omega
          have hmMod : (k - 32) % 32 = m := Nat.mod_eq_of_lt hmLt
          let p := 2 ^ m
          let q1 := ah / p; let r1 := ah % p
          have hpPos : 0 < p := Nat.pow_pos (by decide)
          have hpLt : p < limbLimit := Nat.pow_lt_pow_right (by decide) hmLt
          have hr1Lt : r1 < p := Nat.mod_lt _ hpPos
          have hq1Lt : q1 < limbLimit := lt_of_le_of_lt (Nat.div_le_self _ _) hah
          have hahEq : ah = r1 + q1 * p := by
            dsimp [r1, q1]; have := Nat.div_add_mod ah p; rw [Nat.mul_comm] at this; omega
          have hpowK : 2 ^ k = 2 ^ 32 * p := by
            change 2 ^ k = 2 ^ 32 * 2 ^ (k - 32); rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hhint : primHintsWith toNat prog.enums "prim.u64_shr_k"
              (.tuple [.field (al : F), .field (ah : F), .field (k : F)]) ty5 =
              .ok ⟨.tuple [.field ((1 : Nat) : F), .field ((0 : Nat) : F), .field ((0 : Nat) : F),
                           .field (q1 : F), .field (r1 : F)],
                by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
            have h2 := hto ah (by unfold limbLimit castBound at *; omega)
            have h3 := hto k (by unfold castBound; omega)
            simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
              MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty5,
              h2, h3, hlt32, hmMod, p, q1, r1, bind, Except.bind, pure, Except.pure]
          have hsubF : (k : F) - ((32 : Nat) : F) = (m : F) := by
            have h1 : (m : F) + ((32 : Nat) : F) = (k : F) := by
              rw [← Nat.cast_add]; dsimp [m]; rw [Nat.sub_add_cancel (by omega)]
            linear_combination -h1
          have haDiv : a / 2 ^ k = q1 := by
            have haR : a = al + 2 ^ 32 * ah := by dsimp [al, ah]; omega
            have hremLt : al + 2 ^ 32 * r1 < 2 ^ 32 * p := by
              have h1 : r1 + 1 ≤ p := hr1Lt
              have h2 : 2 ^ 32 * (r1 + 1) ≤ 2 ^ 32 * p := Nat.mul_le_mul_left _ h1
              unfold limbLimit at hal; omega
            have hbig : a = (al + 2 ^ 32 * r1) + (2 ^ 32 * p) * q1 := by
              rw [haR, hahEq]; ring
            rw [hpowK, hbig, Nat.add_mul_div_left _ _ (Nat.mul_pos (by decide) hpPos),
                Nat.div_eq_of_lt hremLt, Nat.zero_add]
          refine (EvalOk.match_arm3_wild (EvalOk.var rfl) hne0 hne16 hne32
            (EvalOk.letVal
              (bs := [("hi_half", .field ((1 : Nat) : F)), ("q0", .field ((0 : Nat) : F)),
                      ("r0", .field ((0 : Nat) : F)), ("q1", .field (q1 : F)), ("r1", .field (r1 : F))])
              (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                    EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
                (EvalOk.letBind
                  (EvalOk.pow2_u32 hp sc (by rw [← hsubF]; exact EvalOk.sub (EvalOk.var rfl) (EvalOk.lit _)) hmLt)
                  (k2 := 16) ?_)))).mono (by decide)
          by_cases hah0 : ah = 0
          · have hq10 : q1 = 0 := by dsimp [q1]; rw [hah0]; simp
            exact (EvalOk.match_arm0 (EvalOk.var rfl) (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
              (by rw [haDiv, hq10]; exact EvalOk.tuple2 (EvalOk.lit _) (EvalOk.lit _))).mono (by decide)
          · have hneAh : ((0 : Nat) : F) ≠ (ah : F) := fun h =>
              hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            have hq132 : q1 < 2 ^ 32 := hq1Lt
            exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneAh
              (EvalOk.divpow_check hp hto rfl rfl rfl rfl hr1Lt hpLt hq1Lt hahEq
                (by rw [haDiv, Nat.mod_eq_of_lt hq132, Nat.div_eq_of_lt hq132]
                    exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _)))).mono (by decide)

private theorem evalOk_u64_shr_k_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 : MutExpr F} {a k k1 k2 k3 : Nat}
    (ha : a < natLimit) (hk : k < 64) {s : MutStore F}
    (h1 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e3 s (.field (k : F)) k3) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_u64_shr_k" [e1, e2, e3]) s
      (.tuple [.field (((a / 2 ^ k) % 2 ^ 32 : Nat) : F),
               .field (((a / 2 ^ k) / 2 ^ 32 : Nat) : F)])
      (max (max k1 (max k2 k3)) 26 + 1) :=
  EvalOk.call3 h1 h2 h3 (prepareCall_fn3 hp pU64ShrK (by simp [primFunctions]) rfl _ _ _)
    (evalOk_u64_shr_k_body hp sc hto ha hk s)

set_option maxHeartbeats 600000 in
private theorem evalOk_u64_shl_k_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a k : Nat} (ha : a < natLimit) (hk : k < 64) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("k", .field (k : F))]
      (pU64ShlK.body.map Nat.cast) s
      (.tuple [.field ((((a * 2 ^ k) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
               .field ((if a * 2 ^ k < 2 ^ 64 then 0 else 1 : Nat) : F)]) 28 := by
  let al := a % 2 ^ 32; let ah := a / 2 ^ 32
  have hal : al < limbLimit := Nat.mod_lt _ (by decide)
  have hah : ah < limbLimit := by dsimp [ah]; unfold natLimit limbLimit at *; omega
  simp only [pU64ShlK, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hk0 : k = 0
  · subst hk0
    have ha64 : a < 2 ^ 64 := ha
    exact (EvalOk.match_arm0 (EvalOk.var rfl) rfl
      (by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt ha64]
          simp only [ha64, ↓reduceIte]
          exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
  · have hne0 : ((0 : Nat) : F) ≠ (k : F) := fun h =>
      hk0 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
    by_cases hk16 : k = 16
    · subst hk16
      have hrloEq : ((al % 65536 : Nat) : F) * ((65536 : Nat) : F) =
          ((((a * 2 ^ 16) % 2 ^ 64) % 2 ^ 32 : Nat) : F) := by
        have : (al % 65536) * 65536 = ((a * 2 ^ 16) % 2 ^ 64) % 2 ^ 32 := by
          dsimp [al]; unfold natLimit at ha; omega
        rw [← this]; push_cast; ring
      by_cases hah0 : ah = 0
      · have hovf0 : a * 2 ^ 16 < 2 ^ 64 := by dsimp [ah] at hah0; omega
        have hrhiEq : ((a * 2 ^ 16) % 2 ^ 64) / 2 ^ 32 = al / 65536 := by
          dsimp [al, ah] at hah0 ⊢; omega
        exact (EvalOk.match_arm1_lit (EvalOk.var rfl) hne0 rfl
          (EvalOk.letVal
            (bs := [("lo_keep", .field ((al % 65536 : Nat) : F)),
                    ("lo_carry", .field ((al / 65536 : Nat) : F))])
            (evalOk_split16_call hp hto hal (EvalOk.var rfl))
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.letBind (v := .field ((((a * 2 ^ 16) % 2 ^ 64) % 2 ^ 32 : Nat) : F))
              (by rw [← hrloEq]; exact EvalOk.mul (EvalOk.var rfl) (EvalOk.lit _))
              (EvalOk.match_arm0 (EvalOk.var rfl) (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
                (by rw [hrhiEq, ite_eq_left_iff.mpr (fun hc => absurd hovf0 hc)]
                    exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _)))))).mono (by decide)
      · have hneAh : ((0 : Nat) : F) ≠ (ah : F) := fun h =>
          hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
        have hrhiEq : ((al / 65536 : Nat) : F) + ((ah % 65536 : Nat) : F) * ((65536 : Nat) : F) =
            ((((a * 2 ^ 16) % 2 ^ 64) / 2 ^ 32 : Nat) : F) := by
          have : al / 65536 + (ah % 65536) * 65536 = ((a * 2 ^ 16) % 2 ^ 64) / 2 ^ 32 := by
            dsimp [al, ah]; unfold natLimit at ha; omega
          rw [← this]; push_cast; ring
        refine (EvalOk.match_arm1_lit (EvalOk.var rfl) hne0 rfl
          (EvalOk.letVal
            (bs := [("lo_keep", .field ((al % 65536 : Nat) : F)),
                    ("lo_carry", .field ((al / 65536 : Nat) : F))])
            (evalOk_split16_call hp hto hal (EvalOk.var rfl))
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.letBind (v := .field ((((a * 2 ^ 16) % 2 ^ 64) % 2 ^ 32 : Nat) : F))
              (by rw [← hrloEq]; exact EvalOk.mul (EvalOk.var rfl) (EvalOk.lit _))
              (EvalOk.match_arm1_wild (EvalOk.var rfl) hneAh
                (EvalOk.letVal
                  (bs := [("hi_keep", .field ((ah % 65536 : Nat) : F)),
                          ("hi_ovf", .field ((ah / 65536 : Nat) : F))])
                  (evalOk_split16_call hp hto hah (EvalOk.var rfl))
                  (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                  (EvalOk.letBind (v := .field ((((a * 2 ^ 16) % 2 ^ 64) / 2 ^ 32 : Nat) : F))
                    (by rw [← hrhiEq]
                        exact EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.var rfl) (EvalOk.lit _)))
                    (k2 := 3) ?_)))))).mono (by decide)
        by_cases hovf : ah / 65536 = 0
        · have hlt64 : a * 2 ^ 16 < 2 ^ 64 := by dsimp [ah] at hovf; omega
          exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hovf])
            (by rw [ite_eq_left_iff.mpr (fun hc => absurd hlt64 hc)]
                exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
        · have hge64 : ¬(a * 2 ^ 16 < 2 ^ 64) := by dsimp [ah] at hovf; omega
          have hneOvf : ((0 : Nat) : F) ≠ ((ah / 65536 : Nat) : F) := fun h =>
            hovf (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
          exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneOvf
            (by rw [ite_eq_right_iff.mpr (fun hc => absurd hc hge64)]
                exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
    · have hne16 : ((16 : Nat) : F) ≠ (k : F) := fun h =>
        hk16 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
      by_cases hk32 : k = 32
      · subst hk32
        have hlo0 : ((a * 2 ^ 32) % 2 ^ 64) % 2 ^ 32 = 0 := by unfold natLimit at ha; omega
        have hhiEq : ((a * 2 ^ 32) % 2 ^ 64) / 2 ^ 32 = al := by dsimp [al]; unfold natLimit at ha; omega
        by_cases hah0 : ah = 0
        · have hlt64 : a * 2 ^ 32 < 2 ^ 64 := by dsimp [ah] at hah0; omega
          exact (EvalOk.match_arm2_lit (EvalOk.var rfl) hne0 hne16 rfl
            (EvalOk.match_arm0 (EvalOk.var rfl) (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
              (by rw [hlo0, hhiEq, ite_eq_left_iff.mpr (fun hc => absurd hlt64 hc)]
                  exact EvalOk.tuple3 (EvalOk.lit _) (EvalOk.var rfl) (EvalOk.lit _)))).mono (by decide)
        · have hge64 : ¬(a * 2 ^ 32 < 2 ^ 64) := by dsimp [ah] at hah0; omega
          have hneAh : ((0 : Nat) : F) ≠ (ah : F) := fun h =>
            hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
          exact (EvalOk.match_arm2_lit (EvalOk.var rfl) hne0 hne16 rfl
            (EvalOk.match_arm1_wild (EvalOk.var rfl) hneAh
              (by rw [hlo0, hhiEq, ite_eq_right_iff.mpr (fun hc => absurd hc hge64)]
                  exact EvalOk.tuple3 (EvalOk.lit _) (EvalOk.var rfl) (EvalOk.lit _)))).mono (by decide)
      · have hne32 : ((32 : Nat) : F) ≠ (k : F) := fun h =>
          hk32 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
        by_cases hlt32 : k < 32
        · let p := 2 ^ k
          let pc := 2 ^ (32 - k)
          let lo_keep := al % pc; let lo_carry := al / pc
          let hi_keep := ah % pc; let hi_ovf := ah / pc
          have hsubLt : 32 - k < 32 := by omega
          have hpcPos : 0 < pc := Nat.pow_pos (by decide)
          have hpcLt : pc < limbLimit := Nat.pow_lt_pow_right (by decide) hsubLt
          have hloKLt : lo_keep < pc := Nat.mod_lt _ hpcPos
          have hloCLt : lo_carry < limbLimit := lt_of_le_of_lt (Nat.div_le_self _ _) hal
          have hhiKLt : hi_keep < pc := Nat.mod_lt _ hpcPos
          have hhiOLt : hi_ovf < limbLimit := lt_of_le_of_lt (Nat.div_le_self _ _) hah
          have halEq : al = lo_keep + lo_carry * pc := by
            dsimp [lo_keep, lo_carry]; have := Nat.div_add_mod al pc; rw [Nat.mul_comm] at this; omega
          have hahEq : ah = hi_keep + hi_ovf * pc := by
            dsimp [hi_keep, hi_ovf]; have := Nat.div_add_mod ah pc; rw [Nat.mul_comm] at this; omega
          have hpcP : pc * p = 2 ^ 32 := by
            dsimp [pc, p]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hloCP : lo_carry < p := by
            dsimp [lo_carry]; rw [Nat.div_lt_iff_lt_mul hpcPos, Nat.mul_comm, hpcP]; exact hal
          have hrloLt : lo_keep * p < 2 ^ 32 := by
            calc lo_keep * p < pc * p := Nat.mul_lt_mul_of_pos_right hloKLt (Nat.pow_pos (by decide))
            _ = 2 ^ 32 := hpcP
          have hrhiLt : lo_carry + hi_keep * p < 2 ^ 32 := by
            have h1 : (hi_keep + 1) * p ≤ pc * p := Nat.mul_le_mul_right p hhiKLt
            have h2 : hi_keep * p + p ≤ 2 ^ 32 := by
              calc hi_keep * p + p = (hi_keep + 1) * p := by ring
              _ ≤ 2 ^ 32 := by omega
            omega
          have hshlEq : a * p = (lo_keep * p + 2 ^ 32 * (lo_carry + hi_keep * p)) + 2 ^ 64 * hi_ovf := by
            have haR : a = al + 2 ^ 32 * ah := by dsimp [al, ah]; omega
            calc a * p = ((lo_keep + lo_carry * pc) + 2 ^ 32 * (hi_keep + hi_ovf * pc)) * p := by
                  rw [haR, halEq, hahEq]
            _ = lo_keep * p + lo_carry * (pc * p) + 2 ^ 32 * (hi_keep * p) + 2 ^ 32 * hi_ovf * (pc * p) := by ring
            _ = (lo_keep * p + 2 ^ 32 * (lo_carry + hi_keep * p)) + 2 ^ 64 * hi_ovf := by rw [hpcP]; ring
          have hcombLt : lo_keep * p + 2 ^ 32 * (lo_carry + hi_keep * p) < 2 ^ 64 := by omega
          have hmod64 : (a * 2 ^ k) % 2 ^ 64 = lo_keep * p + 2 ^ 32 * (lo_carry + hi_keep * p) := by
            change (a * p) % 2 ^ 64 = _
            rw [hshlEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcombLt]
          have hrloNat : ((a * 2 ^ k) % 2 ^ 64) % 2 ^ 32 = lo_keep * p := by rw [hmod64]; omega
          have hrhiNat : ((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 = lo_carry + hi_keep * p := by rw [hmod64]; omega
          have hhint : primHintsWith toNat prog.enums "prim.u64_shl_k"
              (.tuple [.field (al : F), .field (ah : F), .field (k : F)]) ty5 =
              .ok ⟨.tuple [.field ((0 : Nat) : F), .field (lo_keep : F), .field (lo_carry : F),
                           .field (hi_keep : F), .field (hi_ovf : F)],
                by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
            have h1 := hto al (by unfold limbLimit castBound at *; omega)
            have h2 := hto ah (by unfold limbLimit castBound at *; omega)
            have h3 := hto k (by unfold castBound; omega)
            have hkBeq : (k == 0) = false := beq_false_of_ne hk0
            simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
              MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty5,
              h1, h2, h3, hlt32, hkBeq, pc, lo_keep, lo_carry, hi_keep, hi_ovf,
              bind, Except.bind, pure, Except.pure]
          have hsubF : ((32 : Nat) : F) - (k : F) = ((32 - k : Nat) : F) := by
            have h1 : ((32 - k : Nat) : F) + (k : F) = ((32 : Nat) : F) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
            linear_combination -h1
          refine (EvalOk.match_arm3_wild (EvalOk.var rfl) hne0 hne16 hne32
            (EvalOk.letVal
              (bs := [("hi_half", .field ((0 : Nat) : F)), ("lo_keep", .field (lo_keep : F)),
                      ("lo_carry", .field (lo_carry : F)), ("hi_keep", .field (hi_keep : F)),
                      ("hi_ovf", .field (hi_ovf : F))])
              (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                    EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.match_arm0 (EvalOk.var rfl) rfl
                (EvalOk.letBind (EvalOk.pow2_u32 hp sc (EvalOk.var rfl) hlt32)
                  (EvalOk.letBind
                    (EvalOk.pow2_u32 hp sc (by rw [← hsubF]; exact EvalOk.sub (EvalOk.lit _) (EvalOk.var rfl)) hsubLt)
                    (EvalOk.divpow_check hp hto rfl rfl rfl rfl hloKLt hpcLt hloCLt halEq
                      (EvalOk.letBind (v := .field ((((a * 2 ^ k) % 2 ^ 64) % 2 ^ 32 : Nat) : F))
                        (by rw [hrloNat, Nat.cast_mul]; exact EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                        (k2 := 16) ?_))))))).mono (by decide)
          by_cases hah0 : ah = 0
          · have hhiK0 : hi_keep = 0 := by dsimp [hi_keep]; rw [hah0]; simp
            have hhiO0 : hi_ovf = 0 := by dsimp [hi_ovf]; rw [hah0]; simp
            have hlt64 : a * 2 ^ k < 2 ^ 64 := by change a * p < 2 ^ 64; rw [hshlEq, hhiO0]; omega
            have hrhi0 : ((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 = lo_carry := by rw [hrhiNat, hhiK0]; simp
            exact (EvalOk.match_arm0 (EvalOk.var rfl) (by change ((0 : Nat) : F) = (ah : F); rw [hah0])
              (by rw [hrhi0, ite_eq_left_iff.mpr (fun hc => absurd hlt64 hc)]
                  exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
          · have hneAh : ((0 : Nat) : F) ≠ (ah : F) := fun h =>
              hah0 (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            refine (EvalOk.match_arm1_wild (EvalOk.var rfl) hneAh
              (EvalOk.divpow_check hp hto rfl rfl rfl rfl hhiKLt hpcLt hhiOLt hahEq
                (EvalOk.letBind (v := .field ((((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 : Nat) : F))
                  (by rw [hrhiNat, Nat.cast_add, Nat.cast_mul]
                      exact EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)))
                  (k2 := 3) ?_))).mono (by decide)
            by_cases hovf : hi_ovf = 0
            · have hlt64 : a * 2 ^ k < 2 ^ 64 := by change a * p < 2 ^ 64; rw [hshlEq, hovf]; omega
              exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hovf])
                (by rw [ite_eq_left_iff.mpr (fun hc => absurd hlt64 hc)]
                    exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
            · have hge64 : ¬(a * 2 ^ k < 2 ^ 64) := by
                change ¬(a * p < 2 ^ 64); rw [hshlEq]
                have : 2 ^ 64 ≤ 2 ^ 64 * hi_ovf := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hovf)
                omega
              have hneOvf : ((0 : Nat) : F) ≠ (hi_ovf : F) := fun h =>
                hovf (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
              exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneOvf
                (by rw [ite_eq_right_iff.mpr (fun hc => absurd hc hge64)]
                    exact EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
        · let m := k - 32
          have hmPos : 0 < m := by dsimp [m]; omega
          have hmLt : m < 32 := by dsimp [m]; omega
          have hmMod : (k - 32) % 32 = m := Nat.mod_eq_of_lt hmLt
          have h64kEq : 64 - k = 32 - m := by dsimp [m]; omega
          have h64kLt : 64 - k < 32 := by omega
          let p := 2 ^ m
          let pc := 2 ^ (32 - m)
          let lo_keep := al % pc; let lo_carry := al / pc
          have hpcPos : 0 < pc := Nat.pow_pos (by decide)
          have hpcLt : pc < limbLimit := Nat.pow_lt_pow_right (by decide) (by omega)
          have hloKLt : lo_keep < pc := Nat.mod_lt _ hpcPos
          have hloCLt : lo_carry < limbLimit := lt_of_le_of_lt (Nat.div_le_self _ _) hal
          have halEq : al = lo_keep + lo_carry * pc := by
            dsimp [lo_keep, lo_carry]; have := Nat.div_add_mod al pc; rw [Nat.mul_comm] at this; omega
          have hpcP : pc * p = 2 ^ 32 := by
            dsimp [pc, p]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hpowK : 2 ^ k = 2 ^ 32 * p := by
            change 2 ^ k = 2 ^ 32 * 2 ^ (k - 32); rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          have hrhiLt : lo_keep * p < 2 ^ 32 := by
            calc lo_keep * p < pc * p := Nat.mul_lt_mul_of_pos_right hloKLt (Nat.pow_pos (by decide))
            _ = 2 ^ 32 := hpcP
          have hshlEq : a * 2 ^ k = 2 ^ 32 * (lo_keep * p) + 2 ^ 64 * (lo_carry + ah * p) := by
            have haR : a = al + 2 ^ 32 * ah := by dsimp [al, ah]; omega
            calc a * 2 ^ k = (lo_keep + lo_carry * pc + 2 ^ 32 * ah) * (2 ^ 32 * p) := by
                  rw [hpowK, haR, halEq]
            _ = 2 ^ 32 * (lo_keep * p) + 2 ^ 32 * lo_carry * (pc * p) + 2 ^ 64 * (ah * p) := by ring
            _ = 2 ^ 32 * (lo_keep * p) + 2 ^ 64 * (lo_carry + ah * p) := by rw [hpcP]; ring
          have hmod64 : (a * 2 ^ k) % 2 ^ 64 = 2 ^ 32 * (lo_keep * p) := by
            rw [hshlEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hrloNat : ((a * 2 ^ k) % 2 ^ 64) % 2 ^ 32 = 0 := by rw [hmod64]; omega
          have hrhiNat : ((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 = lo_keep * p := by rw [hmod64]; omega
          have hhint : primHintsWith toNat prog.enums "prim.u64_shl_k"
              (.tuple [.field (al : F), .field (ah : F), .field (k : F)]) ty5 =
              .ok ⟨.tuple [.field ((1 : Nat) : F), .field (lo_keep : F), .field (lo_carry : F),
                           .field ((0 : Nat) : F), .field ((0 : Nat) : F)],
                by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
            have h1 := hto al (by unfold limbLimit castBound at *; omega)
            have h3 := hto k (by unfold castBound; omega)
            have hmBeq : (m == 0) = false := beq_false_of_ne (by omega)
            simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
              MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty5,
              h1, h3, hlt32, hmMod, hmBeq, pc, lo_keep, lo_carry,
              bind, Except.bind, pure, Except.pure]
          have hsub1F : (k : F) - ((32 : Nat) : F) = (m : F) := by
            have h1 : (m : F) + ((32 : Nat) : F) = (k : F) := by
              rw [← Nat.cast_add]; dsimp [m]; rw [Nat.sub_add_cancel (by omega)]
            linear_combination -h1
          have hsub2F : ((64 : Nat) : F) - (k : F) = ((64 - k : Nat) : F) := by
            have h1 : ((64 - k : Nat) : F) + (k : F) = ((64 : Nat) : F) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
            linear_combination -h1
          refine (EvalOk.match_arm3_wild (EvalOk.var rfl) hne0 hne16 hne32
            (EvalOk.letVal
              (bs := [("hi_half", .field ((1 : Nat) : F)), ("lo_keep", .field (lo_keep : F)),
                      ("lo_carry", .field (lo_carry : F)), ("hi_keep", .field ((0 : Nat) : F)),
                      ("hi_ovf", .field ((0 : Nat) : F))])
              (by simpa [MutConstant.toValue, MutValue.mapAddress] using
                    EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hhint)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
                (EvalOk.letBind
                  (EvalOk.pow2_u32 hp sc (by rw [← hsub1F]; exact EvalOk.sub (EvalOk.var rfl) (EvalOk.lit _)) hmLt)
                  (EvalOk.letBind (v := .field (pc : F))
                    (by dsimp only [pc]; rw [← h64kEq]
                        exact EvalOk.pow2_u32 hp sc (by rw [← hsub2F]; exact EvalOk.sub (EvalOk.lit _) (EvalOk.var rfl)) h64kLt)
                    (EvalOk.divpow_check hp hto rfl rfl rfl rfl hloKLt hpcLt hloCLt halEq
                      (EvalOk.letBind (v := .field ((((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 : Nat) : F))
                        (by rw [hrhiNat, Nat.cast_mul]; exact EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl))
                        (k2 := 3) ?_))))))).mono (by decide)
          by_cases hovf : lo_carry + ah = 0
          · obtain ⟨hlc0, hah0⟩ := Nat.add_eq_zero_iff.mp hovf
            have hlt64 : a * 2 ^ k < 2 ^ 64 := by
              rw [hshlEq, hlc0, hah0]; simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
              exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrhiLt (by decide)) (by decide)
            exact (EvalOk.match_arm0
              (by simpa [Nat.cast_add] using EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl))
              (by dsimp only [ah] at hah0; rw [hlc0, show a / 4294967296 = 0 from hah0]; simp)
              (by rw [hrloNat, ite_eq_left_iff.mpr (fun hc => absurd hlt64 hc)]
                  exact EvalOk.tuple3 (EvalOk.lit _) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)
          · have hge64 : ¬(a * 2 ^ k < 2 ^ 64) := by
              rw [hshlEq]
              have hpGe1 : 1 ≤ p := Nat.pow_pos (by decide)
              have hpos : 1 ≤ lo_carry + ah * p := by
                by_cases hlc0 : lo_carry = 0
                · have hahPos : 1 ≤ ah := Nat.pos_of_ne_zero fun h => hovf (by rw [hlc0, h])
                  have : 1 ≤ ah * p := Nat.mul_pos hahPos hpGe1
                  omega
                · exact Nat.le_add_right_of_le (Nat.pos_of_ne_zero hlc0)
              have : 2 ^ 64 ≤ 2 ^ 64 * (lo_carry + ah * p) := Nat.le_mul_of_pos_right _ hpos
              exact Nat.not_lt_of_ge (le_trans this (Nat.le_add_left _ _))
            have hneOvf : ((0 : Nat) : F) ≠ ((lo_carry + ah : Nat) : F) := fun h =>
              hovf (sc.inj (by unfold castBound; omega) (by unfold limbLimit castBound at *; omega) h).symm
            exact (EvalOk.match_arm1_wild
              (by simpa [Nat.cast_add] using EvalOk.add (EvalOk.var rfl) (EvalOk.var rfl)) hneOvf
              (by rw [hrloNat, ite_eq_right_iff.mpr (fun hc => absurd hc hge64)]
                  exact EvalOk.tuple3 (EvalOk.lit _) (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)

private theorem evalOk_u64_shl_k_call {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 : MutExpr F} {a k k1 k2 k3 : Nat}
    (ha : a < natLimit) (hk : k < 64) {s : MutStore F}
    (h1 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e1 s (.field ((a % 2 ^ 32 : Nat) : F)) k1)
    (h2 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e2 s (.field ((a / 2 ^ 32 : Nat) : F)) k2)
    (h3 : EvalOk prog (primHintsWith toNat prog.enums) natDec locals e3 s (.field (k : F)) k3) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec locals
      (.call "p_u64_shl_k" [e1, e2, e3]) s
      (.tuple [.field ((((a * 2 ^ k) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 : Nat) : F),
               .field ((if a * 2 ^ k < 2 ^ 64 then 0 else 1 : Nat) : F)])
      (max (max k1 (max k2 k3)) 28 + 1) :=
  EvalOk.call3 h1 h2 h3 (prepareCall_fn3 hp pU64ShlK (by simp [primFunctions]) rfl _ _ _)
    (evalOk_u64_shl_k_body hp sc hto ha hk s)

private theorem evalOk_shr_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pShr.body.map Nat.cast) s
      (.tuple [.field (((a / 2 ^ b) % 2 ^ 32 : Nat) : F),
               .field (((a / 2 ^ b) / 2 ^ 32 : Nat) : F)]) 34 := by
  simp only [pShr, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hbh0 : b / 2 ^ 32 = 0
  · have hbMod : b % 2 ^ 32 = b := by omega
    by_cases hlt64 : b < 64
    · have htb := hto b (by unfold castBound; omega)
      have hhint : primHintsWith toNat prog.enums "prim.u32_ge64" (.field ((b % 2 ^ 32 : Nat) : F)) .field =
          .ok ⟨.field ((0 : Nat) : F),
            by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type]⟩ := by
        simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
          MutValue.toConstant?, MutValue.hasType, MutValue.type,
          show b % 4294967296 = b from hbMod, htb, hlt64, bind, Except.bind, pure, Except.pure]
      exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hbh0])
        (EvalOk.letBind
          (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
          (EvalOk.match_arm0 (EvalOk.var rfl) rfl
            (evalOk_u64_shr_k_call hp sc hto ha hlt64
              (EvalOk.var rfl) (EvalOk.var rfl)
              (EvalOk.var (by change some ("b_lo", (MutValue.field ((b % 2 ^ 32 : Nat) : F) : MutSourceValue F)) =
                                some ("b_lo", (MutValue.field (b : F) : MutSourceValue F)); rw [hbMod])))))).mono (by decide)
    · have hdiv0 : a / 2 ^ b = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsubLt : b - 64 < limbLimit := by unfold limbLimit; omega
      have hsubF : ((b % 2 ^ 32 : Nat) : F) - ((64 : Nat) : F) = ((b - 64 : Nat) : F) := by
        rw [hbMod]
        have h1 : ((b - 64 : Nat) : F) + ((64 : Nat) : F) = (b : F) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
        linear_combination -h1
      have htb := hto b (by unfold natLimit castBound at *; omega)
      have hhint : primHintsWith toNat prog.enums "prim.u32_ge64" (.field ((b % 2 ^ 32 : Nat) : F)) .field =
          .ok ⟨.field ((1 : Nat) : F),
            by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type]⟩ := by
        simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
          MutValue.toConstant?, MutValue.hasType, MutValue.type,
          show b % 4294967296 = b from hbMod, htb, hlt64, bind, Except.bind, pure, Except.pure]
      exact (EvalOk.match_arm0 (EvalOk.var rfl) (by rw [hbh0])
        (EvalOk.letBind
          (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
          (EvalOk.match_arm1_lit (EvalOk.var rfl) (by simp) rfl
            (EvalOk.seq
              (evalOk_range32_call hp hto hsubLt
                (by rw [← hsubF]; exact EvalOk.sub (EvalOk.var rfl) (EvalOk.lit _)))
              (by rw [hdiv0]; exact EvalOk.tuple2 (EvalOk.lit _) (EvalOk.lit _)))))).mono (by decide)
  · have hge64 : 64 ≤ b := by omega
    have hdiv0 : a / 2 ^ b = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge64))
    have hneBh : ((0 : Nat) : F) ≠ ((b / 2 ^ 32 : Nat) : F) := fun h =>
      hbh0 (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) h).symm
    exact (EvalOk.match_arm1_wild (EvalOk.var rfl) hneBh
      (by rw [hdiv0]; exact EvalOk.tuple2 (EvalOk.lit _) (EvalOk.lit _))).mono (by decide)

private theorem evalOk_shl_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (_hb : b < natLimit)
    (hshl : a * 2 ^ b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pShl.body.map Nat.cast) s
      (.tuple [.field (((a * 2 ^ b) % 2 ^ 32 : Nat) : F),
               .field (((a * 2 ^ b) / 2 ^ 32 : Nat) : F)]) 36 := by
  simp only [pShl, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases ha0 : a = 0
  · subst ha0
    exact (EvalOk.match_tuple2_arm0 (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) rfl rfl
      (by simpa using EvalOk.tuple2 (EvalOk.lit ((0 : Nat) : F)) (EvalOk.lit ((0 : Nat) : F)))).mono (by decide)
  · have hlt64 : b < 64 := by
      by_contra hge
      have h1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have h2 : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ 64 ≤ a * 2 ^ b := le_trans h2 (Nat.le_mul_of_pos_left _ h1)
      unfold natLimit at hshl; omega
    have hmodB : b % 2 ^ 32 = b := Nat.mod_eq_of_lt (by omega)
    have hbh0 : b / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
    have hneA : ((0 : Nat) : F) ≠ ((a % 2 ^ 32 : Nat) : F) ∨
        ((0 : Nat) : F) ≠ ((a / 2 ^ 32 : Nat) : F) := by
      by_cases halo : a % 2 ^ 32 = 0
      · right; intro h
        have hahi : a / 2 ^ 32 = 0 :=
          (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) h).symm
        omega
      · left; intro h
        exact halo (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
    have hmodS : (a * 2 ^ b) % 2 ^ 64 = a * 2 ^ b := Nat.mod_eq_of_lt hshl
    have hltS : a * 2 ^ b < 2 ^ 64 := hshl
    have hcall := evalOk_u64_shl_k_call hp sc hto ha hlt64
      (locals := [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
                  ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))])
      (natDec := natDec) (s := s)
      (e1 := .var "a_lo") (e2 := .var "a_hi") (e3 := .var "b_lo")
      (EvalOk.var rfl) (EvalOk.var rfl)
      (EvalOk.var (by change some ("b_lo", (MutValue.field ((b % 2 ^ 32 : Nat) : F) : MutSourceValue F)) =
                        some ("b_lo", (MutValue.field (b : F) : MutSourceValue F)); rw [hmodB]))
    rw [hmodS] at hcall; simp only [hltS, ↓reduceIte] at hcall
    exact (EvalOk.match_tuple2_arm1_wild (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)) hneA
      (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) (by rw [hbh0]))
        (EvalOk.letVal
          (bs := [("r_lo", .field (((a * 2 ^ b) % 2 ^ 32 : Nat) : F)),
                  ("r_hi", .field (((a * 2 ^ b) / 2 ^ 32 : Nat) : F)),
                  ("ovf", .field ((0 : Nat) : F))])
          hcall
          (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
          (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) rfl)
            (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))).mono (by decide)

private theorem evalOk_mask8_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a : Nat} (_ha : a < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("lo", .field ((a % 2 ^ 32 : Nat) : F)), ("hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pMask8.body.map Nat.cast) s
      (.tuple [.field (((a % 2 ^ 8) % 2 ^ 32 : Nat) : F),
               .field (((a % 2 ^ 8) / 2 ^ 32 : Nat) : F)]) 14 := by
  let x := a % 2 ^ 32
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256; let b3 := (x / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hsum : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) +
      ((65536 : Nat) : F) * (b2 : F) + ((16777216 : Nat) : F) * (b3 : F) := by
    have : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by dsimp [b0, b1, b2, b3, x]; omega
    rw [← this]; push_cast; ring
  have hmod8 : a % 2 ^ 8 = b0 := by
    dsimp [b0, x]; exact (Nat.mod_mod_of_dvd a (by decide)).symm
  have hhint : primHintsWith toNat prog.enums "prim.range32" (.field (x : F)) ty4 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hto x (by dsimp [x]; unfold castBound; omega), b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  have hlo8 : (a % 2 ^ 8) % 2 ^ 32 = b0 := by rw [hmod8]; omega
  have hhi8 : (a % 2 ^ 8) / 2 ^ 32 = 0 := by rw [hmod8]; omega
  simp only [pMask8, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb0 hb1)
      (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb2 hb3)
        (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl) hsum)
          (by rw [hlo8, hhi8]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _)))))).mono (by decide)

private theorem evalOk_mask16_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a : Nat} (_ha : a < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("lo", .field ((a % 2 ^ 32 : Nat) : F)), ("hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pMask16.body.map Nat.cast) s
      (.tuple [.field (((a % 2 ^ 16) % 2 ^ 32 : Nat) : F),
               .field (((a % 2 ^ 16) / 2 ^ 32 : Nat) : F)]) 17 := by
  have hal : a % 2 ^ 32 < limbLimit := Nat.mod_lt _ (by decide)
  have hmod16 : a % 2 ^ 16 = (a % 2 ^ 32) % 65536 := (Nat.mod_mod_of_dvd a (by decide)).symm
  have hlo16 : (a % 2 ^ 16) % 2 ^ 32 = (a % 2 ^ 32) % 65536 := by rw [hmod16]; omega
  have hhi16 : (a % 2 ^ 16) / 2 ^ 32 = 0 := by rw [hmod16]; omega
  simp only [pMask16, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal (bs := [("lo16", .field (((a % 2 ^ 32) % 65536 : Nat) : F))])
    (evalOk_split16_call hp hto hal (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (by rw [hlo16, hhi16]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _))).mono (by decide)

private theorem evalOk_mask32_body {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {a : Nat} (s : MutStore F) :
    EvalOk prog hints natDec
      [("lo", .field ((a % 2 ^ 32 : Nat) : F)), ("hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pMask32.body.map Nat.cast) s
      (.tuple [.field (((a % 2 ^ 32) % 2 ^ 32 : Nat) : F),
               .field (((a % 2 ^ 32) / 2 ^ 32 : Nat) : F)]) 3 := by
  simp only [pMask32, MutExpr.map, List.map_cons, List.map_nil]
  rw [Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt a (by decide))]
  exact (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.lit _)).mono (by decide)

private theorem evalOk_check_w8_body {prog : MutProgram F} (hp : HasPrims prog)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {a : Nat} (ha : a < 2 ^ 8) (s : MutStore F) :
    EvalOk prog hints natDec
      [("lo", .field ((a % 2 ^ 32 : Nat) : F)), ("hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pCheckW8.body.map Nat.cast) s (.tuple []) 5 := by
  have hlo : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  have hhi : a / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [pCheckW8, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  exact (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) (by rw [hhi]))
    (EvalOk.u8_range hp (EvalOk.var rfl) (by rw [hlo]; exact ha))).mono (by decide)

private theorem evalOk_check_w16_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a : Nat} (ha : a < 2 ^ 16) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("lo", .field ((a % 2 ^ 32 : Nat) : F)), ("hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pCheckW16.body.map Nat.cast) s (.tuple []) 12 := by
  have hlo : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  have hhi : a / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [pCheckW16, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  exact (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) (by rw [hhi]))
    (evalOk_range16_call hp hto (by rw [hlo]; exact ha) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_check_w32_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a : Nat} (ha : a < 2 ^ 32) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("lo", .field ((a % 2 ^ 32 : Nat) : F)), ("hi", .field ((a / 2 ^ 32 : Nat) : F))]
      (pCheckW32.body.map Nat.cast) s (.tuple []) 16 := by
  have hlo : a % 2 ^ 32 = a := Nat.mod_eq_of_lt ha
  have hhi : a / 2 ^ 32 = 0 := Nat.div_eq_of_lt ha
  simp only [pCheckW32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  exact (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.lit _) (by rw [hhi]))
    (evalOk_range32_call hp hto (by rw [hlo]; exact ha) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u64_add_wrap_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64AddWrap.body.map Nat.cast) s
      (.tuple [.field ((((a + b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a + b) % 2 ^ 64) / 2 ^ 32 : Nat) : F)]) 24 := by
  simp only [pU64AddWrap, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("r_lo", .field ((((a + b) % 2 ^ 64) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field ((((a + b) % 2 ^ 64) / 2 ^ 32 : Nat) : F))])
    (evalOk_u64_add_c_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u64_sub_wrap_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64SubWrap.body.map Nat.cast) s
      (.tuple [.field ((((2 ^ 64 - b + a) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((2 ^ 64 - b + a) % 2 ^ 64) / 2 ^ 32 : Nat) : F)]) 24 := by
  have hwrap : (if a < b then 2 ^ 64 + a - b else a - b) = (2 ^ 64 - b + a) % 2 ^ 64 := by
    unfold natLimit at ha hb; split_ifs <;> omega
  simp only [pU64SubWrap, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("r_lo", .field ((((2 ^ 64 - b + a) % 2 ^ 64) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field ((((2 ^ 64 - b + a) % 2 ^ 64) / 2 ^ 32 : Nat) : F))])
    (by simpa only [hwrap] using
          evalOk_u64_sub_b_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u64_mul_wrap_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F))]
      (pU64MulWrap.body.map Nat.cast) s
      (.tuple [.field ((((a * b) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a * b) % 2 ^ 64) / 2 ^ 32 : Nat) : F)]) 40 := by
  simp only [pU64MulWrap, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("r_lo", .field ((((a * b) % 2 ^ 64) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field ((((a * b) % 2 ^ 64) / 2 ^ 32 : Nat) : F))])
    (evalOk_u64_mul_w_call hp sc hto ha hb (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)

/-- Reusable forward completeness lemma for the 1-lookup fast-path shift-mask extraction shared by
`p_u64_shl_wrap` and `p_u64_shr_wrap`. -/
private theorem EvalOk.shift_mask {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} (w : IxCC.Src.Width) {a b kb : Nat} (s : MutStore F)
    {tag : String} {body : MutExpr F} {res : MutSourceValue F}
    (hbody : ∀ b0 b1 b2 b3 : Nat,
      EvalOk prog (primHintsWith toNat prog.enums) natDec
        ([("k", .field ((b % w.bits : Nat) : F))] ++
          ([("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))] ++
           [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
            ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F)),
            ("mask", .field ((w.bits - 1 : Nat) : F))]))
        body s res kb) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F)),
       ("mask", .field ((w.bits - 1 : Nat) : F))]
      (.letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint ty4 (.var "b_lo") "prim.range32")
        (.letValue (.bind "k")
          (.matchValue (.tuple [.var "b1", .var "b2", .var "b3"])
            [ (.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F)],
                .letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                  (.call "u8_bitops" [.var "b_lo", .var "mask"])
                  (.var "k0")),
              (.wildcard,
                .letValue .wildcard (.call "u8_pair_range" [.var "b1", .var "b2"])
                  (.letValue .wildcard (.call "u8_range" [.var "b3"])
                    (.letValue (.tuple [.bind "k0", .wildcard, .wildcard])
                      (.call "u8_bitops" [.var "b0", .var "mask"])
                      (.letValue .wildcard (.assertEq { message := some tag } (.var "b_lo")
                          (.binary .add (.binary .add (.binary .add (.var "b0")
                              (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1")))
                            (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2")))
                            (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3"))))
                        (.var "k0"))))) ])
          body))
      s res (max kb 13 + 2) := by
  let x := b % 2 ^ 32
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256; let b3 := (x / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hm256 : w.bits - 1 < 256 := by cases w <;> decide
  have hsum : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) +
      ((65536 : Nat) : F) * (b2 : F) + ((16777216 : Nat) : F) * (b3 : F) := by
    have : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by dsimp [b0, b1, b2, b3, x]; omega
    rw [← this]; push_cast; ring
  have hkEqX : x &&& (w.bits - 1) = b % w.bits := mod_limb_and_bits_sub_one w b
  have hkEqB0 : b0 &&& (w.bits - 1) = b % w.bits := by
    have hb0Eq : b0 = b % 256 := by dsimp [b0, x]; exact Nat.mod_mod_of_dvd b (by decide)
    rw [hb0Eq]
    cases w
    · change (b % 256) &&& (2 ^ 3 - 1) = b % 8
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_mod_of_dvd b (by decide)
    · change (b % 256) &&& (2 ^ 4 - 1) = b % 16
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_mod_of_dvd b (by decide)
    · change (b % 256) &&& (2 ^ 5 - 1) = b % 32
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_mod_of_dvd b (by decide)
    · change (b % 256) &&& (2 ^ 6 - 1) = b % 64
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_mod_of_dvd b (by decide)
  have hhint : primHintsWith toNat prog.enums "prim.range32" (.field (x : F)) ty4 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hto x (by dsimp [x]; unfold castBound; omega), b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  refine (EvalOk.letVal
    (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.letBind (v := .field ((b % w.bits : Nat) : F)) (k1 := 13)
      (by
        by_cases hhi0 : b1 = 0 ∧ b2 = 0 ∧ b3 = 0
        · rcases hhi0 with ⟨hb10, hb20, hb30⟩
          have hxLt : x < 256 := by dsimp [b1, b2, b3, x] at hb10 hb20 hb30 ⊢; omega
          exact (EvalOk.match_tuple3_arm0
            (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
            (by rw [hb10]) (by rw [hb20]) (by rw [hb30])
            (EvalOk.letVal (bs := [("k0", .field ((b % w.bits : Nat) : F))])
              (by simpa only [hkEqX] using EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) hxLt hm256)
              (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
              (EvalOk.var rfl))).mono (by decide)
        · have hne : ((0 : Nat) : F) ≠ (b1 : F) ∨ ((0 : Nat) : F) ≠ (b2 : F) ∨
              ((0 : Nat) : F) ≠ (b3 : F) := by
            by_cases h1 : b1 = 0
            · by_cases h2 : b2 = 0
              · right; right; intro h
                exact hhi0 ⟨h1, h2, (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm⟩
              · right; left; intro h
                exact h2 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
            · left; intro h
              exact h1 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
          exact (EvalOk.match_tuple3_arm1_wild
            (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hne
            (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb1 hb2)
              (EvalOk.seq (EvalOk.u8_range hp (EvalOk.var rfl) hb3)
                (EvalOk.letVal (bs := [("k0", .field ((b % w.bits : Nat) : F))])
                  (by simpa only [hkEqB0] using EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) hb0 hm256)
                  (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
                  (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl) hsum)
                    (EvalOk.var rfl)))))).mono (by decide))
      (hbody b0 b1 b2 b3))).mono (by omega)

private theorem evalOk_u64_shl_wrap_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} (w : IxCC.Src.Width)
    {a b : Nat} (ha : a < natLimit) (_hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F)),
       ("mask", .field ((w.bits - 1 : Nat) : F))]
      (pU64ShlWrap.body.map Nat.cast) s
      (.tuple [.field ((((a <<< (b % w.bits)) % 2 ^ 64) % 2 ^ 32 : Nat) : F),
               .field ((((a <<< (b % w.bits)) % 2 ^ 64) / 2 ^ 32 : Nat) : F)]) 35 := by
  have hkLt : b % w.bits < 64 := by cases w <;> exact lt_of_lt_of_le (Nat.mod_lt b (by decide)) (by decide)
  simp only [pU64ShlWrap, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.shift_mask hp sc hto w s (kb := 31) fun _ _ _ _ => ?_).mono (by decide)
  refine (EvalOk.letVal
    (bs := [("r_lo", .field ((((a * 2 ^ (b % w.bits)) % 2 ^ 64) % 2 ^ 32 : Nat) : F)),
            ("r_hi", .field ((((a * 2 ^ (b % w.bits)) % 2 ^ 64) / 2 ^ 32 : Nat) : F))])
    (evalOk_u64_shl_k_call hp sc hto ha hkLt (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (by rw [Nat.shiftLeft_eq]; exact EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl))).mono (by decide)

private theorem evalOk_u64_shr_wrap_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} (w : IxCC.Src.Width)
    {a b : Nat} (ha : a < natLimit) (_hb : b < natLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("a_lo", .field ((a % 2 ^ 32 : Nat) : F)), ("a_hi", .field ((a / 2 ^ 32 : Nat) : F)),
       ("b_lo", .field ((b % 2 ^ 32 : Nat) : F)), ("b_hi", .field ((b / 2 ^ 32 : Nat) : F)),
       ("mask", .field ((w.bits - 1 : Nat) : F))]
      (pU64ShrWrap.body.map Nat.cast) s
      (.tuple [.field (((a >>> (b % w.bits)) % 2 ^ 32 : Nat) : F),
               .field (((a >>> (b % w.bits)) / 2 ^ 32 : Nat) : F)]) 32 := by
  have hkLt : b % w.bits < 64 := by cases w <;> exact lt_of_lt_of_le (Nat.mod_lt b (by decide)) (by decide)
  simp only [pU64ShrWrap, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.shift_mask hp sc hto w s (kb := 28) fun _ _ _ _ => ?_).mono (by decide)
  rw [Nat.shiftRight_eq_div_pow]
  exact (evalOk_u64_shr_k_call hp sc hto ha hkLt (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)).mono (by decide)

private theorem EvalOk.match_lt4 {prog : MutProgram F} (sc : SmallCast F)
    {hints : MutHintProvider F prog.enums} {natDec : MutNatDecoder F}
    {locals : MutEnvironment F Nat} {s : MutStore F} {rN : Nat} (hr : rN < 4)
    (hlu : locals.find? (·.1 == "r") = some ("r", .field (rN : F))) :
    EvalOk prog hints natDec locals
      (.matchValue (.var "r")
        [ (.literal ((0 : Nat) : F), .tuple []),
          (.literal ((1 : Nat) : F), .tuple []),
          (.literal ((2 : Nat) : F), .tuple []),
          (.literal ((3 : Nat) : F), .tuple []) ])
      s (.tuple []) 2 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : ∀ a b : Nat, a < 4 → b < 4 → a ≠ b → ((a : Nat) : F) ≠ ((b : Nat) : F) :=
        fun a b ha hb hne h => hne (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h)
      have hsel : selectArm (.field (rN : F) : MutSourceValue F)
          [ (.literal ((0 : Nat) : F), .tuple []),
            (.literal ((1 : Nat) : F), .tuple []),
            (.literal ((2 : Nat) : F), .tuple []),
            (.literal ((3 : Nat) : F), .tuple []) ] = some ([], .tuple []) := by
        have hcases : rN = 0 ∨ rN = 1 ∨ rN = 2 ∨ rN = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · simp [selectArm, MutPattern.bindings]
        · simp only [selectArm, MutPattern.bindings,
            hne 0 1 (by decide) (by decide) (by decide), ↓reduceIte]
        · simp only [selectArm, MutPattern.bindings,
            hne 0 2 (by decide) (by decide) (by decide),
            hne 1 2 (by decide) (by decide) (by decide), ↓reduceIte]
        · simp only [selectArm, MutPattern.bindings,
            hne 0 3 (by decide) (by decide) (by decide),
            hne 1 3 (by decide) (by decide) (by decide),
            hne 2 3 (by decide) (by decide) (by decide), ↓reduceIte]
      simp only [evalExprWith, hlu, hsel, List.nil_append, List.mapM_nil,
        bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

private theorem evalOk_divmod2_u32_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("x", .field (x : F))] (pDivMod2U32.body.map Nat.cast) s
      (.tuple [.field ((x / 2 : Nat) : F), .field ((x % 2 : Nat) : F)]) 20 := by
  have htoX : toNat (x : F) = x := hto x (by unfold limbLimit castBound at *; omega)
  have hto0 : toNat (0 : F) = 0 := by simpa using hto 0 (by unfold castBound; decide)
  have hto1 : toNat (1 : F) = 1 := by simpa using hto 1 (by unfold castBound; decide)
  have hhint : primHintsWith toNat prog.enums "prim.u64_shr_k"
      (.tuple [.field (x : F), .field ((0 : Nat) : F), .field ((1 : Nat) : F)]) ty5 =
      .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((x / 2 : Nat) : F), .field ((x % 2 : Nat) : F),
                   .field ((0 : Nat) : F), .field ((0 : Nat) : F)],
        by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      htoX, hto0, hto1, MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
      ty5, bind, Except.bind, pure, Except.pure]
  have hrBool : ((x % 2 : Nat) : F) * ((x % 2 : Nat) : F) = ((x % 2 : Nat) : F) := by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have heq : (x : F) = ((x % 2 : Nat) : F) + ((2 : Nat) : F) * ((x / 2 : Nat) : F) := by
    have hnat : x = x % 2 + 2 * (x / 2) := by omega
    conv_lhs => rw [hnat]
    push_cast; rfl
  simp only [pDivMod2U32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("q", .field ((x / 2 : Nat) : F)), ("r", .field ((x % 2 : Nat) : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using
      EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.lit _) (EvalOk.lit _)) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq
      (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hrBool)
      (EvalOk.seq
        (evalOk_range32_call hp hto (by unfold limbLimit at *; omega) (EvalOk.var rfl))
        (EvalOk.seq
          (EvalOk.assertEq_field (EvalOk.var rfl)
            (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heq)
          (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))).mono (by decide)

private theorem evalOk_divmod4_u32_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < limbLimit) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("x", .field (x : F))] (pDivMod4U32.body.map Nat.cast) s
      (.tuple [.field ((x / 4 : Nat) : F), .field ((x % 4 : Nat) : F)]) 20 := by
  have htoX : toNat (x : F) = x := hto x (by unfold limbLimit castBound at *; omega)
  have hto0 : toNat (0 : F) = 0 := by simpa using hto 0 (by unfold castBound; decide)
  have hto2 : toNat (2 : F) = 2 := by simpa using hto 2 (by unfold castBound; decide)
  have hhint : primHintsWith toNat prog.enums "prim.u64_shr_k"
      (.tuple [.field (x : F), .field ((0 : Nat) : F), .field ((2 : Nat) : F)]) ty5 =
      .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((x / 4 : Nat) : F), .field ((x % 4 : Nat) : F),
                   .field ((0 : Nat) : F), .field ((0 : Nat) : F)],
        by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      htoX, hto0, hto2, MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
      ty5, bind, Except.bind, pure, Except.pure]
  have heq : (x : F) = ((x % 4 : Nat) : F) + ((4 : Nat) : F) * ((x / 4 : Nat) : F) := by
    have hnat : x = x % 4 + 4 * (x / 4) := by omega
    conv_lhs => rw [hnat]
    push_cast; rfl
  simp only [pDivMod4U32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("q", .field ((x / 4 : Nat) : F)), ("r", .field ((x % 4 : Nat) : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using
      EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.lit _) (EvalOk.lit _)) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.match_lt4 sc (Nat.mod_lt x (by decide)) rfl)
      (EvalOk.seq
        (evalOk_range32_call hp hto (by unfold limbLimit at *; omega) (EvalOk.var rfl))
        (EvalOk.seq
          (EvalOk.assertEq_field (EvalOk.var rfl)
            (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heq)
          (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))).mono (by decide)

private theorem evalOk_divmod2_u16_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < 2 ^ 16) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("x", .field (x : F))] (pDivMod2U16.body.map Nat.cast) s
      (.tuple [.field ((x / 2 : Nat) : F), .field ((x % 2 : Nat) : F)]) 20 := by
  have htoX : toNat (x : F) = x := hto x (by unfold castBound; omega)
  have hto0 : toNat (0 : F) = 0 := by simpa using hto 0 (by unfold castBound; decide)
  have hto1 : toNat (1 : F) = 1 := by simpa using hto 1 (by unfold castBound; decide)
  have hhint : primHintsWith toNat prog.enums "prim.u64_shr_k"
      (.tuple [.field (x : F), .field ((0 : Nat) : F), .field ((1 : Nat) : F)]) ty5 =
      .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((x / 2 : Nat) : F), .field ((x % 2 : Nat) : F),
                   .field ((0 : Nat) : F), .field ((0 : Nat) : F)],
        by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      htoX, hto0, hto1, MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
      ty5, bind, Except.bind, pure, Except.pure]
  have hrBool : ((x % 2 : Nat) : F) * ((x % 2 : Nat) : F) = ((x % 2 : Nat) : F) := by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have heq : (x : F) = ((x % 2 : Nat) : F) + ((2 : Nat) : F) * ((x / 2 : Nat) : F) := by
    have hnat : x = x % 2 + 2 * (x / 2) := by omega
    conv_lhs => rw [hnat]
    push_cast; rfl
  simp only [pDivMod2U16, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("q", .field ((x / 2 : Nat) : F)), ("r", .field ((x % 2 : Nat) : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using
      EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.lit _) (EvalOk.lit _)) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq
      (EvalOk.assertEq_field (EvalOk.mul (EvalOk.var rfl) (EvalOk.var rfl)) (EvalOk.var rfl) hrBool)
      (EvalOk.seq
        (evalOk_range16_call hp hto (by omega) (EvalOk.var rfl))
        (EvalOk.seq
          (EvalOk.assertEq_field (EvalOk.var rfl)
            (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heq)
          (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))).mono (by decide)

private theorem evalOk_divmod4_u16_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x : Nat} (hx : x < 2 ^ 16) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("x", .field (x : F))] (pDivMod4U16.body.map Nat.cast) s
      (.tuple [.field ((x / 4 : Nat) : F), .field ((x % 4 : Nat) : F)]) 20 := by
  have htoX : toNat (x : F) = x := hto x (by unfold castBound; omega)
  have hto0 : toNat (0 : F) = 0 := by simpa using hto 0 (by unfold castBound; decide)
  have hto2 : toNat (2 : F) = 2 := by simpa using hto 2 (by unfold castBound; decide)
  have hhint : primHintsWith toNat prog.enums "prim.u64_shr_k"
      (.tuple [.field (x : F), .field ((0 : Nat) : F), .field ((2 : Nat) : F)]) ty5 =
      .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((x / 4 : Nat) : F), .field ((x % 4 : Nat) : F),
                   .field ((0 : Nat) : F), .field ((0 : Nat) : F)],
        by simp [ty5, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      htoX, hto0, hto2, MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
      ty5, bind, Except.bind, pure, Except.pure]
  have heq : (x : F) = ((x % 4 : Nat) : F) + ((4 : Nat) : F) * ((x / 4 : Nat) : F) := by
    have hnat : x = x % 4 + 4 * (x / 4) := by omega
    conv_lhs => rw [hnat]
    push_cast; rfl
  simp only [pDivMod4U16, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal
    (bs := [("q", .field ((x / 4 : Nat) : F)), ("r", .field ((x % 4 : Nat) : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using
      EvalOk.hint (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.lit _) (EvalOk.lit _)) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    (EvalOk.seq (EvalOk.match_lt4 sc (Nat.mod_lt x (by decide)) rfl)
      (EvalOk.seq
        (evalOk_range16_call hp hto (by omega) (EvalOk.var rfl))
        (EvalOk.seq
          (EvalOk.assertEq_field (EvalOk.var rfl)
            (EvalOk.add (EvalOk.var rfl) (EvalOk.mul (EvalOk.lit _) (EvalOk.var rfl))) heq)
          (EvalOk.tuple2 (EvalOk.var rfl) (EvalOk.var rfl)))))).mono (by decide)

private theorem evalOk_mask_u8_u32_body {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < castBound, toNat (n : F) = n)
    {natDec : MutNatDecoder F} {x m : Nat} (hx : x < limbLimit) (hm : m < 256) (s : MutStore F) :
    EvalOk prog (primHintsWith toNat prog.enums) natDec
      [("x", .field (x : F)), ("mask", .field (m : F))] (pMaskU8U32.body.map Nat.cast) s
      (.field ((x &&& m : Nat) : F)) 16 := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256; let b3 := (x / 16777216) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hsumNat : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by
    dsimp [b0, b1, b2, b3]; unfold limbLimit at hx; omega
  have hsum : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) +
      ((65536 : Nat) : F) * (b2 : F) + ((16777216 : Nat) : F) * (b3 : F) := by
    rw [← hsumNat]; push_cast; ring
  have handEq : b0 &&& m = x &&& m := by
    have hxSplit : x = b0 + 2 ^ 8 * (b1 + 256 * b2 + 65536 * b3) := by omega
    have hm0 : m = m + 2 ^ 8 * 0 := by omega
    rw [hxSplit, hm0, land_limb_combine (w := 8) hb0 hm]
    simp
  have hhint : primHintsWith toNat prog.enums "prim.range32" (.field (x : F)) ty4 =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [ty4, MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, ty4,
      hto x (by unfold limbLimit castBound at *; omega), b0, b1, b2, b3,
      bind, Except.bind, pure, Except.pure]
  simp only [pMaskU8U32, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  refine (EvalOk.letVal (k2 := 13)
    (bs := [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
            ("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (by simpa [MutConstant.toValue, MutValue.mapAddress] using EvalOk.hint (EvalOk.var rfl) hhint)
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
    ?_).mono (by decide)
  by_cases hhi0 : b1 = 0 ∧ b2 = 0 ∧ b3 = 0
  · rcases hhi0 with ⟨hb10, hb20, hb30⟩
    have hxLt : x < 256 := by dsimp [b1, b2, b3] at hb10 hb20 hb30; omega
    exact (EvalOk.match_tuple3_arm0
      (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl))
      (by rw [hb10]) (by rw [hb20]) (by rw [hb30])
      (EvalOk.letVal (bs := [("r0", .field ((x &&& m : Nat) : F))])
        (EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) hxLt hm)
        (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
        (EvalOk.var rfl))).mono (by decide)
  · have hne : ((0 : Nat) : F) ≠ (b1 : F) ∨ ((0 : Nat) : F) ≠ (b2 : F) ∨
        ((0 : Nat) : F) ≠ (b3 : F) := by
      by_cases h1 : b1 = 0
      · by_cases h2 : b2 = 0
        · right; right; intro h
          exact hhi0 ⟨h1, h2, (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm⟩
        · right; left; intro h
          exact h2 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
      · left; intro h
        exact h1 (sc.inj (by unfold castBound; omega) (by unfold castBound; omega) h).symm
    exact (EvalOk.match_tuple3_arm1_wild
      (EvalOk.tuple3 (EvalOk.var rfl) (EvalOk.var rfl) (EvalOk.var rfl)) hne
      (EvalOk.seq (EvalOk.u8_pair_range hp (EvalOk.var rfl) (EvalOk.var rfl) hb1 hb2)
        (EvalOk.seq (EvalOk.u8_range hp (EvalOk.var rfl) hb3)
          (EvalOk.letVal (bs := [("r0", .field ((x &&& m : Nat) : F))])
            (by simpa only [handEq] using EvalOk.u8_bitops hp sc (EvalOk.var rfl) (EvalOk.var rfl) hb0 hm)
            (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure])
            (EvalOk.seq (EvalOk.assertEq_field (EvalOk.var rfl) (EvalOk.byte4 rfl rfl rfl rfl) hsum)
              (EvalOk.var rfl)))))).mono (by decide)

end Completeness

private theorem checkEntry_primProgram {F : Type} [NatCast F]
    {func : MutFunction Nat} (hfunc : func ∈ primFunctions) :
    checkEntry (primProgram.toField F) func.name = .ok () := by
  have hp := HasPrims.of_primProgram F
  have hfound := hp.hasFn func hfunc
  have hsig : (primProgram.toField F).findSignature? func.name =
      some ⟨func.params, func.result, func.isMutable⟩ := by
    simp [MutProgram.findSignature?, hfound, MutFunction.map]
  have hallField : ∀ p ∈ func.params, p.2 = .field := by
    simp only [primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfunc
    rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    (intro p hp; simp [range16, pSplit16, range31, range32, pAdd31, pSub31, pBlt31, pBle31,
      pU64OfField, pFieldOfU64, pU64AddC, pAdd, pU64SubB, pSub, pU64MulW, pMul, pPred, pBeq,
      pBlt, pBle, pU64DivMod, pDiv, pMod, pU8Bitops, pU32Bitops, pLand32, pLor32, pXor32,
      pLand, pLor, pXor, pU64Pow2, pU64ShrK, pU64ShlK, pShr, pShl,
      pMask8, pMask16, pMask32, pCheckW8, pCheckW16, pCheckW32,
      pU64AddWrap, pU64SubWrap, pU64MulWrap, pU64ShlWrap, pU64ShrWrap,
      pDivMod2U32, pDivMod4U32, pDivMod2U16, pDivMod4U16, pMaskU8U32] at hp
     rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl)
  rw [checkEntry_ok]
  refine ⟨⟨func.params, func.result, func.isMutable⟩, hsig, ?_⟩
  intro ty hty
  rw [List.mem_map] at hty
  rcases hty with ⟨p, hp_, rfl⟩
  rw [hallField p hp_]
  simp [MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand, MutTy.layoutWith,
    MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]

private abbrev u64Tup (n : Nat) : MutSourceValue GF :=
  .tuple [.field ((n % 2 ^ 32 : Nat) : GF), .field ((n / 2 ^ 32 : Nat) : GF)]

private abbrev u64Args (a b : Nat) : List (MutSourceValue GF) :=
  [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF),
   .field ((b % 2 ^ 32 : Nat) : GF), .field ((b / 2 ^ 32 : Nat) : GF)]

/-- End-to-end completeness / executable witness certificate for `primHints` on
`primProgram.toField GF` via `Aiur.Mutable.run`: for sufficient fuel (`≥ 64`), all 47
pure primitive functions (covering all 15 active hint channels and all 5 precommitted lookup
maps) evaluate cleanly with `primHints []` to the exact expected result and empty store. -/
theorem primHints_valid (fuel : Nat) (hfuel : 64 ≤ fuel) :
    (∀ (a : Nat), a < 2 ^ 16 →
      run (primProgram.toField GF) "p_range16" [.field (a : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ (a : Nat), a < limbLimit →
      run (primProgram.toField GF) "p_split16" [.field (a : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((a % 65536 : Nat) : GF), .field ((a / 65536 : Nat) : GF)], ([], []))) ∧
    (∀ (a : Nat), a < rcLimit →
      run (primProgram.toField GF) "p_range31" [.field (a : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ (a : Nat), a < limbLimit →
      run (primProgram.toField GF) "p_range32" [.field (a : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ (a b : Nat), a + b < rcLimit →
      run (primProgram.toField GF) "p_add31" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a + b : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < rcLimit → ∀ (b : Nat), b < rcLimit →
      run (primProgram.toField GF) "p_sub31" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a - b : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < rcLimit → ∀ (b : Nat), b < rcLimit →
      run (primProgram.toField GF) "p_blt31" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((boolToNat (decide (a < b)) : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < rcLimit → ∀ (b : Nat), b < rcLimit →
      run (primProgram.toField GF) "p_ble31" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((boolToNat (decide (a ≤ b)) : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < castBound →
      run (primProgram.toField GF) "p_u64_of_field" [.field (a : GF)] fuel (primHints []) =
        .ok (u64Tup a, ([], []))) ∧
    (∀ (a : Nat), a < castBound →
      run (primProgram.toField GF) "p_field_of_u64"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (.field (a : GF), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_add_c" (u64Args a b) fuel (primHints []) =
        .ok (.tuple [.field ((((a + b) % 2 ^ 64) % 2 ^ 32 : Nat) : GF),
                     .field ((((a + b) % 2 ^ 64) / 2 ^ 32 : Nat) : GF),
                     .field ((if a + b < 2 ^ 64 then 0 else 1 : Nat) : GF)], ([], []))) ∧
    (∀ (a b : Nat), a + b < natLimit →
      run (primProgram.toField GF) "p_add" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a + b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_sub_b" (u64Args a b) fuel (primHints []) =
        .ok (.tuple [.field (((if a < b then 2 ^ 64 + a - b else a - b) % 2 ^ 32 : Nat) : GF),
                     .field (((if a < b then 2 ^ 64 + a - b else a - b) / 2 ^ 32 : Nat) : GF),
                     .field ((if a < b then 1 else 0 : Nat) : GF)], ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_sub" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a - b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_mul_w" (u64Args a b) fuel (primHints []) =
        .ok (.tuple [.field ((((a * b) % 2 ^ 64) % 2 ^ 32 : Nat) : GF),
                     .field ((((a * b) % 2 ^ 64) / 2 ^ 32 : Nat) : GF),
                     .field ((if a * b < 2 ^ 64 then 0 else 1 : Nat) : GF)], ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit → a * b < natLimit →
      run (primProgram.toField GF) "p_mul" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a * b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit →
      run (primProgram.toField GF) "p_pred"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (u64Tup (a - 1), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_beq" (u64Args a b) fuel (primHints []) =
        .ok (.field ((boolToNat (a == b) : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_blt" (u64Args a b) fuel (primHints []) =
        .ok (.field ((boolToNat (decide (a < b)) : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_ble" (u64Args a b) fuel (primHints []) =
        .ok (.field ((boolToNat (decide (a ≤ b)) : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_divmod" (u64Args a b) fuel (primHints []) =
        .ok (.tuple [.field (((a / b) % 2 ^ 32 : Nat) : GF), .field (((a / b) / 2 ^ 32 : Nat) : GF),
                     .field (((a % b) % 2 ^ 32 : Nat) : GF), .field (((a % b) / 2 ^ 32 : Nat) : GF)],
             ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_div" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a / b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_mod" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a % b), ([], []))) ∧
    (∀ (a : Nat), a < 256 → ∀ (b : Nat), b < 256 →
      run (primProgram.toField GF) "p_u8_bitops" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((a &&& b : Nat) : GF), .field ((a ||| b : Nat) : GF),
                     .field ((a ^^^ b : Nat) : GF)], ([], []))) ∧
    (∀ (a : Nat), a < limbLimit → ∀ (b : Nat), b < limbLimit →
      run (primProgram.toField GF) "p_u32_bitops" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((a &&& b : Nat) : GF), .field ((a ||| b : Nat) : GF),
                     .field ((a ^^^ b : Nat) : GF)], ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_land" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a &&& b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_lor" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a ||| b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_xor" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a ^^^ b), ([], []))) ∧
    (∀ (k : Nat), k < 64 →
      run (primProgram.toField GF) "p_u64_pow2" [.field (k : GF)] fuel (primHints []) =
        .ok (u64Tup (2 ^ k), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_shr" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a / 2 ^ b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit → a * 2 ^ b < natLimit →
      run (primProgram.toField GF) "p_shl" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup (a * 2 ^ b), ([], []))) ∧
    (∀ (a : Nat), a < natLimit →
      run (primProgram.toField GF) "p_mask8"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (u64Tup (a % 2 ^ 8), ([], []))) ∧
    (∀ (a : Nat), a < natLimit →
      run (primProgram.toField GF) "p_mask16"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (u64Tup (a % 2 ^ 16), ([], []))) ∧
    (∀ (a : Nat), a < natLimit →
      run (primProgram.toField GF) "p_mask32"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (u64Tup (a % 2 ^ 32), ([], []))) ∧
    (∀ (a : Nat), a < 2 ^ 8 →
      run (primProgram.toField GF) "p_check_w8"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ (a : Nat), a < 2 ^ 16 →
      run (primProgram.toField GF) "p_check_w16"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ (a : Nat), a < 2 ^ 32 →
      run (primProgram.toField GF) "p_check_w32"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_add_wrap" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup ((a + b) % 2 ^ 64), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_sub_wrap" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup ((2 ^ 64 - b + a) % 2 ^ 64), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_mul_wrap" (u64Args a b) fuel (primHints []) =
        .ok (u64Tup ((a * b) % 2 ^ 64), ([], []))) ∧
    (∀ (w : IxCC.Src.Width), ∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_shl_wrap"
        (u64Args a b ++ [.field ((w.bits - 1 : Nat) : GF)]) fuel (primHints []) =
        .ok (u64Tup ((a <<< (b % w.bits)) % 2 ^ 64), ([], []))) ∧
    (∀ (w : IxCC.Src.Width), ∀ (a : Nat), a < natLimit → ∀ (b : Nat), b < natLimit →
      run (primProgram.toField GF) "p_u64_shr_wrap"
        (u64Args a b ++ [.field ((w.bits - 1 : Nat) : GF)]) fuel (primHints []) =
        .ok (u64Tup (a >>> (b % w.bits)), ([], []))) ∧
    (∀ (a : Nat), a < limbLimit → ∀ (b : Nat), b < limbLimit →
      run (primProgram.toField GF) "p_land32" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a &&& b : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < limbLimit → ∀ (b : Nat), b < limbLimit →
      run (primProgram.toField GF) "p_lor32" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a ||| b : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < limbLimit → ∀ (b : Nat), b < limbLimit →
      run (primProgram.toField GF) "p_xor32" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a ^^^ b : Nat) : GF), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (k : Nat), k < 64 →
      run (primProgram.toField GF) "p_u64_shr_k"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF), .field (k : GF)]
        fuel (primHints []) =
        .ok (u64Tup (a / 2 ^ k), ([], []))) ∧
    (∀ (a : Nat), a < natLimit → ∀ (k : Nat), k < 64 →
      run (primProgram.toField GF) "p_u64_shl_k"
        [.field ((a % 2 ^ 32 : Nat) : GF), .field ((a / 2 ^ 32 : Nat) : GF), .field (k : GF)]
        fuel (primHints []) =
        .ok (.tuple [.field ((((a * 2 ^ k) % 2 ^ 64) % 2 ^ 32 : Nat) : GF),
                     .field ((((a * 2 ^ k) % 2 ^ 64) / 2 ^ 32 : Nat) : GF),
                     .field ((if a * 2 ^ k < 2 ^ 64 then 0 else 1 : Nat) : GF)], ([], []))) := by
  have hp : HasPrims (primProgram.toField GF) := HasPrims.of_primProgram GF
  have htc : typecheck (primProgram.toField GF) = .ok () := primProgram_goldilocks_typecheck
  have hsc : SmallCast GF := goldilocks_smallCast
  have hto : ∀ n < castBound, ZMod.val (n : GF) = n := fun _ hn => goldilocks_val_natCast_lt hn
  have hrun : ∀ (func : MutFunction Nat) (_ : func ∈ primFunctions)
      (args : List (MutSourceValue GF)) (bs : MutEnvironment GF Nat)
      (res : MutSourceValue GF) (k : Nat),
      prepareCall (primProgram.toField GF) func.name args = .ok (bs, func.body.map Nat.cast) →
      EvalOk (primProgram.toField GF) (primHints (primProgram.toField GF).enums) MutNatDecoder.none bs
        (func.body.map Nat.cast) ([], []) res k →
      k ≤ fuel →
      run (primProgram.toField GF) func.name args fuel (primHints (primProgram.toField GF).enums) =
        .ok (res, ([], [])) := by
    intro func hfunc args bs res k hprep hev hle
    rw [run_eq_ok_iff]
    exact ⟨htc, checkEntry_primProgram hfunc, bs, func.body.map Nat.cast, hprep, hev fuel hle⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hrun range16 (by simp [primFunctions]) _ _ _ 8
      (prepareCall_fn1 hp range16 (by simp [primFunctions]) rfl _)
      (evalOk_range16_body hp hto ha ([], [])) (by omega)
  · intro a ha
    exact hrun pSplit16 (by simp [primFunctions]) _ _ _ 13
      (prepareCall_fn1 hp pSplit16 (by simp [primFunctions]) rfl _)
      (evalOk_split16_body hp hto ha ([], [])) (by omega)
  · intro a ha
    exact hrun range31 (by simp [primFunctions]) _ _ _ 10
      (prepareCall_fn1 hp range31 (by simp [primFunctions]) rfl _)
      (evalOk_range31_body hp hto ha ([], [])) (by omega)
  · intro a ha
    exact hrun range32 (by simp [primFunctions]) _ _ _ 10
      (prepareCall_fn1 hp range32 (by simp [primFunctions]) rfl _)
      (evalOk_range32_body hp hto ha ([], [])) (by omega)
  · intro a b hsum
    exact hrun pAdd31 (by simp [primFunctions]) _ _ _ 16
      (prepareCall_fn2 hp pAdd31 (by simp [primFunctions]) rfl _ _)
      (evalOk_add31_body hp hto hsum ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pSub31 (by simp [primFunctions]) _ _ _ 17
      (prepareCall_fn2 hp pSub31 (by simp [primFunctions]) rfl _ _)
      (evalOk_sub31_body hp hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pBlt31 (by simp [primFunctions]) _ _ _ 17
      (prepareCall_fn2 hp pBlt31 (by simp [primFunctions]) rfl _ _)
      (evalOk_blt31_body hp hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pBle31 (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn2 hp pBle31 (by simp [primFunctions]) rfl _ _)
      (evalOk_ble31_body hp hto ha hb ([], [])) (by omega)
  · intro a ha
    exact hrun pU64OfField (by simp [primFunctions]) _ _ _ 17
      (prepareCall_fn1 hp pU64OfField (by simp [primFunctions]) rfl _)
      (evalOk_u64_of_field_body hp hto ha ([], [])) (by omega)
  · intro a ha
    exact hrun pFieldOfU64 (by simp [primFunctions]) _ _ _ 15
      (prepareCall_fn2 hp pFieldOfU64 (by simp [primFunctions]) rfl _ _)
      (evalOk_field_of_u64_body hp hto ha ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64AddC (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn4 hp pU64AddC (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_add_c_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a b hsum
    exact hrun pAdd (by simp [primFunctions]) _ _ _ 24
      (prepareCall_fn4 hp pAdd (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_add_body hp hsc hto hsum ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64SubB (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn4 hp pU64SubB (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_sub_b_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pSub (by simp [primFunctions]) _ _ _ 24
      (prepareCall_fn4 hp pSub (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_sub_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64MulW (by simp [primFunctions]) _ _ _ 36
      (prepareCall_fn4 hp pU64MulW (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_mul_w_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb hprod
    exact hrun pMul (by simp [primFunctions]) _ _ _ 40
      (prepareCall_fn4 hp pMul (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_mul_body hp hsc hto ha hb hprod ([], [])) (by omega)
  · intro a ha
    exact hrun pPred (by simp [primFunctions]) _ _ _ 6
      (prepareCall_fn2 hp pPred (by simp [primFunctions]) rfl _ _)
      (evalOk_pred_body hsc ha ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pBeq (by simp [primFunctions]) _ _ _ 6
      (prepareCall_fn4 hp pBeq (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_beq_body hsc ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pBlt (by simp [primFunctions]) _ _ _ 23
      (prepareCall_fn4 hp pBlt (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_blt_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pBle (by simp [primFunctions]) _ _ _ 24
      (prepareCall_fn4 hp pBle (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_ble_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64DivMod (by simp [primFunctions]) _ _ _ 54
      (prepareCall_fn4 hp pU64DivMod (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_divmod_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pDiv (by simp [primFunctions]) _ _ _ 57
      (prepareCall_fn4 hp pDiv (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_div_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pMod (by simp [primFunctions]) _ _ _ 57
      (prepareCall_fn4 hp pMod (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_mod_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU8Bitops (by simp [primFunctions]) _ _ _ 5
      (prepareCall_fn2 hp pU8Bitops (by simp [primFunctions]) rfl _ _)
      (evalOk_u8_bitops_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU32Bitops (by simp [primFunctions]) _ _ _ 15
      (prepareCall_fn2 hp pU32Bitops (by simp [primFunctions]) rfl _ _)
      (evalOk_u32_bitops_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pLand (by simp [primFunctions]) _ _ _ 25
      (prepareCall_fn4 hp pLand (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_land_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pLor (by simp [primFunctions]) _ _ _ 25
      (prepareCall_fn4 hp pLor (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_lor_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pXor (by simp [primFunctions]) _ _ _ 25
      (prepareCall_fn4 hp pXor (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_xor_body hp hsc hto ha hb ([], [])) (by omega)
  · intro k hk
    exact hrun pU64Pow2 (by simp [primFunctions]) _ _ _ 9
      (prepareCall_fn1 hp pU64Pow2 (by simp [primFunctions]) rfl _)
      (evalOk_u64_pow2_body hp hsc hto hk ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pShr (by simp [primFunctions]) _ _ _ 34
      (prepareCall_fn4 hp pShr (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_shr_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb hshl
    exact hrun pShl (by simp [primFunctions]) _ _ _ 36
      (prepareCall_fn4 hp pShl (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_shl_body hp hsc hto ha hb hshl ([], [])) (by omega)
  · intro a ha
    exact hrun pMask8 (by simp [primFunctions]) _ _ _ 14
      (prepareCall_fn2 hp pMask8 (by simp [primFunctions]) rfl _ _)
      (evalOk_mask8_body hp hto ha ([], [])) (by omega)
  · intro a ha
    exact hrun pMask16 (by simp [primFunctions]) _ _ _ 17
      (prepareCall_fn2 hp pMask16 (by simp [primFunctions]) rfl _ _)
      (evalOk_mask16_body hp hto ha ([], [])) (by omega)
  · intro a _
    exact hrun pMask32 (by simp [primFunctions]) _ _ _ 3
      (prepareCall_fn2 hp pMask32 (by simp [primFunctions]) rfl _ _)
      (evalOk_mask32_body ([], [])) (by omega)
  · intro a ha
    exact hrun pCheckW8 (by simp [primFunctions]) _ _ _ 5
      (prepareCall_fn2 hp pCheckW8 (by simp [primFunctions]) rfl _ _)
      (evalOk_check_w8_body hp ha ([], [])) (by omega)
  · intro a ha
    exact hrun pCheckW16 (by simp [primFunctions]) _ _ _ 12
      (prepareCall_fn2 hp pCheckW16 (by simp [primFunctions]) rfl _ _)
      (evalOk_check_w16_body hp hto ha ([], [])) (by omega)
  · intro a ha
    exact hrun pCheckW32 (by simp [primFunctions]) _ _ _ 16
      (prepareCall_fn2 hp pCheckW32 (by simp [primFunctions]) rfl _ _)
      (evalOk_check_w32_body hp hto ha ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64AddWrap (by simp [primFunctions]) _ _ _ 24
      (prepareCall_fn4 hp pU64AddWrap (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_add_wrap_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64SubWrap (by simp [primFunctions]) _ _ _ 24
      (prepareCall_fn4 hp pU64SubWrap (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_sub_wrap_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pU64MulWrap (by simp [primFunctions]) _ _ _ 40
      (prepareCall_fn4 hp pU64MulWrap (by simp [primFunctions]) rfl _ _ _ _)
      (evalOk_u64_mul_wrap_body hp hsc hto ha hb ([], [])) (by omega)
  · intro w a ha b hb
    exact hrun pU64ShlWrap (by simp [primFunctions]) _ _ _ 35
      (prepareCall_fn5 hp pU64ShlWrap (by simp [primFunctions]) rfl _ _ _ _ _)
      (evalOk_u64_shl_wrap_body hp hsc hto w ha hb ([], [])) (by omega)
  · intro w a ha b hb
    exact hrun pU64ShrWrap (by simp [primFunctions]) _ _ _ 32
      (prepareCall_fn5 hp pU64ShrWrap (by simp [primFunctions]) rfl _ _ _ _ _)
      (evalOk_u64_shr_wrap_body hp hsc hto w ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pLand32 (by simp [primFunctions]) _ _ _ 16
      (prepareCall_fn2 hp pLand32 (by simp [primFunctions]) rfl _ _)
      (evalOk_land32_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pLor32 (by simp [primFunctions]) _ _ _ 16
      (prepareCall_fn2 hp pLor32 (by simp [primFunctions]) rfl _ _)
      (evalOk_lor32_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha b hb
    exact hrun pXor32 (by simp [primFunctions]) _ _ _ 16
      (prepareCall_fn2 hp pXor32 (by simp [primFunctions]) rfl _ _)
      (evalOk_xor32_body hp hsc hto ha hb ([], [])) (by omega)
  · intro a ha k hk
    exact hrun pU64ShrK (by simp [primFunctions]) _ _ _ 26
      (prepareCall_fn3 hp pU64ShrK (by simp [primFunctions]) rfl _ _ _)
      (evalOk_u64_shr_k_body hp hsc hto ha hk ([], [])) (by omega)
  · intro a ha k hk
    exact hrun pU64ShlK (by simp [primFunctions]) _ _ _ 28
      (prepareCall_fn3 hp pU64ShlK (by simp [primFunctions]) rfl _ _ _)
      (evalOk_u64_shl_k_body hp hsc hto ha hk ([], [])) (by omega)

/-- Completeness certificate for the 5 constant-shift / constant-mask pure helpers
(`p_divmod2_u32`, `p_divmod4_u32`, `p_divmod2_u16`, `p_divmod4_u16`, `p_mask_u8_u32`),
reusing only existing hint channels (`"prim.u64_shr_k"`, `"prim.range32"`, `"prim.range16"`). -/
theorem primHints_valid_ext (fuel : Nat) (hfuel : 24 ≤ fuel) :
    (∀ (x : Nat), x < limbLimit →
      run (primProgram.toField GF) "p_divmod2_u32" [.field (x : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((x / 2 : Nat) : GF), .field ((x % 2 : Nat) : GF)], ([], []))) ∧
    (∀ (x : Nat), x < limbLimit →
      run (primProgram.toField GF) "p_divmod4_u32" [.field (x : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((x / 4 : Nat) : GF), .field ((x % 4 : Nat) : GF)], ([], []))) ∧
    (∀ (x : Nat), x < 2 ^ 16 →
      run (primProgram.toField GF) "p_divmod2_u16" [.field (x : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((x / 2 : Nat) : GF), .field ((x % 2 : Nat) : GF)], ([], []))) ∧
    (∀ (x : Nat), x < 2 ^ 16 →
      run (primProgram.toField GF) "p_divmod4_u16" [.field (x : GF)] fuel (primHints []) =
        .ok (.tuple [.field ((x / 4 : Nat) : GF), .field ((x % 4 : Nat) : GF)], ([], []))) ∧
    (∀ (x : Nat), x < limbLimit → ∀ (m : Nat), m < 256 →
      run (primProgram.toField GF) "p_mask_u8_u32" [.field (x : GF), .field (m : GF)] fuel (primHints []) =
        .ok (.field ((x &&& m : Nat) : GF), ([], []))) := by
  have hp : HasPrims (primProgram.toField GF) := HasPrims.of_primProgram GF
  have htc : typecheck (primProgram.toField GF) = .ok () := primProgram_goldilocks_typecheck
  have hsc : SmallCast GF := goldilocks_smallCast
  have hto : ∀ n < castBound, ZMod.val (n : GF) = n := fun _ hn => goldilocks_val_natCast_lt hn
  have hrun : ∀ (func : MutFunction Nat) (_ : func ∈ primFunctions)
      (args : List (MutSourceValue GF)) (bs : MutEnvironment GF Nat)
      (res : MutSourceValue GF) (k : Nat),
      prepareCall (primProgram.toField GF) func.name args = .ok (bs, func.body.map Nat.cast) →
      EvalOk (primProgram.toField GF) (primHints (primProgram.toField GF).enums) MutNatDecoder.none bs
        (func.body.map Nat.cast) ([], []) res k →
      k ≤ fuel →
      run (primProgram.toField GF) func.name args fuel (primHints (primProgram.toField GF).enums) =
        .ok (res, ([], [])) := by
    intro func hfunc args bs res k hprep hev hle
    rw [run_eq_ok_iff]
    exact ⟨htc, checkEntry_primProgram hfunc, bs, func.body.map Nat.cast, hprep, hev fuel hle⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hrun pDivMod2U32 (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn1 hp pDivMod2U32 (by simp [primFunctions]) rfl _)
      (evalOk_divmod2_u32_body hp hto hx ([], [])) (by omega)
  · intro x hx
    exact hrun pDivMod4U32 (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn1 hp pDivMod4U32 (by simp [primFunctions]) rfl _)
      (evalOk_divmod4_u32_body hp hsc hto hx ([], [])) (by omega)
  · intro x hx
    exact hrun pDivMod2U16 (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn1 hp pDivMod2U16 (by simp [primFunctions]) rfl _)
      (evalOk_divmod2_u16_body hp hto hx ([], [])) (by omega)
  · intro x hx
    exact hrun pDivMod4U16 (by simp [primFunctions]) _ _ _ 20
      (prepareCall_fn1 hp pDivMod4U16 (by simp [primFunctions]) rfl _)
      (evalOk_divmod4_u16_body hp hsc hto hx ([], [])) (by omega)
  · intro x hx m hm
    exact hrun pMaskU8U32 (by simp [primFunctions]) _ _ _ 16
      (prepareCall_fn2 hp pMaskU8U32 (by simp [primFunctions]) rfl _ _)
      (evalOk_mask_u8_u32_body hp hsc hto hx hm ([], [])) (by omega)

end IxCCAiur.Mutable.PrimSpec
