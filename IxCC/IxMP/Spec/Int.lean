/-!
# The meaning of each `Int` operation (`IxMP.Spec.Int`)

The table of the `Int` operations IxMP implements, in the style of `IxMP.Spec.Ops` (the `Nat`
table). **The meaning of an operation is Lean's own function, and nothing else is specified**: an
implementation of `IntOp.emod` is correct when it returns `a % b`, with Lean's edge cases, stated
below as lemmas so that no reader has to recall them.

The table is the union of two lists:

* Lean core's natively implemented `Int` functions (`@[extern "lean_…"]` in `Init/Data/Int/Basic.lean`
  and `Init/Data/Int/DivMod/Basic.lean`, Lean 4.34.1): `Int.ofNat` (`lean_nat_to_int`), `Int.negSucc`
  (`lean_int_neg_succ_of_nat`), `Int.neg`, `Int.add`, `Int.mul`, `Int.sub`, `Int.decEq`,
  `Int.decNonneg`, `Int.decLe`, `Int.decLt`, `Int.natAbs` (`lean_nat_abs`), `Int.ediv`, `Int.emod`,
  `Int.divExact`, `Int.tdiv` (`lean_int_div`), `Int.tmod` (`lean_int_mod`);
* the kernel's own `Int` table (`IxCK/Kernel/Checker/PrimOps.lean`): `neg`, `natAbs`, `add`, `sub`,
  `mul`, `ediv`, `emod`, `bdiv`, `bmod`, `pow`;

plus `Int.toNat` and the floor pair `Int.fdiv`, `Int.fmod` (no extern; the fourth division
convention). Division conventions, all with `x / 0 = 0` and `x % 0 = x`:

* `ediv`/`emod` (Euclidean; the `/` and `%` instances): `0 ≤ a % b < |b|` for `b ≠ 0`;
* `tdiv`/`tmod` (toward zero): `|tmod a b| = |a| % |b|`, the sign of `a`;
* `fdiv`/`fmod` (floor): `fdiv a b = ⌊a / b⌋`, `fmod` has the sign of `b`;
* `bdiv`/`bmod` (balanced, second argument a `Nat`): `-(m / 2) ≤ bmod a m < (m + 1) / 2` for `m > 0`.

This module imports nothing beyond Lean's prelude `Init`.
-/

set_option autoImplicit false

namespace IxMP.Spec

/-- The `Int` operations of the table (`natCast` is Lean's `Int.ofNat`; the name `ofNat` is taken by the
enumeration's own `IntOp.ofNat`). -/
inductive IntOp where
  | natCast | negSucc | neg | natAbs | toNat
  | add | sub | mul | pow
  | beq | ble | blt | nonneg
  | ediv | emod | divExact | tdiv | tmod | fdiv | fmod | bdiv | bmod
  | not | shiftLeft | shiftRight | gcd | lcm | sign | toNatOpt | repr
  deriving DecidableEq, Repr, Inhabited

/-- An argument: an integer, or a natural (`ofNat`, `negSucc`, `pow`'s exponent, `bdiv`'s and
`bmod`'s modulus). -/
inductive IntArg where
  | int (i : Int)
  | nat (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A result: an integer, a natural (`natAbs`, `toNat`) or a Boolean (the tests). -/
inductive IntResult where
  | int (i : Int)
  | nat (n : Nat)
  | bool (b : Bool)
  | natOpt (o : Option Nat)
  | string (s : String)
  deriving DecidableEq, Repr, Inhabited

namespace IntOp

/-- Every operation of the table. -/
def all : List IntOp :=
  [.natCast, .negSucc, .neg, .natAbs, .toNat, .add, .sub, .mul, .pow, .beq, .ble, .blt, .nonneg,
   .ediv, .emod, .divExact, .tdiv, .tmod, .fdiv, .fmod, .bdiv, .bmod,
   .not, .shiftLeft, .shiftRight, .gcd, .lcm, .sign, .toNatOpt, .repr]

/-- **The meaning of an operation: Lean's own function** on its arguments; `none` when the
arguments do not fit the operation's signature, and only there. `divExact`'s meaning is `a / b`
(`Int.divExact_eq_ediv`); its divisibility hypothesis is the caller's. -/
def sem : IntOp → List IntArg → Option IntResult
  | .natCast, [.nat n] => some (.int (Int.ofNat n))
  | .negSucc, [.nat n] => some (.int (Int.negSucc n))
  | .neg, [.int a] => some (.int (-a))
  | .natAbs, [.int a] => some (.nat a.natAbs)
  | .toNat, [.int a] => some (.nat a.toNat)
  | .add, [.int a, .int b] => some (.int (a + b))
  | .sub, [.int a, .int b] => some (.int (a - b))
  | .mul, [.int a, .int b] => some (.int (a * b))
  | .pow, [.int a, .nat k] => some (.int (a ^ k))
  | .beq, [.int a, .int b] => some (.bool (decide (a = b)))
  | .ble, [.int a, .int b] => some (.bool (decide (a ≤ b)))
  | .blt, [.int a, .int b] => some (.bool (decide (a < b)))
  | .nonneg, [.int a] => some (.bool (decide (0 ≤ a)))
  | .ediv, [.int a, .int b] => some (.int (a / b))
  | .emod, [.int a, .int b] => some (.int (a % b))
  | .divExact, [.int a, .int b] => some (.int (a / b))
  | .tdiv, [.int a, .int b] => some (.int (a.tdiv b))
  | .tmod, [.int a, .int b] => some (.int (a.tmod b))
  | .fdiv, [.int a, .int b] => some (.int (a.fdiv b))
  | .fmod, [.int a, .int b] => some (.int (a.fmod b))
  | .bdiv, [.int a, .nat m] => some (.int (a.bdiv m))
  | .bmod, [.int a, .nat m] => some (.int (a.bmod m))
  | .not, [.int a] => some (.int (~~~a))
  | .shiftLeft, [.int a, .nat s] => some (.int (a <<< s))
  | .shiftRight, [.int a, .nat s] => some (.int (a >>> s))
  | .gcd, [.int a, .int b] => some (.nat (Int.gcd a b))
  | .lcm, [.int a, .int b] => some (.nat (Int.lcm a b))
  | .sign, [.int a] => some (.int a.sign)
  | .toNatOpt, [.int a] => some (.natOpt a.toNat?)
  | .repr, [.int a] => some (.string a.repr)
  | _, _ => none

theorem mem_all (op : IntOp) : op ∈ all := by
  cases op <;> simp [all]

/-! ## Lean's edge cases, stated -/

/-- `Int.negSucc n` is `-(n + 1)`. -/
theorem sem_negSucc (n : Nat) : negSucc.sem [.nat n] = some (.int (-((n : Int) + 1))) := rfl

/-- `-0 = 0`. -/
theorem sem_neg_zero : neg.sem [.int 0] = some (.int 0) := rfl

/-- `natAbs (-a) = natAbs a`. -/
theorem sem_natAbs_neg (a : Int) : natAbs.sem [.int (-a)] = natAbs.sem [.int a] := by
  simp only [sem, Int.natAbs_neg]

/-- `toNat` of a non-positive integer is `0`. -/
theorem sem_toNat_of_nonpos {a : Int} (h : a ≤ 0) : toNat.sem [.int a] = some (.nat 0) := by
  simp only [sem, Int.toNat_of_nonpos h]

/-- `a ^ 0 = 1` (so `0 ^ 0 = 1`). -/
theorem sem_pow_zero (a : Int) : pow.sem [.int a, .nat 0] = some (.int 1) := by
  simp only [sem, Int.pow_zero]

/-- `|a ^ k| = |a| ^ k`. -/
theorem natAbs_pow (a : Int) (k : Nat) : (a ^ k).natAbs = a.natAbs ^ k := Int.natAbs_pow a k

/-- Euclidean division by zero is `0`; the remainder is the dividend. -/
theorem sem_ediv_zero (a : Int) : ediv.sem [.int a, .int 0] = some (.int 0) := by
  simp only [sem, Int.ediv_zero]

theorem sem_emod_zero (a : Int) : emod.sem [.int a, .int 0] = some (.int a) := by
  simp only [sem, Int.emod_zero]

/-- The Euclidean pair: `b * (a / b) + a % b = a` always, and `0 ≤ a % b < |b|` for `b ≠ 0`. -/
theorem ediv_emod (a b : Int) : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b

theorem emod_nonneg (a : Int) {b : Int} (h : b ≠ 0) : 0 ≤ a % b := Int.emod_nonneg a h

theorem emod_lt (a : Int) {b : Int} (h : b ≠ 0) : a % b < b.natAbs := Int.emod_lt a h

/-- Euclidean division is odd in the divisor; the remainder does not see the divisor's sign. -/
theorem ediv_neg (a b : Int) : a / (-b) = -(a / b) := Int.ediv_neg a b

theorem emod_neg (a b : Int) : a % (-b) = a % b := Int.emod_neg a b

/-- Truncating division by zero is `0`; the remainder is the dividend. -/
theorem sem_tdiv_zero (a : Int) : tdiv.sem [.int a, .int 0] = some (.int 0) := by
  simp only [sem, Int.tdiv_zero]

theorem sem_tmod_zero (a : Int) : tmod.sem [.int a, .int 0] = some (.int a) := by
  simp only [sem, Int.tmod_zero]

/-- The truncating pair: `b * tdiv a b + tmod a b = a`, `|tmod a b| = |a| % |b|`, and `tmod a b ≥ 0`
when `a ≥ 0` (it has the sign of the dividend). -/
theorem tdiv_tmod (a b : Int) : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b

theorem natAbs_tmod (a b : Int) : (a.tmod b).natAbs = a.natAbs % b.natAbs := Int.natAbs_tmod a b

theorem tmod_nonneg {a : Int} (b : Int) (h : 0 ≤ a) : 0 ≤ a.tmod b := Int.tmod_nonneg b h

/-- Floor division by zero is `0`; the remainder is the dividend. -/
theorem sem_fdiv_zero (a : Int) : fdiv.sem [.int a, .int 0] = some (.int 0) := by
  simp only [sem, Int.fdiv_zero]

theorem sem_fmod_zero (a : Int) : fmod.sem [.int a, .int 0] = some (.int a) := by
  simp only [sem, Int.fmod_zero]

/-- The floor pair: `b * fdiv a b + fmod a b = a`, and `0 ≤ fmod a b < b` for `b > 0`. -/
theorem fdiv_fmod (a b : Int) : b * a.fdiv b + a.fmod b = a := Int.mul_fdiv_add_fmod a b

theorem fmod_nonneg_of_pos (a : Int) {b : Int} (h : 0 < b) : 0 ≤ a.fmod b :=
  Int.fmod_nonneg_of_pos a h

theorem fmod_lt_of_pos (a : Int) {b : Int} (h : 0 < b) : a.fmod b < b := Int.fmod_lt_of_pos a h

/-- Balanced division by zero is `0`; the remainder is the dividend. -/
theorem sem_bdiv_zero (a : Int) : bdiv.sem [.int a, .nat 0] = some (.int 0) := by
  simp [sem, Int.bdiv]

theorem sem_bmod_zero (a : Int) : bmod.sem [.int a, .nat 0] = some (.int a) := by
  simp only [sem, Int.bmod_zero]

/-- The balanced pair: `m * bdiv a m + bmod a m = a`, and `-(m / 2) ≤ bmod a m < (m + 1) / 2` for
`m > 0`. -/
theorem bdiv_bmod (a : Int) (m : Nat) : (m : Int) * a.bdiv m + a.bmod m = a :=
  Int.bdiv_add_bmod a m

theorem le_bmod (a : Int) {m : Nat} (h : 0 < m) : -((m : Int) / 2) ≤ a.bmod m := Int.le_bmod h

theorem bmod_lt (a : Int) {m : Nat} (h : 0 < m) : a.bmod m < ((m : Int) + 1) / 2 := Int.bmod_lt h

/-- `divExact` is Euclidean division. -/
theorem divExact_eq (a b : Int) (h : b ∣ a) : a.divExact b h = a / b := Int.divExact_eq_ediv h

/-! ## The two's complement operations, `gcd`/`lcm`, `sign`, `toNat?`, `repr` (Lean's definitions) -/

/-- `~~~a = -a - 1`: `Int.not` swaps the two constructors. -/
theorem not_ofNat (n : Nat) : ~~~(Int.ofNat n) = Int.negSucc n := rfl
theorem not_negSucc (n : Nat) : ~~~(Int.negSucc n) = Int.ofNat n := rfl

/-- Right shift rounds toward minus infinity: `negSucc n >>> s = negSucc (n >>> s)`. -/
theorem shiftRight_ofNat (n s : Nat) : Int.ofNat n >>> s = Int.ofNat (n >>> s) := rfl
theorem shiftRight_negSucc (n s : Nat) : Int.negSucc n >>> s = Int.negSucc (n >>> s) := rfl

/-- Left shift multiplies the magnitude: `negSucc n <<< s = negSucc ((n + 1) <<< s - 1)`. -/
theorem shiftLeft_ofNat (n s : Nat) : Int.ofNat n <<< s = Int.ofNat (n <<< s) := rfl
theorem shiftLeft_negSucc (n s : Nat) :
    Int.negSucc n <<< s = Int.negSucc (((n + 1) <<< s) - 1) := rfl

/-- `gcd` and `lcm` are the naturals' on the absolute values (`gcd 0 0 = 0`, `lcm a 0 = 0`). -/
theorem gcd_def (a b : Int) : Int.gcd a b = Nat.gcd a.natAbs b.natAbs := rfl
theorem lcm_def (a b : Int) : Int.lcm a b = Nat.lcm a.natAbs b.natAbs := rfl

/-- `sign` is `1`, `0` or `-1`. -/
theorem sign_zero : (0 : Int).sign = 0 := rfl
theorem sign_negSucc (n : Nat) : (Int.negSucc n).sign = -1 := rfl
theorem sign_succ (n : Nat) : (Int.ofNat (n + 1)).sign = 1 := rfl

/-- `toNat?` is `none` exactly on negative integers. -/
theorem toNat?_negSucc (n : Nat) : (Int.negSucc n).toNat? = none := rfl
theorem toNat?_ofNat (n : Nat) : (Int.ofNat n).toNat? = some n := rfl

/-- `repr` prefixes a minus sign to the magnitude's decimal digits. -/
theorem repr_ofNat (n : Nat) : (Int.ofNat n).repr = Nat.repr n := rfl
theorem repr_negSucc (n : Nat) : (Int.negSucc n).repr = "-" ++ Nat.repr (n + 1) := rfl

end IntOp

end IxMP.Spec
