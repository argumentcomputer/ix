/-! The fixture of the limb components a `word` entry names by statement (stage W-a,
`IxCC.Src.Table.statementWordOps`): subjects at addresses no pin names, with true theorems that
the table check accepts (the expected statement, for two bodies of one function) or refuses (near
misses: the operands in the other order, another statement of the same function, the same formula
written with notation, another function, another width). `IxCCTests.Src.StatementWords` reads it
with the proposals it names; the root `entry` reaches every subject. -/

namespace StatementWords

/-- The high word of the 128-bit product, through `Nat`. -/
def mulHi (a b : UInt64) : UInt64 := UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)

/-- The same function with another body. -/
def mulHiRev (a b : UInt64) : UInt64 := UInt64.ofNat ((b.toNat * a.toNat) >>> 64)

/-- Another function: the low word. -/
def mulLo (a b : UInt64) : UInt64 := a * b

/-- The high word at width 32. -/
def mulHi32 (a b : UInt32) : UInt32 := UInt32.ofNat (a.toNat * b.toNat / 2 ^ 32)

/-- The expected statement (`statementWordEqnType`). -/
theorem mulHi_eqn (x y : Nat) : mulHi (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (Nat.div (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)) := rfl

/-- The expected statement, for the other body. -/
theorem mulHiRev_eqn (x y : Nat) : mulHiRev (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (Nat.div (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)) := by
  unfold mulHiRev
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  rfl

/-- Near miss: the operands in the other order on the left. -/
theorem mulHi_eqn_swapped (x y : Nat) : mulHi (UInt64.ofNat y) (UInt64.ofNat x) =
    UInt64.ofNat (Nat.div (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)) := by
  rw [mulHi_eqn]
  exact congrArg (fun n => UInt64.ofNat (Nat.div n (nat_lit 18446744073709551616))) (Nat.mul_comm _ _)

/-- Near miss: the operands in the other order on the right. -/
theorem mulHi_eqn_rhsSwapped (x y : Nat) : mulHi (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (Nat.div (Nat.mul (Nat.mod y (nat_lit 18446744073709551616))
      (Nat.mod x (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)) := by
  rw [mulHi_eqn]
  exact congrArg (fun n => UInt64.ofNat (Nat.div n (nat_lit 18446744073709551616))) (Nat.mul_comm _ _)

/-- Near miss: another true statement, not the equation. -/
theorem mulHi_comm (x y : Nat) :
    mulHi (UInt64.ofNat x) (UInt64.ofNat y) = mulHi (UInt64.ofNat y) (UInt64.ofNat x) := by
  rw [mulHi_eqn, mulHi_eqn]
  exact congrArg (fun n => UInt64.ofNat (Nat.div n (nat_lit 18446744073709551616))) (Nat.mul_comm _ _)

/-- Near miss: the equation's formula written with notation. -/
theorem mulHi_eqn_notation (x y : Nat) :
    mulHi (UInt64.ofNat x) (UInt64.ofNat y) = UInt64.ofNat (x % 2 ^ 64 * (y % 2 ^ 64) / 2 ^ 64) :=
  rfl

/-- Near miss: another function's equation (the low word, `UInt64.mul`'s formula). -/
theorem mulLo_eqn (x y : Nat) : mulLo (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (Nat.mod (Nat.mul (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (nat_lit 18446744073709551616)) :=
  UInt64.toNat_inj.mp (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm

/-- Near miss: the high word's equation at width 32. -/
theorem mulHi32_eqn (x y : Nat) : mulHi32 (UInt32.ofNat x) (UInt32.ofNat y) =
    UInt32.ofNat (Nat.div (Nat.mul (Nat.mod x (nat_lit 4294967296))
      (Nat.mod y (nat_lit 4294967296))) (nat_lit 4294967296)) := rfl

end StatementWords

open StatementWords in
/-- `op`: 0 `mulHi`, 1 `mulHiRev`, 2 `mulLo`, 3 `mulHi32`, on `x` and `y` reduced to words. -/
def StatementWords.entry (op x y : Nat) : Nat :=
  let a := UInt64.ofNat x
  let b := UInt64.ofNat y
  if op == 0 then (mulHi a b).toNat
  else if op == 1 then (mulHiRev a b).toNat
  else if op == 2 then (mulLo a b).toNat
  else if op == 3 then (mulHi32 (UInt32.ofNat x) (UInt32.ofNat y)).toNat
  else 0
