/-! The fixture of the limb components a `word` entry names by statement (stages W-a and W-b,
`IxCC.Src.Table.statementWordOps`): subjects at addresses no pin names, with true theorems that
the table check accepts (the expected statement, for two bodies of the high word, and for the four
carry components) or refuses (near misses: the operands in the other order, the carry operand in
another position, another statement of the same function, the same formula written with notation,
another function, another width). `IxCCTests.Src.StatementWords` reads it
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

/-! ## The carry components (stage W-b): bodies through `Nat`, in the equations' own form -/

/-- The low word of `a + b + [c ≠ 0]`. -/
def addLo (a b c : UInt64) : UInt64 :=
  UInt64.ofNat (Nat.mod (Nat.add (Nat.add a.toNat b.toNat) (Nat.sub 1 (Nat.sub 1 c.toNat))) (2 ^ 64))

/-- The carry out of `a + b + [c ≠ 0]`. -/
def addOut (a b c : UInt64) : UInt64 :=
  UInt64.ofNat (Nat.div (Nat.add (Nat.add a.toNat b.toNat) (Nat.sub 1 (Nat.sub 1 c.toNat))) (2 ^ 64))

/-- The low word of `a - b - [c ≠ 0]`. -/
def subLo (a b c : UInt64) : UInt64 :=
  UInt64.ofNat (Nat.mod (Nat.sub (Nat.add (2 ^ 64) a.toNat) (Nat.add b.toNat (Nat.sub 1 (Nat.sub 1 c.toNat))))
    (2 ^ 64))

/-- The borrow out of `a - b - [c ≠ 0]`. -/
def subOut (a b c : UInt64) : UInt64 :=
  UInt64.ofNat (Nat.sub 1 (Nat.div (Nat.sub (Nat.add (2 ^ 64) a.toNat)
    (Nat.add b.toNat (Nat.sub 1 (Nat.sub 1 c.toNat)))) (2 ^ 64)))

/-- `addLo` with its carry first: the carry operand in another position. -/
def addLoCarryFirst (c a b : UInt64) : UInt64 := addLo a b c

theorem addLo_eqn (x y c : Nat) : addLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat (Nat.mod (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
        (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616)) := rfl

theorem addOut_eqn (x y c : Nat) : addOut (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat (Nat.div (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
        (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616)) := rfl

theorem subLo_eqn (x y c : Nat) : subLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat (Nat.mod (Nat.sub (Nat.add (nat_lit 18446744073709551616)
      (Nat.mod x (nat_lit 18446744073709551616))) (Nat.add (Nat.mod y (nat_lit 18446744073709551616))
        (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1) (Nat.mod c (nat_lit 18446744073709551616))))))
      (nat_lit 18446744073709551616)) := rfl

theorem subOut_eqn (x y c : Nat) : subOut (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat (Nat.sub (nat_lit 1) (Nat.div (Nat.sub (Nat.add (nat_lit 18446744073709551616)
      (Nat.mod x (nat_lit 18446744073709551616))) (Nat.add (Nat.mod y (nat_lit 18446744073709551616))
        (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1) (Nat.mod c (nat_lit 18446744073709551616))))))
      (nat_lit 18446744073709551616))) := rfl

/-- Near miss: the two addends in the other order on the left. -/
theorem addLo_eqn_swapped (x y c : Nat) : addLo (UInt64.ofNat y) (UInt64.ofNat x) (UInt64.ofNat c) =
    UInt64.ofNat (Nat.mod (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
        (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616)) := by
  rw [addLo_eqn]
  exact congrArg (fun n => UInt64.ofNat (Nat.mod (Nat.add n (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
    (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616))) (Nat.add_comm _ _)

/-- Near miss: the carry operand in the first position (`addLoCarryFirst`'s true equation). -/
theorem addLoCarryFirst_eqn (c x y : Nat) :
    addLoCarryFirst (UInt64.ofNat c) (UInt64.ofNat x) (UInt64.ofNat y) =
    UInt64.ofNat (Nat.mod (Nat.add (Nat.add (Nat.mod x (nat_lit 18446744073709551616))
      (Nat.mod y (nat_lit 18446744073709551616))) (Nat.sub (nat_lit 1) (Nat.sub (nat_lit 1)
        (Nat.mod c (nat_lit 18446744073709551616))))) (nat_lit 18446744073709551616)) := rfl

/-- Near miss: `addLo`'s equation written with notation. -/
theorem addLo_eqn_notation (x y c : Nat) : addLo (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat c) =
    UInt64.ofNat ((x % 2 ^ 64 + y % 2 ^ 64 + (1 - (1 - c % 2 ^ 64))) % 2 ^ 64) := rfl

end StatementWords

open StatementWords in
/-- `op`: 0 `mulHi`, 1 `mulHiRev`, 2 `mulLo`, 3 `mulHi32`, on `x` and `y` reduced to words; 4
`addLo`, 5 `addOut`, 6 `subLo`, 7 `subOut`, 8 `addLoCarryFirst` on `x`, `y` and the carry `c`. -/
def StatementWords.entry (op x y c : Nat) : Nat :=
  let a := UInt64.ofNat x
  let b := UInt64.ofNat y
  let k := UInt64.ofNat c
  if op == 0 then (mulHi a b).toNat
  else if op == 1 then (mulHiRev a b).toNat
  else if op == 2 then (mulLo a b).toNat
  else if op == 3 then (mulHi32 (UInt32.ofNat x) (UInt32.ofNat y)).toNat
  else if op == 4 then (addLo a b k).toNat
  else if op == 5 then (addOut a b k).toNat
  else if op == 6 then (subLo a b k).toNat
  else if op == 7 then (subOut a b k).toNat
  else if op == 8 then (addLoCarryFirst k a b).toNat
  else 0
