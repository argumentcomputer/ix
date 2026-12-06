import IxMP.Spec.Ops
import IxCC.Lam.Syntax

/-!
# The operation table and the compiler's primitives (`IxMP.Bridge.Prim`)

`IxMP.Spec.NatOp.sem` gives each operation Lean's own function. The compiler gives each `Nat`
primitive its meaning on literals twice: `IxCC.Src.PrimOp.eval2` (the source evaluator) and
`IxCC.Lam.Prim.sem` (every evaluator from Lam to Fir, defined through `eval2`). These are the same
functions, edge cases included (division and remainder by zero, the right shift written with
`log2`, the left shift as a product): `sem_eq_lamPrim` and `sem_eq_srcPrim`. Every `Nat` primitive
of the compiler is in the table (`lamPrim?_onto`); `log2` is the only operation of the table the
compiler has no primitive for, and `blt` has none at Src (it is introduced by a proved rewrite at
Lam).

This module imports the compiler, so it is not part of `IxMP.Spec`.
-/

set_option autoImplicit false

namespace IxMP.Bridge

open IxMP.Spec

/-- A result of the table as a result of the compiler's evaluators. -/
def NatResult.toSrc : NatResult → IxCC.Src.PrimResult
  | .nat n => .nat n
  | .bool b => .bool b

/-- The compiler's evaluator primitive of each operation (`log2` has none). -/
def lamPrim? : NatOp → Option IxCC.Lam.Prim
  | .add => some .natAdd | .sub => some .natSub | .pred => some .natPred | .mul => some .natMul
  | .div => some .natDiv | .mod => some .natMod | .pow => some .natPow | .gcd => some .natGcd
  | .beq => some .natBeq | .ble => some .natBle | .blt => some .natBlt | .land => some .natLand
  | .lor => some .natLor | .xor => some .natXor | .shiftLeft => some .natShl
  | .shiftRight => some .natShr | .log2 => none

/-- The source evaluator's primitive of each operation (`blt` and `log2` have none). -/
def srcPrim? : NatOp → Option IxCC.Src.PrimOp
  | .add => some .add | .sub => some .sub | .pred => some .pred | .mul => some .mul
  | .div => some .div | .mod => some .mod | .pow => some .pow | .gcd => some .gcd
  | .beq => some .beq | .ble => some .ble | .land => some .land | .lor => some .lor
  | .xor => some .xor | .shiftLeft => some .shiftLeft | .shiftRight => some .shiftRight
  | .blt => none | .log2 => none

theorem div_eq_eval (a b : Nat) : (if b == 0 then 0 else a / b) = a / b := by
  by_cases h : b = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h), h, Nat.div_zero]
  · rw [ite_eq_right (fun hc => h (beq_iff_eq.mp hc))]

theorem mod_eq_eval (a b : Nat) : (if b == 0 then a else a % b) = a % b := by
  by_cases h : b = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h), h, Nat.mod_zero]
  · rw [ite_eq_right (fun hc => h (beq_iff_eq.mp hc))]

theorem shiftRight_eq_eval (a b : Nat) : (if a.log2 < b then 0 else a / 2 ^ b) = a >>> b := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : a.log2 < b
  · rw [ite_eq_left h]
    by_cases h0 : a = 0
    · rw [h0, Nat.zero_div]
    · exact (Nat.div_eq_of_lt ((Nat.log2_lt h0).mp h)).symm
  · rw [ite_eq_right h]

theorem shiftLeft_eq_eval (a b : Nat) : a * 2 ^ b = a <<< b := (Nat.shiftLeft_eq a b).symm

/-- **The table agrees with the compiler's evaluators** on every argument list, for every
operation the compiler has a primitive for. -/
theorem sem_eq_lamPrim (op : NatOp) (p : IxCC.Lam.Prim) (h : lamPrim? op = some p)
    (ns : List Nat) : (op.sem ns).map NatResult.toSrc = p.sem ns := by
  cases op <;> simp only [lamPrim?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    first
    | rfl
    | (show some (IxCC.Src.PrimResult.nat (a / b)) = some (.nat (if b == 0 then 0 else a / b))
       rw [div_eq_eval])
    | (show some (IxCC.Src.PrimResult.nat (a % b)) = some (.nat (if b == 0 then a else a % b))
       rw [mod_eq_eval])
    | (show some (IxCC.Src.PrimResult.nat (a >>> b)) =
         some (.nat (if a.log2 < b then 0 else a / 2 ^ b))
       rw [shiftRight_eq_eval])
    | (show some (IxCC.Src.PrimResult.nat (a <<< b)) = some (.nat (a * 2 ^ b))
       rw [shiftLeft_eq_eval])

/-- **The table agrees with the source evaluator's primitives.** -/
theorem sem_eq_srcPrim (op : NatOp) (o : IxCC.Src.PrimOp) (h : srcPrim? op = some o)
    (ns : List Nat) : (op.sem ns).map NatResult.toSrc = o.evalLits ns := by
  cases op <;> simp only [srcPrim?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    first
    | rfl
    | (show some (IxCC.Src.PrimResult.nat (a / b)) = some (.nat (if b == 0 then 0 else a / b))
       rw [div_eq_eval])
    | (show some (IxCC.Src.PrimResult.nat (a % b)) = some (.nat (if b == 0 then a else a % b))
       rw [mod_eq_eval])
    | (show some (IxCC.Src.PrimResult.nat (a >>> b)) =
         some (.nat (if a.log2 < b then 0 else a / 2 ^ b))
       rw [shiftRight_eq_eval])
    | (show some (IxCC.Src.PrimResult.nat (a <<< b)) = some (.nat (a * 2 ^ b))
       rw [shiftLeft_eq_eval])

/-- **Every `Nat` primitive of the compiler is in the table.** -/
theorem lamPrim?_onto (p : IxCC.Lam.Prim) (hw : p.isWord = false) (ha : p.isArr = false) :
    ∃ op, lamPrim? op = some p := by
  cases p with
  | natAdd => exact ⟨.add, rfl⟩
  | natSub => exact ⟨.sub, rfl⟩
  | natMul => exact ⟨.mul, rfl⟩
  | natDiv => exact ⟨.div, rfl⟩
  | natMod => exact ⟨.mod, rfl⟩
  | natPow => exact ⟨.pow, rfl⟩
  | natGcd => exact ⟨.gcd, rfl⟩
  | natBeq => exact ⟨.beq, rfl⟩
  | natBle => exact ⟨.ble, rfl⟩
  | natLand => exact ⟨.land, rfl⟩
  | natLor => exact ⟨.lor, rfl⟩
  | natXor => exact ⟨.xor, rfl⟩
  | natShl => exact ⟨.shiftLeft, rfl⟩
  | natShr => exact ⟨.shiftRight, rfl⟩
  | natPred => exact ⟨.pred, rfl⟩
  | natBlt => exact ⟨.blt, rfl⟩
  | word w o => cases hw
  | arr o => cases ha

end IxMP.Bridge
