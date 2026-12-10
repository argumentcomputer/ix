/-!
# Standalone algebraic definitions for `IxSpec`

Minimal self-contained definitions of `Field`, `ZMod`, `Nat.Prime`, `Fact`,
`CharP`, `List.Forall₂`, and `List.dedup` so `IxSpec` needs no `Mathlib`
dependency. Computational operations on `ZMod p` (including modular inverse via
Fermat's little theorem) are real executable definitions; proof obligations for
the `Field` axioms are omitted (`sorry`).
-/

set_option warn.sorry false

/-- A commutative field with decidable-friendly standard operations. -/
class Field (F : Type u) extends
    Zero F, One F, Add F, Sub F, Mul F, Neg F, Inv F, Div F, NatCast F, IntCast F where
  add_assoc : ∀ a b c : F, a + b + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  neg_add_cancel : ∀ a : F, -a + a = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + -b
  mul_assoc : ∀ a b c : F, a * b * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ {a : F}, a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : F)⁻¹ = 0
  div_eq_mul_inv : ∀ a b : F, a / b = a * b⁻¹
  natCast_zero : ((0 : Nat) : F) = 0
  natCast_succ : ∀ n : Nat, ((n + 1 : Nat) : F) = (n : F) + 1

abbrev AddGroupWithOne (R : Type u) := Field R

instance (priority := low) [Field F] (n : Nat) : OfNat F n where
  ofNat := match n with
    | 0 => 0
    | 1 => 1
    | k => NatCast.natCast k

def Field.pow [Field F] (a : F) : Nat → F
  | 0 => 1
  | n + 1 => Field.pow a n * a

instance (priority := low) [Field F] : HPow F Nat F where
  hPow := Field.pow

/-- Standard primality on `Nat`. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Typeclass wrapper carrying a proposition `p`. -/
class Fact (p : Prop) : Prop where
  out : p

/-- Characteristic `p` of a ring/field `R`. -/
class CharP (R : Type u) [NatCast R] [Zero R] (p : Nat) : Prop where
  cast_eq_zero_iff : ∀ n : Nat, (n : R) = 0 ↔ p ∣ n

/-- Minimal `Set` / `Set.Iio` / `Set.InjOn` for `U32.Compatible` and `U64.Compatible`. -/
def Set (α : Type u) := α → Prop
def Set.Iio [LT α] (a : α) : Set α := fun x => x < a
def Set.InjOn (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃x₁⦄, s x₁ → ∀ ⦃x₂⦄, s x₂ → f x₁ = f x₂ → x₁ = x₂

/-- Integers modulo `n` (`Int` for `n = 0`, `Fin (n + 1)` for `n + 1`). -/
def ZMod : Nat → Type
  | 0 => Int
  | n + 1 => Fin (n + 1)

namespace ZMod

def val : {n : Nat} → ZMod n → Nat
  | 0, a => Int.natAbs a
  | _ + 1, a => Fin.val a

instance : (n : Nat) → DecidableEq (ZMod n)
  | 0 => inferInstanceAs (DecidableEq Int)
  | n + 1 => inferInstanceAs (DecidableEq (Fin (n + 1)))

instance : (n : Nat) → BEq (ZMod n)
  | 0 => inferInstanceAs (BEq Int)
  | n + 1 => inferInstanceAs (BEq (Fin (n + 1)))

instance : (n : Nat) → Repr (ZMod n)
  | 0 => inferInstanceAs (Repr Int)
  | n + 1 => inferInstanceAs (Repr (Fin (n + 1)))

instance : (n : Nat) → Inhabited (ZMod n)
  | 0 => ⟨(0 : Int)⟩
  | n + 1 => ⟨⟨0, Nat.zero_lt_succ n⟩⟩

instance : (n : Nat) → Zero (ZMod n)
  | 0 => ⟨(0 : Int)⟩
  | n + 1 => ⟨⟨0, Nat.zero_lt_succ n⟩⟩

instance : (n : Nat) → One (ZMod n)
  | 0 => ⟨(1 : Int)⟩
  | n + 1 => ⟨⟨1 % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance : (n : Nat) → NatCast (ZMod n)
  | 0 => ⟨fun k => (k : Int)⟩
  | n + 1 => ⟨fun k => ⟨k % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance : (n : Nat) → IntCast (ZMod n)
  | 0 => ⟨id⟩
  | n + 1 => ⟨fun k =>
      let m := n + 1
      let r := ((k % (m : Int)) + (m : Int)) % (m : Int)
      ⟨r.toNat % m, Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance {n : Nat} (k : Nat) : OfNat (ZMod n) k := ⟨NatCast.natCast k⟩

instance : (n : Nat) → Add (ZMod n)
  | 0 => ⟨Int.add⟩
  | n + 1 => ⟨fun a b => ⟨(a.val + b.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance : (n : Nat) → Mul (ZMod n)
  | 0 => ⟨Int.mul⟩
  | n + 1 => ⟨fun a b => ⟨(a.val * b.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance : (n : Nat) → Neg (ZMod n)
  | 0 => ⟨Int.neg⟩
  | n + 1 => ⟨fun a => ⟨((n + 1) - a.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance : (n : Nat) → Sub (ZMod n)
  | 0 => ⟨Int.sub⟩
  | n + 1 => ⟨fun a b => ⟨(a.val + (n + 1) - b.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

/-- Binary modular exponentiation `base ^ exp % m`. -/
def powMod (base exp m : Nat) : Nat :=
  go (base % m) exp 1
where
  go (b e acc : Nat) : Nat :=
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      go ((b * b) % m) (e / 2) acc'
  termination_by e

/-- Multiplicative inverse on `ZMod p` (exact for prime `p` via Fermat's little theorem). -/
instance : (n : Nat) → Inv (ZMod n)
  | 0 => ⟨fun _ => (0 : Int)⟩
  | n + 1 => ⟨fun a =>
      if a.val = 0 then ⟨0, Nat.zero_lt_succ n⟩
      else ⟨powMod a.val (n - 1) (n + 1) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩⟩

instance (n : Nat) : Div (ZMod n) := ⟨fun a b => a * b⁻¹⟩

instance (p : Nat) [Fact (Nat.Prime p)] : Field (ZMod p) where
  add_assoc := sorry
  add_comm := sorry
  zero_add := sorry
  neg_add_cancel := sorry
  sub_eq_add_neg := sorry
  mul_assoc := sorry
  mul_comm := sorry
  one_mul := sorry
  left_distrib := sorry
  zero_ne_one := sorry
  mul_inv_cancel := sorry
  inv_zero := sorry
  div_eq_mul_inv := sorry
  natCast_zero := sorry
  natCast_succ := sorry

instance (p : Nat) : CharP (ZMod p) p where
  cast_eq_zero_iff := sorry

end ZMod

namespace List

/-- Pointwise relation between two lists of equal length. -/
inductive Forall₂ {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {l₁ : List α} {l₂ : List β} :
      R a b → Forall₂ R l₁ l₂ → Forall₂ R (a :: l₁) (b :: l₂)

/-- Remove duplicate elements from a list, keeping the last occurrence (as in Mathlib). -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

end List

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error e₁, .error e₂ =>
      if h : e₁ = e₂ then isTrue (congrArg Except.error h)
      else isFalse fun heq => h (Except.error.inj heq)
  | .ok a₁, .ok a₂ =>
      if h : a₁ = a₂ then isTrue (congrArg Except.ok h)
      else isFalse fun heq => h (Except.ok.inj heq)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)
