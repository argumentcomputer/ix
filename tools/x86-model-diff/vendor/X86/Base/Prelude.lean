-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Boolean comparisons, for use in definitions. -/

@[expose] public section
namespace X86

/-- A decidable order, as tests that return `Bool`. -/
class Compare (α : Type) where
  lt : α → α → Bool
  le : α → α → Bool

scoped infix:50 " <ᵇ " => Compare.lt
scoped infix:50 " ≤ᵇ " => Compare.le

instance compareNat : Compare Nat := ⟨fun a b => decide (a < b), fun a b => decide (a ≤ b)⟩
instance compareInt : Compare Int := ⟨fun a b => decide (a < b), fun a b => decide (a ≤ b)⟩

attribute [default_instance] compareNat

@[simp] theorem ltb_iff {a b : Nat} : (a <ᵇ b) = true ↔ a < b := decide_eq_true_iff
@[simp] theorem leb_iff {a b : Nat} : (a ≤ᵇ b) = true ↔ a ≤ b := decide_eq_true_iff

end X86
