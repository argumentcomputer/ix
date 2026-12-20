module

public section

namespace Ix.Kernel.Admission

/-- A bind whose first action accepts. -/
theorem bind_ok {ε α β : Type} {m : Except ε α} {k : α → Except ε β} {r : β}
    (h : (m >>= k) = .ok r) : ∃ a, m = .ok a ∧ k a = .ok r := by
  cases m with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-- A bind after an accepting action is its continuation. -/
theorem bind_of_ok {ε α β : Type} {m : Except ε α} {a : α} (h : m = .ok a) (k : α → Except ε β) :
    (m >>= k) = k a := by
  rw [h]
  rfl

end Ix.Kernel.Admission
