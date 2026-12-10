import IxCC.Lam.Erase.Proof.Correct

set_option autoImplicit false

namespace IxCC.AiurBackend.Compose

open IxCC.Lam.Erase.Proof (CheckedProgram)

/-- **The source is stuck at no clock on input `i`.** -/
def NeverStuck (s : CheckedProgram) (i : Nat × List Nat) : Prop :=
  ∀ k, Sem.Lang.run s i k ≠ .stuck

end IxCC.AiurBackend.Compose
