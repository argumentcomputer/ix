/-! # Grounding fixture `ground-props/GroundExists`: an existential decided in executable code

The negative case of `GroundAnd` (IxMP lane R, task 3; harness `ixmp-ground`): a decision of an
existential that builds its proof, so `Exists.intro` is in the closure. Its first field is the witness,
a datum, not a proof: `Ix.Kernel.ProjLaw` cannot read a datum back out of a proof (where the
structure sort is zero the witness's sort is not), so the `proj` conjunct keeps refusing it.

`entry x`: `1` (the decision always holds; what matters is the constructor it builds). -/
namespace GroundExists

def isSome (n : Nat) : Decidable (∃ i, i = n) := isTrue ⟨n, rfl⟩

end GroundExists

def entry (x : Nat) : Nat :=
  match GroundExists.isSome x with
  | isTrue _ => 1
  | isFalse _ => 0
