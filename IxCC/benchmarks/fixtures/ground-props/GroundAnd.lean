/-! # Grounding fixture `ground-props/GroundAnd`: propositions decided in executable code

A program for the grounded verifier's `proj` conjunct (IxMP lane R, task 3; harness
`ixmp-ground`). It decides a conjunction with a proof binder (`if h : _ ∧ _`, whose two halves index
an array), a conjunction without one, a biconditional and a disjunction. The decisions reach the
constructors `And.intro` and `Iff.intro` (through `instDecidableAnd`, `instDecidableIff`), which
the `proj` conjunct used to refuse because `And` and `Iff` are propositions; every field of both is
a proof, so `Ix.Kernel.ProjLaw` reads their fields at every level and the conjunct now accepts them.
`Or` has two constructors and was never refused.

`entry op x y n`: the array `#[0, 1, …, n - 1]`; op 0 adds its entries at `x` and `y` when both are
in range (else 0), op 1 is `1` when `x < n` and `y < n`, op 2 is `1` when `x < y ↔ y > x` (always),
op 3 is `1` when `x < n` or `y < n`, op 4 is `1` (a decision of `x = x ↔ x = x` that builds `Iff.intro`). -/
namespace GroundAnd

def pick (a : Array Nat) (i j : Nat) : Nat :=
  if h : i < a.size ∧ j < a.size then a[i]'h.1 + a[j]'h.2 else 0

def both (x y n : Nat) : Nat :=
  if x < n ∧ y < n then 1 else 0

def iff (x y : Nat) : Nat :=
  if (x < y ↔ y > x) then 1 else 0

def either (x y n : Nat) : Nat :=
  if x < n ∨ y < n then 1 else 0

/-- A decision of a biconditional that builds its proof (`Iff.intro` in the closure). -/
def iffSelf (x : Nat) : Decidable (x = x ↔ x = x) := isTrue ⟨id, id⟩

end GroundAnd

def entry (op x y n : Nat) : Nat :=
  let a := (List.range n).toArray
  match op with
  | 0 => GroundAnd.pick a x y
  | 1 => GroundAnd.both x y n
  | 2 => GroundAnd.iff x y
  | 3 => GroundAnd.either x y n
  | 4 => match GroundAnd.iffSelf x with
    | isTrue _ => 1
    | isFalse _ => 0
  | _ => 0
