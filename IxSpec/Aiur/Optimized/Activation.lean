import Aiur.Algebra
import Aiur.Optimized.PhysicalSemantics

/-!
An activation pass for the final physical circuit. It preserves every active
row and makes the all-zero row silent padding, without multiplying every
constraint by another selector. This is separate from the source compiler:
its existing local-rule correctness theorem composes with `active_rule_iff`.
-/

namespace Aiur.Optimized.Activation

open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- Replace the constant term by that constant times the row selector. -/
def polynomial (selector : Nat) (p : Polynomial F) : Polynomial F :=
  Polynomial.simplify (.sub p (.mul (.const (p.denote fun _ => 0)) (.sub (.const 1) (.var selector))))

def boolean (selector : Nat) : Polynomial F :=
  .mul (.var selector) (.sub (.var selector) (.const 1))

def silent (selector : Nat) (enable : Polynomial F) : Polynomial F :=
  Polynomial.simplify (.mul (.sub (.const 1) (.var selector)) enable)

def send (selector : Nat) (s : Send F) : Send F :=
  { s with enable := polynomial selector s.enable }

def memory (selector : Nat) (m : MemoryLookup F) : MemoryLookup F :=
  { m with enable := polynomial selector m.enable }

/-- Explicit silence constraints cover arbitrary chips, including nonzero
inactive assignments. Repeated enables share a single such constraint. -/
def guards (chip : Chip F) : List (Polynomial F) :=
  ((chip.sends.map fun s => (send chip.numVars s).enable) ++
    (chip.memory.map fun m => (memory chip.numVars m).enable)).dedup

def compile (chip : Chip F) : Chip F :=
  { chip with
    numVars := chip.numVars + 1
    constraints := boolean chip.numVars ::
      chip.constraints.map (polynomial chip.numVars) ++
      (guards chip).map (silent chip.numVars)
    sends := chip.sends.map (send chip.numVars)
    memory := chip.memory.map (memory chip.numVars) }

end Aiur.Optimized.Activation
