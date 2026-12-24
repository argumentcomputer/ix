/-! K3 `deriv`: symbolic differentiation and algebraic simplification over a
recursive expression AST (Perceus / Koka / OCaml / CakeML benchmark).

Differentiates `x^x` `n` times with bottom-up algebraic simplification
(`mkAdd`, `mkMul`, `mkPow`, `mkLn`) and returns the AST node count of the
resulting expression. Pure total Lean 4 with non-negative `Nat` constants. -/

namespace DerivBench

inductive Expr where
  | val : Nat → Expr
  | var : Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → Expr → Expr
  | ln  : Expr → Expr
  | inv : Expr → Expr

def mkAdd : Expr → Expr → Expr
  | .val 0, b => b
  | a, .val 0 => a
  | .val a, .val b => .val (a + b)
  | a, b => .add a b

def mkMul : Expr → Expr → Expr
  | .val 0, _ => .val 0
  | _, .val 0 => .val 0
  | .val 1, b => b
  | a, .val 1 => a
  | .val a, .val b => .val (a * b)
  | a, b => .mul a b

def mkPow : Expr → Expr → Expr
  | _, .val 0 => .val 1
  | e, .val 1 => e
  | .val 0, _ => .val 0
  | .val 1, _ => .val 1
  | a, b => .pow a b

def mkLn : Expr → Expr
  | .val 1 => .val 0
  | e => .ln e

def mkInv : Expr → Expr
  | .val 1 => .val 1
  | e => .inv e

def deriv : Expr → Expr
  | .val _ => .val 0
  | .var => .val 1
  | .add f g => mkAdd (deriv f) (deriv g)
  | .mul f g => mkAdd (mkMul f (deriv g)) (mkMul g (deriv f))
  | .pow f g =>
    mkMul (mkPow f g)
      (mkAdd (mkMul (mkMul g (deriv f)) (mkInv f)) (mkMul (mkLn f) (deriv g)))
  | .ln f => mkMul (deriv f) (mkInv f)
  | .inv f => mkMul (deriv f) (mkInv (mkMul f f))

def count : Expr → Nat
  | .val _ => 1
  | .var => 1
  | .add f g => 1 + count f + count g
  | .mul f g => 1 + count f + count g
  | .pow f g => 1 + count f + count g
  | .ln f => 1 + count f
  | .inv f => 1 + count f

def nestDeriv : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => nestDeriv n (deriv e)

end DerivBench

/-- The pure benchmark entry: AST node count of `d^n/dx^n (x^x)`. -/
def entry (n : Nat) : Nat :=
  DerivBench.count (DerivBench.nestDeriv n (.pow .var .var))

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: deriv N"; pure 1
