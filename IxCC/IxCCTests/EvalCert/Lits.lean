import Lean

/-! # `nat_lits%[…]`: a list of raw `Nat` literals with no `let`

`[a, b, …]` with 32 or more elements elaborates through `%[… | …]`, which splits
the list with `let`s (`Init/NotationExtra.lean`), so its body is not in normal
form. An `Eval` claim compares the input's normal form with the output's body
structurally, without reducing the output: such an output is refused even when
its value is right. `nat_lits%[n₀, n₁, …]` elaborates directly to
`List.cons Nat (lit n₀) (List.cons Nat (lit n₁) … List.nil)`: raw literals, no
`OfNat`, no `let`, built iteratively (no recursion on the list's length). -/

namespace IxCCTests.EvalCert.Lits

open Lean Elab Term

syntax (name := natLits) "nat_lits%[" num,* "]" : term

@[term_elab natLits] def elabNatLits : TermElab := fun stx _ => do
  let nums := stx[1].getSepArgs.map fun s => s.isNatLit?.getD 0
  let nat := Expr.const ``Nat []
  return nums.foldr (init := mkApp (Expr.const ``List.nil [Level.zero]) nat) fun n acc =>
    mkApp3 (Expr.const ``List.cons [Level.zero]) nat (mkRawNatLit n) acc

end IxCCTests.EvalCert.Lits
