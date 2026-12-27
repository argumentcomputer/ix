/-!
# Pure-Lean Typed AST Producer SIP (`ExprProducer.lean`)

Independently compiled via `ix compile` -> replay-verified `ixcc` -> `ixos-compile pack`
as an `EntryKind.pure` `.ixsip` binary (ZERO C compiler!).

Defines `ProdMod.Expr` (`lit | add | mul`). Note that `ExprConsumer.lean` defines a
**completely separate** inductive `ConsMod.Arith` (`num | plus | times`) with different
module, type, and constructor names—yet both compile to the **exact same 256-bit
α-invariant Ixon v5 `typeAddr`**, allowing zero-copy raw heap pointer sharing across SIPs!
-/

namespace ProdMod

inductive Expr where
  | lit (n : UInt64)
  | add (a b : Expr)
  | mul (a b : Expr)

private def buildExprU64 (depth : UInt64) : Expr :=
  match _ : depth.toNat with
  | 0 => Expr.lit 1
  | _ + 1 =>
    let next := depth - 1
    let sub := buildExprU64 next
    Expr.add (Expr.mul sub (Expr.lit 2)) (Expr.lit depth)
termination_by depth.toNat
decreasing_by
  have hle : (1 : UInt64) ≤ depth := by
    change (1 : UInt64).toNat ≤ depth.toNat
    simp; omega
  have hsub : (depth - 1).toNat = depth.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le depth 1 hle]
    simp
  omega

/-- Construct a real Lean `Expr` AST on the SIP's 64 KiB `IxCC` heap slab.
`eval(buildExpr 5) = 89`; `eval(double(buildExpr 5)) = 2954`. -/
def buildExpr (n : Nat) : Expr :=
  buildExprU64 n.toUInt64

end ProdMod
