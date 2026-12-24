/-!
# Adversarial Structural-Type Mismatch Control (`BadConsumer.lean`)

Defines `BadMod.BadExpr` with only TWO constructors (`lit | neg`), yielding a **different**
256-bit Ixon v5 `typeAddr` from `ProdMod.Expr` / `ConsMod.Arith`. Passing a `ProdMod.Expr`
frozen arena to `BadMod.evalBad` MUST be rejected fail-closed by verified
`MonitorState.step (.spawnEntry ...)` before a single instruction of `evalBad` runs!
-/

namespace BadMod

inductive BadExpr where
  | lit (n : UInt64)
  | neg (a : BadExpr)

private def evalBadU64 : BadExpr → UInt64
  | BadExpr.lit n => n
  | BadExpr.neg a => 0 - evalBadU64 a

def evalBad (e : BadExpr) : Nat :=
  (evalBadU64 e).toNat

end BadMod
