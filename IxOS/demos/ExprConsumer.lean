/-!
# Independently Compiled Pure-Lean Typed AST Consumer SIP (`ExprConsumer.lean`)

Compiled **completely separately** from `ExprProducer.lean` (different `.lean`, `.ixe`,
`.o`, and `.ixsip` files, ZERO C compiler!).

Defines `ConsMod.Arith` (`num | plus | times`) with completely different names from
`ProdMod.Expr` (`lit | add | mul`). Because Ixon v5 content-addresses types structurally
(α-invariantly), `ConsMod.Arith` has the **bit-for-bit identical 256-bit Ixon `typeAddr`**
as `ProdMod.Expr`, so `ixosd` hands `evalArith` and `doubleArith` the raw Lean heap pointer
allocated by `ExprProducer.lean`:
- On a `FROZEN` (`PF_R` hardware read-only) slab (`rc = INT32_MIN`), both `evalArith` and
  `doubleArith` dereference and pattern-match on the AST across cores with zero writes and
  zero copies.
- On an `OWNED` (`!` unique) slab (`rc = 0`), `doubleArith` triggers `IxCC`'s Perceus FBIP
  `reset`/`reuse`, mutating every AST node **in place** (`result_ptr == input_ptr`,
  `0` new bytes allocated!).
-/

namespace ConsMod

inductive Arith where
  | num (v : UInt64)
  | plus (x y : Arith)
  | times (x y : Arith)

private def evalArithU64 : Arith → UInt64
  | Arith.num v => v
  | Arith.plus x y => evalArithU64 x + evalArithU64 y
  | Arith.times x y => evalArithU64 x * evalArithU64 y

/-- Evaluate an `Arith` AST directly by raw Lean heap pointer (zero serialization!). -/
def evalArith (a : Arith) : Nat :=
  (evalArithU64 a).toNat

/-- Double every literal in an `Arith` AST.
- On `FROZEN` (`PF_R`, `rc < 0`): allocates a fresh doubled AST in callee's own slab.
- On `OWNED` (`!`, `rc == 0`): reuses every single cell IN PLACE via Perceus FBIP! -/
def doubleArith : Arith → Arith
  | Arith.num v => Arith.num (v + v)
  | Arith.plus x y => Arith.plus (doubleArith x) (doubleArith y)
  | Arith.times x y => Arith.times (doubleArith x) (doubleArith y)

end ConsMod
