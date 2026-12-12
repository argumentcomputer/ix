import IxCC.Ground.StrictCheck

/-! # The strict `let` check on a planted dead `let`

`let x := v; 0` against the stored ζ-reduct `0`: the `let` is dead (`zcopy` finds no copy) and
relevant, so strict mode asks that `v` be inert.

* **hostile**: `v` is an out-of-range array read, `getElem! a 99` (an application: it may call
  `Array.getInternal` out of range). Refused on both walks.
* **positive**: `v` is a literal. Accepted on both walks.
* **control**: the same hostile `let` irrelevant at every instance (a type) is never evaluated and
  is not asked anything. -/

namespace IxCCTests.Fences.StrictLets

open IxCC.Src (Term)
open IxCC.Grounding

/-- `getElem! a 99`, with `getElem!` some constant and `a` the enclosing binder. -/
def oobRead : Term :=
  .app (.app (.const 3 []) (.var 0) .strict .rel) (.natLit 99) .strict .rel

def deadLet (r : IxCC.Src.Rel) (v : Term) : Term :=
  .letE false default r (.natLit 0) v (.natLit 0)

def stored : KExpr := .lit (.natVal 0)

#guard strictPairB default (deadLet .rel oobRead) stored == false
#guard strictPairLB default (deadLet .rel oobRead) stored == false
#guard (strictDeads (deadLet .rel oobRead) stored).length == 1

#guard strictPairB default (deadLet .rel (.natLit 7)) stored
#guard strictPairLB default (deadLet .rel (.natLit 7)) stored

#guard strictPairB default (deadLet .type oobRead) stored
#guard (strictDeads (deadLet .type oobRead) stored).isEmpty

end IxCCTests.Fences.StrictLets
