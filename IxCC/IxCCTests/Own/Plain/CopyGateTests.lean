import IxCC.Own.Plain.FirOpt
import IxCC.Recheck.DefAsserts

/-! # The FIR copy gate and `DefAsserts.checkFirInline` (`IxCCTests.Own.Plain.CopyGateTests`)

An unasserted root (constant 950) calls a small helper (constant 951) twice. With no
assertions the inliner copies the helper into the root at both sites. With `@[no_rc]` on the
helper the copy gate keeps both calls, and the helper is checked in its own body. The checker
refuses the program in which one site was inlined and the other kept: that program still calls
the helper, so a check that asked only for some remaining call would accept an unchecked copy. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.CopyGateTests

open IxCC IxCC.Fir IxCC.Own.Plain

private def root : Fir.Fun :=
  { key := .const 950 [], params := [(0, .tobj)],
    body := .bind 1 (.call 1 [.var 0]) (.bind 2 (.call 1 [.var 1]) (.ret (.var 2))), vars := 3 }

private def helper : Fir.Fun :=
  { key := .const 951 [], params := [(0, .tobj)],
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)), vars := 2 }

private def twice : Fir.Program :=
  { funs := Src.NatMap.ofDense [root, helper], size := 2, exports := [0], ctors := [],
    known := default }

private def noRcHelper : CopyGate.Gate := (Src.NatMap.leaf : CopyGate.Gate).insert 951 { alloc := .noRc }

private def noRcBoth : CopyGate.Gate := noRcHelper.insert 950 { alloc := .noAlloc }

private def callsIntoHelper (P : Fir.Program) : Nat :=
  Recheck.DefAsserts.firFunCallsInto P 951 0

/-! ## The gate -/

#guard CopyGate.mayCopy noRcHelper (.const 951 []) (.const 950 []) == false
#guard CopyGate.mayCopy noRcBoth (.const 951 []) (.const 950 []) == true
#guard CopyGate.mayCopy noRcHelper (.const 950 []) (.const 951 []) == true
#guard (CopyGate.denied noRcHelper twice (.const 951 [])).contains 0 == true
#guard (CopyGate.denied noRcBoth twice (.const 951 [])).contains 0 == false

-- No assertions: both call sites are inlined (`SmallInline`, and the whole pipeline).
#guard callsIntoHelper (SmallInline.run .leaf twice) == 0
#guard callsIntoHelper (FirOpt.run .leaf twice) == 0

-- `@[no_rc]` helper, unasserted root: both call sites stay.
#guard callsIntoHelper (SmallInline.run noRcHelper twice) == 2
#guard callsIntoHelper (FirOpt.run noRcHelper twice) == 2

-- A root whose assertions subsume the helper's receives the copies.
#guard callsIntoHelper (FirOpt.run noRcBoth twice) == 0

-- Same results under the gate.
#guard match Fir.run (FirOpt.run noRcHelper twice) 40 0 [.lit (.nat 4)],
             Fir.run twice 40 0 [.lit (.nat 4)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 6)
  | _, _ => false

/-! ## The checker -/

/-- `twice` after an inliner that copied the first call site and kept the second. -/
private def halfInlined : Fir.Program :=
  { twice with
    funs := Src.NatMap.ofDense [
      { root with
        body := .bind 3 (.prim .natAdd [.var 0, .lit (.nat 1)])
          (.bind 2 (.call 1 [.var 3]) (.ret (.var 2))), vars := 4 },
      helper] }

private def ctxOf (post : Fir.Program) : Recheck.DefAsserts.CheckCtx :=
  { cfg := default, lir := default, frames := [], firOpt := some (some twice, post) }

private def refusedInline (r : Except Recheck.Err Unit) : Bool :=
  match r with
  | .error e => e.code == "assert.inline"
  | .ok () => false

-- The half-inlined program still calls the helper once, and is refused.
#guard callsIntoHelper halfInlined == 1
#guard refusedInline (Recheck.DefAsserts.checkFirInline (ctxOf halfInlined) noRcHelper)

-- Fully inlined: refused.
#guard refusedInline
  (Recheck.DefAsserts.checkFirInline (ctxOf (FirOpt.run .leaf twice)) noRcHelper)

-- What the gated pipeline produces: accepted.
#guard (Recheck.DefAsserts.checkFirInline (ctxOf (FirOpt.run noRcHelper twice)) noRcHelper).isOk

-- A subsuming root may hold the copies: accepted.
#guard (Recheck.DefAsserts.checkFirInline (ctxOf (FirOpt.run noRcBoth twice)) noRcBoth).isOk

end IxCCTests.Own.Plain.CopyGateTests
