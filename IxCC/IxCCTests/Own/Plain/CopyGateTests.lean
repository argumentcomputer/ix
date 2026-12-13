import IxCC.Own.Plain.FirOpt
import IxCC.Recheck.DefAsserts
import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.Producer
import IxCC.Lir.Opt.Trace
import IxCC.Rt.Lower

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

/-! ## The Lir copy gate (`Lir.Opt.run`'s `deny`, `DefAsserts.lirCopyDeny`)

The same program on the immortal route, lowered to Lir without `FirOpt`: functions 0 (root) and
1 (helper) are the Cfg functions, those after them the runtime procedures. -/

private def twiceCfg : Cfg.Program := Cfg.lower (Own.immortal twice)

private def twiceLir : Lir.Program :=
  match Rt.lower {} twiceCfg with
  | .ok l => l.program
  | .error _ => default

private def lirDeny (A : CopyGate.Gate) : Lir.Opt.CopyDeny :=
  Recheck.DefAsserts.lirCopyDeny A twiceCfg twiceLir.funcs.size

private def lirCallsIntoHelper (p : Lir.Program) : Nat :=
  match p.funcs[0]? with
  | some F => F.blocks.foldl (init := 0) fun acc b =>
      acc + b.body.foldl (init := 0) fun n s =>
        match s with | .call _ 1 _ => n + 1 | _ => n
  | none => 0

-- No assertions: nothing is denied.
#guard (lirDeny .leaf).toList.isEmpty

-- `@[no_rc]` helper: denied into the unasserted root and into the runtime procedures, but not
-- into a root whose assertions subsume it; the root's code may go anywhere.
#guard Lir.Opt.copyDenied (lirDeny noRcHelper) 1 0
#guard twiceLir.funcs.size > 2 && Lir.Opt.copyDenied (lirDeny noRcHelper) 1 2
#guard !Lir.Opt.copyDenied (lirDeny noRcBoth) 1 0
#guard !Lir.Opt.copyDenied (lirDeny noRcHelper) 0 1

-- Ungated, `Lir.Opt.run` inlines the helper into the root; gated, both calls stay.
#guard lirCallsIntoHelper twiceLir == 2
#guard lirCallsIntoHelper (Lir.Opt.run twiceLir) == 0
#guard lirCallsIntoHelper (Lir.Opt.run twiceLir (lirDeny noRcHelper)) == 2
#guard lirCallsIntoHelper (Lir.Opt.run twiceLir (lirDeny noRcBoth)) == 0

-- The certified `--opt` route replays a trace (`Lir.Opt.replayTrace deny`): the gated producer
-- keeps both calls and its trace replays under the gate; the ungated trace inlines the helper
-- into the root, and replay under the gate refuses it.
#guard lirCallsIntoHelper (Lir.Opt.runTraced twiceLir (lirDeny noRcHelper)).1 == 2
#guard (Lir.Opt.replayTrace (lirDeny noRcHelper) twiceLir
  (Lir.Opt.runTraced twiceLir (lirDeny noRcHelper)).2).toBool
#guard lirCallsIntoHelper (Lir.Opt.runTraced twiceLir .leaf).1 == 0
#guard (Lir.Opt.replayTrace .leaf twiceLir (Lir.Opt.runTraced twiceLir .leaf).2).toBool
#guard !(Lir.Opt.replayTrace (lirDeny noRcHelper) twiceLir (Lir.Opt.runTraced twiceLir .leaf).2).toBool
#guard (Lir.Opt.replayTrace (lirDeny noRcBoth) twiceLir (Lir.Opt.runTraced twiceLir .leaf).2).toBool

end IxCCTests.Own.Plain.CopyGateTests
