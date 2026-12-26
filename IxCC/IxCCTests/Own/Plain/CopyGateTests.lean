import IxCC.Own.Plain.FirOpt
import IxCC.Recheck.DefAsserts
import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.Producer
import IxCC.Lir.Opt.Trace
import IxCC.Rt.Lower
import IxCCTests.GuardRunner

/-! # The FIR copy gate and `DefAsserts.checkFirInline` (`IxCCTests.Own.Plain.CopyGateTests`)

An unasserted root (constant 950) calls a small helper (constant 951) twice. With no
assertions the inliner copies the helper into the root at both sites. With `@[no_rc]` on the
helper the copy gate keeps both calls, and the helper is checked in its own body. The checker
refuses the program in which one site was inlined and the other kept: that program still calls
the helper, so a check that asked only for some remaining call would accept an unchecked copy. -/

set_option autoImplicit false

set_option compiler.extract_closed false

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

private def _guard_1 (_ : Unit) : Bool :=
  CopyGate.mayCopy noRcHelper (.const 951 []) (.const 950 []) == false
private def _guard_2 (_ : Unit) : Bool :=
  CopyGate.mayCopy noRcBoth (.const 951 []) (.const 950 []) == true
private def _guard_3 (_ : Unit) : Bool :=
  CopyGate.mayCopy noRcHelper (.const 950 []) (.const 951 []) == true
private def _guard_4 (_ : Unit) : Bool :=
  (CopyGate.denied noRcHelper twice (.const 951 [])).contains 0 == true
private def _guard_5 (_ : Unit) : Bool :=
  (CopyGate.denied noRcBoth twice (.const 951 [])).contains 0 == false

-- No assertions: both call sites are inlined (`SmallInline`, and the whole pipeline).
private def _guard_6 (_ : Unit) : Bool :=
  callsIntoHelper (SmallInline.run .leaf twice) == 0
private def _guard_7 (_ : Unit) : Bool :=
  callsIntoHelper (FirOpt.run .leaf twice) == 0

-- `@[no_rc]` helper, unasserted root: both call sites stay.
private def _guard_8 (_ : Unit) : Bool :=
  callsIntoHelper (SmallInline.run noRcHelper twice) == 2
private def _guard_9 (_ : Unit) : Bool :=
  callsIntoHelper (FirOpt.run noRcHelper twice) == 2

-- A root whose assertions subsume the helper's receives the copies.
private def _guard_10 (_ : Unit) : Bool :=
  callsIntoHelper (FirOpt.run noRcBoth twice) == 0

-- Same results under the gate.
private def _guard_11 (_ : Unit) : Bool :=
  match Fir.run (FirOpt.run noRcHelper twice) 40 0 [.lit (.nat 4)],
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
private def _guard_12 (_ : Unit) : Bool :=
  callsIntoHelper halfInlined == 1
private def _guard_13 (_ : Unit) : Bool :=
  refusedInline (Recheck.DefAsserts.checkFirInline (ctxOf halfInlined) noRcHelper)

-- Fully inlined: refused.
private def _guard_14 (_ : Unit) : Bool :=
  refusedInline
    (Recheck.DefAsserts.checkFirInline (ctxOf (FirOpt.run .leaf twice)) noRcHelper)

-- What the gated pipeline produces: accepted.
private def _guard_15 (_ : Unit) : Bool :=
  (Recheck.DefAsserts.checkFirInline (ctxOf (FirOpt.run noRcHelper twice)) noRcHelper).isOk

-- A subsuming root may hold the copies: accepted.
private def _guard_16 (_ : Unit) : Bool :=
  (Recheck.DefAsserts.checkFirInline (ctxOf (FirOpt.run noRcBoth twice)) noRcBoth).isOk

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
private def _guard_17 (_ : Unit) : Bool :=
  (lirDeny .leaf).toList.isEmpty

-- `@[no_rc]` helper: denied into the unasserted root and into the runtime procedures, but not
-- into a root whose assertions subsume it; the root's code may go anywhere.
private def _guard_18 (_ : Unit) : Bool :=
  Lir.Opt.copyDenied (lirDeny noRcHelper) 1 0
private def _guard_19 (_ : Unit) : Bool :=
  twiceLir.funcs.size > 2 && Lir.Opt.copyDenied (lirDeny noRcHelper) 1 2
private def _guard_20 (_ : Unit) : Bool :=
  !Lir.Opt.copyDenied (lirDeny noRcBoth) 1 0
private def _guard_21 (_ : Unit) : Bool :=
  !Lir.Opt.copyDenied (lirDeny noRcHelper) 0 1

-- Ungated, `Lir.Opt.run` inlines the helper into the root; gated, both calls stay.
private def _guard_22 (_ : Unit) : Bool :=
  lirCallsIntoHelper twiceLir == 2
private def _guard_23 (_ : Unit) : Bool :=
  lirCallsIntoHelper (Lir.Opt.run twiceLir) == 0
private def _guard_24 (_ : Unit) : Bool :=
  lirCallsIntoHelper (Lir.Opt.run twiceLir (lirDeny noRcHelper)) == 2
private def _guard_25 (_ : Unit) : Bool :=
  lirCallsIntoHelper (Lir.Opt.run twiceLir (lirDeny noRcBoth)) == 0

-- The certified `--opt` route replays a trace (`Lir.Opt.replayTrace deny`): the gated producer
-- keeps both calls and its trace replays under the gate; the ungated trace inlines the helper
-- into the root, and replay under the gate refuses it.
private def _guard_26 (_ : Unit) : Bool :=
  lirCallsIntoHelper (Lir.Opt.runTraced twiceLir (lirDeny noRcHelper)).1 == 2
private def _guard_27 (_ : Unit) : Bool :=
  (Lir.Opt.replayTrace (lirDeny noRcHelper) twiceLir
    (Lir.Opt.runTraced twiceLir (lirDeny noRcHelper)).2).toBool
private def _guard_28 (_ : Unit) : Bool :=
  lirCallsIntoHelper (Lir.Opt.runTraced twiceLir .leaf).1 == 0
private def _guard_29 (_ : Unit) : Bool :=
  (Lir.Opt.replayTrace .leaf twiceLir (Lir.Opt.runTraced twiceLir .leaf).2).toBool
private def _guard_30 (_ : Unit) : Bool :=
  !(Lir.Opt.replayTrace (lirDeny noRcHelper) twiceLir (Lir.Opt.runTraced twiceLir .leaf).2).toBool
private def _guard_31 (_ : Unit) : Bool :=
  (Lir.Opt.replayTrace (lirDeny noRcBoth) twiceLir (Lir.Opt.runTraced twiceLir .leaf).2).toBool


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.CopyGateTests"
  r.check "L43" (_guard_1 ())
  r.check "L44" (_guard_2 ())
  r.check "L45" (_guard_3 ())
  r.check "L46" (_guard_4 ())
  r.check "L47" (_guard_5 ())
  r.check "L50" (_guard_6 ())
  r.check "L51" (_guard_7 ())
  r.check "L54" (_guard_8 ())
  r.check "L55" (_guard_9 ())
  r.check "L58" (_guard_10 ())
  r.check "L61" (_guard_11 ())
  r.check "L86" (_guard_12 ())
  r.check "L87" (_guard_13 ())
  r.check "L90" (_guard_14 ())
  r.check "L94" (_guard_15 ())
  r.check "L97" (_guard_16 ())
  r.check "L122" (_guard_17 ())
  r.check "L126" (_guard_18 ())
  r.check "L127" (_guard_19 ())
  r.check "L128" (_guard_20 ())
  r.check "L129" (_guard_21 ())
  r.check "L132" (_guard_22 ())
  r.check "L133" (_guard_23 ())
  r.check "L134" (_guard_24 ())
  r.check "L135" (_guard_25 ())
  r.check "L140" (_guard_26 ())
  r.check "L141" (_guard_27 ())
  r.check "L143" (_guard_28 ())
  r.check "L144" (_guard_29 ())
  r.check "L145" (_guard_30 ())
  r.check "L146" (_guard_31 ())
  r.finish

end IxCCTests.Own.Plain.CopyGateTests
