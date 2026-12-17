import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.Semantics

/-! # The big-`Nat` gate bounds call targets (`IxCCTests.Own.Plain.NatCtorFreeTests`)

`Cfg.Rc.step` runs an instruction `x := f(args)` with `f` at the program size plus 2 (or plus 3) and
marker-shaped arguments as a reset (reuse) marker, whose constructor index may name `Nat.succ`'s
row. The gate in the big-`Nat` mode refuses a body with a call outside the program
(`Cfg.Rc.codeCallsBelow`, a conjunct of `Cfg.Rc.noNatCtor`). The ownership checker refuses such a
call in either mode already, through the Fir program's scope check (`Own.Plain.programDomain`); the
mode's own check is what `Cfg.Rc.cfgFree_of_gate` reads. A body calling a function of the program
is accepted in both modes. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.NatCtorFreeTests

open IxCC IxCC.Own.Plain

private def boolFalseKey : Key.CtorKey := .src 990
private def boolTrueKey : Key.CtorKey := .src 991
private def pairKey : Key.CtorKey := .src 992
private def natZeroKey : Key.CtorKey := .src 993
private def natSuccKey : Key.CtorKey := .src 994

private def ctors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := pairKey, tag := 0, arity := 2 },
    { key := natZeroKey, tag := 0, arity := 0 },
    { key := natSuccKey, tag := 1, arity := 1 } ]

private def known : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey,
    natZero := some natZeroKey, natSucc := some natSuccKey }

private def one (body : Fir.Code) : Fir.Program :=
  { funs := Src.NatMap.ofDense
      [{ key := .const 960 [], params := [(0, .tobj)], body, vars := 2, joins := 0 }]
    size := 1, exports := [0], ctors, known }

/-- `Nat.succ`'s row is the marker index 1 (`Cfg.Rc.heapCtorAt`). -/
example : Cfg.Rc.heapCtorAt ctors 1 = Fir.CtorInfo.ofKey ctors natSuccKey := rfl

/-- `x := g(a, 1, 0, 0)` with `g` the program size plus 2: a reset marker's shape, naming
`Nat.succ`'s row. -/
private def markerBody : Code :=
  .bind 1 (.call 3 [.var 0, .lit (.nat 1), .lit (.nat 0), .lit (.nat 0)]) (.ret (.var 1))

private def markerCall : Fir.Program :=
  one (.bind 1 (.call 3 [.var 0, .lit (.nat 1), .lit (.nat 0), .lit (.nat 0)]) (.ret (.var 1)))

/-- `f a := f(a)`: a call of the program's own function. -/
private def selfCall : Fir.Program :=
  one (.bind 1 (.call 0 [.var 0]) (.ret (.var 1)))

private def gate (nc : Bool) (F : Fir.Program) : Bool :=
  let bodies := Live.liveMap F nc
  match Cfg.Rc.generate F bodies with
  | some P => Cfg.Rc.checkScopedProgramN nc F bodies P
  | none => false

/-! ## The check -/

#guard !Cfg.Rc.codeCallsBelow 1 markerBody
#guard Cfg.Rc.codeCallsBelow 4 markerBody
#guard !Cfg.Rc.noNatCtor markerCall (Src.NatMap.ofDense [markerBody])
#guard Cfg.Rc.noNatCtor selfCall (Live.liveMap selfCall true)

/-! ## The gates -/

#guard !gate true markerCall
#guard !gate false markerCall
#guard gate false selfCall
#guard gate true selfCall

end IxCCTests.Own.Plain.NatCtorFreeTests
