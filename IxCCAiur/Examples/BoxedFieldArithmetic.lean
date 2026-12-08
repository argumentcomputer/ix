import IxCCAiur.BigNatLower

namespace IxCC.AiurBackend.Examples.BoxedFieldArithmetic

open BigNatLower

private def modulus : Nat := 18446744069414584321

private def helper : Fir.Fun := {
  key := .const 0 [], params := [(0, .tobj), (1, .tobj)], vars := 4
  body := .bind 2 (.prim .natAdd [.var 0, .var 1])
    (.bind 3 (.prim .natMod [.var 2, .lit (.nat modulus)]) (.ret (.var 3))) }

private def plan (input : Shape.Shape) : BigNatPlan := Id.run do
  let p : Fir.Program := {
    funs := Src.NatMap.ofDense [helper]
    size := 1
    exports := [0]
    ctors := []
    known := {} }
  let sig : Fir.Shape.FunShapes := {
    params := [input, input], ret := .nat, vars := Src.NatMap.ofDense [input, input, .nat, .nat] }
  let cert : Fir.Shape.ShapeCert := {funs := Src.NatMap.ofDense [sig]}
  let sched : Schedule.CircuitSchedule := {byFun := [(0, {intrinsic := some "field.add"})]}
  return inferBigNatPlan p cert (TypedRep.scanFeatures p) sched true

-- The sum of boxed naturals can exceed the bounded representation before reduction.
#guard let p := plan .any
       p.isBigVar 0 2 && p.isBigVar 0 3 && p.isBigRet 0
#guard (plan (.natLt 256)).isEmpty

end IxCC.AiurBackend.Examples.BoxedFieldArithmetic
