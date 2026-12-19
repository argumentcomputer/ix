import IxCCAiur.GoldilocksLimbMul
import IxCCAiur.GuessLower

/-! # Scalar and multi-limb ABIs of a Goldilocks multiplication intrinsic -/

namespace IxCC.AiurBackend.Examples.FieldIntrinsicLimbs

open BigNatLower

private def modulus : Nat := 18446744069414584321

private def mulMod : Fir.Fun := {
  key := .const 0 []
  params := [(0, .tobj), (1, .tobj)]
  vars := 4
  body := .bind 2 (.prim .natMul [.var 0, .var 1])
    (.bind 3 (.prim .natMod [.var 2, .lit (.nat modulus)]) (.ret (.var 3))) }

private def relay (n : Nat) : Fir.Fun := {
  key := .const (n+1) []
  params := mulMod.params
  vars := 2
  body := .tcall n [.var 0, .var 1] }

private def inferred (depth arg : Nat) (native : Bool) (helper := mulMod)
    (name := "field.mul") : BigNatPlan := Id.run do
  let root : Fir.Fun := {
    key := .const (depth + 1) []
    params := []
    body := .tcall depth [.lit (.nat arg), .lit (.nat 1)] }
  let fs := helper :: (List.range depth).map relay ++ [root]
  let program : Fir.Program := {
    funs := Src.NatMap.ofDense fs
    size := fs.length
    exports := [depth + 1]
    ctors := []
    known := {} }
  let shapes := fs.map fun f => ({
    params := f.params.map fun _ => .nat
    ret := .nat
    vars := Src.NatMap.ofDense (List.replicate f.vars .nat) } : Fir.Shape.FunShapes)
  let cert : Fir.Shape.ShapeCert := {funs := Src.NatMap.ofDense shapes}
  let sched : Schedule.CircuitSchedule := {byFun := [(0, {intrinsic := some name})]}
  return inferBigNatPlan program cert (TypedRep.scanFeatures program) sched native

-- A scalar native operation does not inherit the modulus literal from its unused body.
#guard (inferred 0 2 true).isEmpty

-- Even across more than 64 callers, the physical product, residue and return all stay multi-limb.
#guard let p := inferred 80 (2^56) true
       p.isBigVar 0 0 && p.isBigVar 0 2 && p.isBigVar 0 3 && p.isBigRet 0 && p.isBigRet 81

-- Without the native pass the literal in the retained source body marks the residue.
#guard let p := inferred 0 2 false
       p.isBigVar 0 3 && p.isBigRet 0

-- A leading modulus keeps the general helper live even when its parameters are scalar.
private def negMod : Fir.Fun := { mulMod with
  vars := 7
  body := .bind 2 (.prim .natMul [.var 0, .lit (.nat (2^56))])
    (.bind 3 (.prim .natAdd [.var 0, .var 2])
    (.bind 4 (.prim .natMod [.var 1, .var 0])
    (.bind 5 (.prim .natSub [.var 3, .var 4])
    (.bind 6 (.prim .natMod [.var 5, .var 0]) (.ret (.var 6)))))) }

#guard let p := inferred 0 17 true negMod "field.neg"
       p.isBigVar 0 2 && p.isBigVar 0 6 && p.isBigRet 0

#guard GoldilocksLimbMul.matchesMul mulMod
#guard !GoldilocksLimbMul.matchesMul {mulMod with body := .ret (.var 0)}
private def wrongModulus : Fir.Fun := { mulMod with
  body := .bind 2 (.prim .natMul [.var 0, .var 1])
    (.bind 3 (.prim .natMod [.var 2, .lit (.nat 17)]) (.ret (.var 3))) }

#guard !GoldilocksLimbMul.matchesMul wrongModulus

private def addMod : Fir.Fun := { mulMod with
  body := .bind 2 (.prim .natAdd [.var 0, .var 1])
    (.bind 3 (.prim .natMod [.var 2, .lit (.nat modulus)]) (.ret (.var 3))) }

#guard GoldilocksLimbMul.matchesAdd addMod
#guard !GoldilocksLimbMul.matchesAdd mulMod
#guard !GoldilocksLimbMul.matchesMul addMod
#guard !GoldilocksLimbMul.matchesAdd wrongModulus

private def cmpProgram : Fir.Program := {
  funs := .leaf
  size := 0
  exports := []
  known := {boolTrue := some (.src 1), boolFalse := some (.src 0)}
  ctors := [⟨.src 0, 0, 0⟩, ⟨.src 1, 1, 0⟩] }

private def kept (shape : IxCC.Shape.Shape) (args : List Fir.Arg) (op : IxCC.Lam.Prim) : Bool :=
  let fs : Fir.Shape.FunShapes := {vars := Src.NatMap.ofDense [shape]}
  let r := Fir.Rhs.prim op args
  decide (GuessLower.foldOversizedNatCmpRhs cmpProgram fs r = r)

#guard [IxCC.Lam.Prim.natBlt, .natBle, .natBeq].all fun op =>
  kept .nat [.var 0, .lit (.nat modulus)] op && kept .nat [.lit (.nat modulus), .var 0] op
#guard !kept (.natLt (2^32)) [.var 0, .lit (.nat modulus)] .natBlt
#guard !kept (.word .w8) [.var 0, .lit (.nat modulus)] .natBlt
#guard kept (.natLt (2^64)) [.var 0, .lit (.nat modulus)] .natBlt

end IxCC.AiurBackend.Examples.FieldIntrinsicLimbs
