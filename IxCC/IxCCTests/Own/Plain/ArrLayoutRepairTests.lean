import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Lir.Semantics
import IxCCTests.GuardRunner

/-! # Per-function repair of the array-route layout (`Cfg.Rc.Raw.repairCert`, `inferArr`)

`Raw.inferArr` proposes the shape certificate and raw registers of the RC array route; nothing in
it is trusted, since `Raw.arrLayoutOk` re-validates the layout before `ArrayInline.lowerNative`
uses it. These tests show:

1. which registers are raw on a small program (a bounded loop helper, an unbounded helper and an
   export);
2. that a certificate wrong in one function is repaired by demoting that function (and the call
   results that depend on it) only, keeping the raw registers of the others, where the whole
   layout used to become trivial;
3. that layouts with a wrong raw register, a raw export result or a wrong certificate are
   rejected by `arrLayoutOk`;
4. that the lowered program agrees with `Fir.run` on inputs around `2^62` and `2^63`, and fails
   with `natOverflow` (never a wrong value) where the tagged result leaves `2^63`. -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.ArrLayoutRepairTests

open IxCC IxCC.Own.Plain IxCC.Cfg.Rc

private def boolFalseKey : Key.CtorKey := .src 960
private def boolTrueKey : Key.CtorKey := .src 961

private def boolCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 } ]

private def boolKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-- `entry x = poly (x &&& 31) 0 + bump x` (function 0, exported). -/
private def entryFun : Fir.Fun :=
  { key := .const 990 []
    params := [(0, .tobj)]
    vars := 5
    body :=
      .bind 1 (.prim .natLand [.lit (.nat 31), .var 0])
        (.bind 2 (.call 1 [.var 1, .lit (.nat 0)])
          (.bind 3 (.call 2 [.var 0])
            (.bind 4 (.prim .natAdd [.var 2, .var 3])
              (.ret (.var 4))))) }

/-- `poly k a`: a loop on a bounded counter and a masked accumulator (function 1). -/
private def polyFun : Fir.Fun :=
  { key := .const 991 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 11
    body :=
      .jp 0 [2, 3] true
        (.bind 4 (.prim .natBeq [.var 2, .lit (.nat 0)])
          (.case 4
            [ .mk boolTrueKey (.ret (.var 3)),
              .mk boolFalseKey
                (.bind 5 (.prim .natMul [.var 2, .var 2])
                  (.bind 6 (.prim .natAdd [.var 5, .var 2])
                    (.bind 7 (.prim .natAdd [.var 6, .lit (.nat 2)])
                      (.bind 8 (.prim .natAdd [.var 3, .var 7])
                        (.bind 9 (.prim .natLand [.lit (.nat 16777215), .var 8])
                          (.bind 10 (.prim .natPred [.var 2])
                            (.jmp 0 [.var 10, .var 9]))))))) ]
            none))
        (.jmp 0 [.var 0, .var 1]) }

/-- `bump x = x + 1` on an unbounded `x` (function 2). -/
private def bumpFun : Fir.Fun :=
  { key := .const 992 []
    params := [(0, .tobj)]
    vars := 2
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)) }

private def prog : Fir.Program :=
  { funs := Src.NatMap.ofDense [entryFun, polyFun, bumpFun]
    size := 3
    exports := [0]
    ctors := boolCtors
    known := boolKnown }

private def inferred : Fir.Shape.ShapeCert := (Fir.ShapeInfer.run prog).1

/-! ## 1. Which registers are raw -/

private def _guard_1 (_ : Unit) : Bool :=
  (Fir.ShapeInfer.run prog).2
private def _guard_2 (_ : Unit) : Bool :=
  Raw.arrLayoutOk prog (Raw.inferArr prog)
-- the loop's counter, accumulator and their products are raw
private def _guard_3 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 1 2 == some .w8
private def _guard_4 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 1 9 == some .w32
private def _guard_5 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 1 5 == some .w16
-- the masked argument of the export is raw; the export's parameter is not
private def _guard_6 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 0 1 == some .w8
private def _guard_7 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 0 0 == none
-- the unbounded `x + 1` and the call's result are raw at 64 bits, the sum overflow-checked;
-- `x` comes from the export's parameter (shape `.any`) and stays tagged
private def _guard_8 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 2 0 == none
private def _guard_9 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 2 1 == some .w64
private def _guard_10 (_ : Unit) : Bool :=
  (Raw.inferArr prog).varWidth 0 3 == some .w64
private def _guard_11 (_ : Unit) : Bool :=
  (Raw.inferArr prog).checkedVar 2 1
private def _guard_12 (_ : Unit) : Bool :=
  !(Raw.inferArr prog).checkedVar 1 9
private def _guard_13 (_ : Unit) : Bool :=
  (Raw.inferArr prog).retWidth 2 == some .w64
-- an internal result is raw, the export's is not
private def _guard_14 (_ : Unit) : Bool :=
  (Raw.inferArr prog).retWidth 1 == some .w32
private def _guard_15 (_ : Unit) : Bool :=
  (Raw.inferArr prog).retWidth 0 == none

/-! ## 2. Repair of a certificate wrong in one function -/

/-- The inferred certificate with a false claim in `bump`: `x + 1 < 3`. -/
private def wrongBump : Fir.Shape.ShapeCert :=
  { inferred with
    funs := inferred.funs.insert 2
      { inferred.fn 2 with
        vars := (inferred.fn 2).vars.insert 1 (.natLt 3)
        ret := .natLt 3 } }

/-- The inferred certificate with a false claim in the loop: the accumulator `< 5`. -/
private def wrongPoly : Fir.Shape.ShapeCert :=
  { inferred with
    funs := inferred.funs.insert 1
      { inferred.fn 1 with vars := (inferred.fn 1).vars.insert 9 (.natLt 5) } }

private def _guard_16 (_ : Unit) : Bool :=
  !Fir.Shape.check prog wrongBump
private def _guard_17 (_ : Unit) : Bool :=
  !Fir.Shape.check prog wrongPoly
-- before repair, a layout over either certificate is rejected as a whole
private def _guard_18 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (Raw.layoutOfCert prog wrongBump)
private def _guard_19 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (Raw.layoutOfCert prog wrongPoly)

private def repairedBump : Option Fir.Shape.ShapeCert := Raw.repairCert prog wrongBump
private def repairedPoly : Option Fir.Shape.ShapeCert := Raw.repairCert prog wrongPoly

private def _guard_20 (_ : Unit) : Bool :=
  match repairedBump with
    | none => false
    | some sc =>
      let L := Raw.layoutOfCert prog sc
      Fir.Shape.check prog sc && Raw.arrLayoutOk prog L &&
        -- `bump` lost its claims, the loop kept every raw register and its raw result
        (sc.fn 2).ret == .any &&
        L.varWidth 1 2 == some .w8 && L.varWidth 1 9 == some .w32 && L.retWidth 1 == some .w32 &&
        L.varWidth 0 1 == some .w8

private def _guard_21 (_ : Unit) : Bool :=
  match repairedPoly with
    | none => false
    | some sc =>
      let L := Raw.layoutOfCert prog sc
      Fir.Shape.check prog sc && Raw.arrLayoutOk prog L &&
        -- the loop is generic now; the export still holds its masked argument raw
        L.varWidth 1 2 == none && L.retWidth 1 == none &&
        L.varWidth 0 1 == some .w8

-- an intact certificate is returned unchanged
private def _guard_22 (_ : Unit) : Bool :=
  match Raw.repairCert prog inferred with
    | none => false
    | some sc => (Raw.layoutOfCert prog sc).varWidth 1 9 == some .w32

-- the trivial layout, the previous answer to any failure, has no raw register
private def _guard_23 (_ : Unit) : Bool :=
  (Raw.trivialArrLayout prog).varWidth 1 2 == none

/-! ## 3. Wrong layouts are rejected -/

private def good : Raw.ArrLayout := Raw.inferArr prog

private def withVar (L : Raw.ArrLayout) (f x : Nat) (w : Src.Width) : Raw.ArrLayout :=
  { L with vars := L.vars.insert f ((L.vars.getD f .leaf).insert x w) }

-- a raw register on an unbounded `Nat` narrower than 64 bits
private def _guard_24 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar good 2 1 .w8)
private def _guard_25 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar good 2 1 .w32)
-- a raw register narrower than its bound (the accumulator is `< 2^24`)
private def _guard_26 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar good 1 9 .w16)
-- a raw parameter or a raw result of the export
private def _guard_27 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar good 0 0 .w64)
private def _guard_28 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog { good with rets := good.rets.insert 0 .w64 }
-- a raw result of an unbounded function narrower than 64 bits
private def _guard_29 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog { good with rets := good.rets.insert 2 .w32 }
-- the right registers over a certificate that does not check
private def _guard_30 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog { good with cert := wrongBump }

/-! ## 4. Agreement with the source evaluator at the word boundaries -/

private def lowerArray (F : Fir.Program) : Option Lir.Program := do
  let res := Live.liveMapFull F
  let bodies := res.1
  let borrows := res.2.1
  let uniqs := res.2.2
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgram F bodies P borrows uniqs)
  match Cfg.Rc.ArrayPublic.lower {} F bodies P borrows uniqs with
  | .ok lowered => some lowered.runtime.program
  | .error _ => none

/-- The lowered program's outcome on tagged `Nat` arguments: `some (some n)` for the natural
`n`, `some none` for a `natOverflow` failure, `none` otherwise. -/
private def evalLir (lp : Lir.Program) (args : List Nat) (clock : Nat := 100000) :
    Option (Option Nat) :=
  match Lir.eval lp clock (args.map fun n => UInt64.ofNat (2 * n + 1)) X86.Memory.unmapped 0 with
  | .ok ([w], _) => if w.toNat % 2 == 1 then some (some (w.toNat / 2)) else none
  | .resource .natOverflow => some none
  | _ => none

private def evalFir (args : List Nat) (clock : Nat := 100000) : Option Nat :=
  match Fir.run prog clock 0 (args.map fun n => .lit (.nat n)) with
  | .ok (.lit (.nat n)) => some n
  | _ => none

/-- The lowered program returns the source's value, or fails with `natOverflow` exactly when
the source's value is not below `2^63`. -/
private def agrees (lp : Lir.Program) (x : Nat) : Bool :=
  match evalFir [x], evalLir lp [x] with
  | some v, some (some w) => v == w && v < 2 ^ 63
  | some v, some none => 2 ^ 63 ≤ v
  | _, _ => false

private def _guard_31 (_ : Unit) : Bool :=
  match lowerArray prog with
    | none => false
    | some lp =>
      [0, 1, 5, 31, 32, 1000, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 62 + 1, 2 ^ 63 - 300, 2 ^ 63 - 2,
        2 ^ 63 - 1].all (agrees lp)

-- an input whose result is an immediate succeeds; results at or above `2^63` fail
private def _guard_32 (_ : Unit) : Bool :=
  match lowerArray prog with
    | none => false
    | some lp =>
      evalLir lp [2 ^ 62] == some (evalFir [2 ^ 62]) &&
        evalLir lp [2 ^ 63 - 2] == some none && evalLir lp [2 ^ 63 - 1] == some none


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.ArrLayoutRepairTests"
  r.check "L88" (_guard_1 ())
  r.check "L89" (_guard_2 ())
  r.check "L91" (_guard_3 ())
  r.check "L92" (_guard_4 ())
  r.check "L93" (_guard_5 ())
  r.check "L95" (_guard_6 ())
  r.check "L96" (_guard_7 ())
  r.check "L99" (_guard_8 ())
  r.check "L100" (_guard_9 ())
  r.check "L101" (_guard_10 ())
  r.check "L102" (_guard_11 ())
  r.check "L103" (_guard_12 ())
  r.check "L104" (_guard_13 ())
  r.check "L106" (_guard_14 ())
  r.check "L107" (_guard_15 ())
  r.check "L125" (_guard_16 ())
  r.check "L126" (_guard_17 ())
  r.check "L128" (_guard_18 ())
  r.check "L129" (_guard_19 ())
  r.check "L134" (_guard_20 ())
  r.check "L144" (_guard_21 ())
  r.check "L154" (_guard_22 ())
  r.check "L159" (_guard_23 ())
  r.check "L169" (_guard_24 ())
  r.check "L170" (_guard_25 ())
  r.check "L172" (_guard_26 ())
  r.check "L174" (_guard_27 ())
  r.check "L175" (_guard_28 ())
  r.check "L177" (_guard_29 ())
  r.check "L179" (_guard_30 ())
  r.check "L216" (_guard_31 ())
  r.check "L223" (_guard_32 ())
  r.finish

end IxCCTests.Own.Plain.ArrLayoutRepairTests
