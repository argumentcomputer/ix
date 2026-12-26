import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Lir.Semantics
import IxCCTests.GuardRunner

/-! # Checked raw registers for unbounded naturals on the RC array route

A natural whose shape has no bound (`.nat`) is held in a raw 64-bit register on the array route
(`Raw.rawWidthOf`), admitted by `Raw.natFitOk`; `natAdd`/`natMul` into it are overflow-checked
(`LowerRaw.natRaw64` with `checked`) and fail with `natOverflow` once the result reaches `2^64`.
A raw register reaches a tagged position only through `checked64`, which fails for values in
`[2^63, 2^64)`. These tests show:

1. which registers are raw and which are checked;
2. agreement with `Fir.run` at `2^62`, `2^63`, `2^64 − 1`, and `natOverflow` at `2^64`, for both
   `natAdd` and `natMul`, and at the raw-to-tagged boundary;
3. that `arrLayoutOk` rejects a raw register where the shape does not certify a natural, and a
   narrow raw register on an unbounded natural;
4. that a small index loop keeps its counter and accumulator raw: no untag shift, no retag, and
   one overflow check per addition. -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.CheckedRawTests

open IxCC IxCC.Own.Plain IxCC.Cfg.Rc

private def boolFalseKey : Key.CtorKey := .src 960
private def boolTrueKey : Key.CtorKey := .src 961

private def boolCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 } ]

private def boolKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-- `mac x y z = x * y + z` (function 1, internal: its result is raw). -/
private def macFun : Fir.Fun :=
  { key := .const 993 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 5
    body :=
      .bind 3 (.prim .natMul [.var 0, .var 1])
        (.bind 4 (.prim .natAdd [.var 3, .var 2])
          (.ret (.var 4))) }

/-- `half x y z = mac x y z >>> 1` (function 0, exported). -/
private def halfFun : Fir.Fun :=
  { key := .const 994 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 5
    body :=
      .bind 3 (.call 1 [.var 0, .var 1, .var 2])
        (.bind 4 (.prim .natShr [.var 3, .lit (.nat 1)])
          (.ret (.var 4))) }

/-- `full x y z = mac x y z` (function 2, exported: the raw result meets the tagged ABI). -/
private def fullFun : Fir.Fun :=
  { key := .const 995 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 4
    body := .bind 3 (.call 1 [.var 0, .var 1, .var 2]) (.ret (.var 3)) }

/-- `sumTo n = loop 0 (n + 0) 0` (function 3, exported). The `+ 0` gives the bound a `Nat` shape:
an export parameter has shape `.any`. -/
private def sumToFun : Fir.Fun :=
  { key := .const 996 []
    params := [(0, .tobj)]
    vars := 3
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 0)])
        (.bind 2 (.call 4 [.lit (.nat 0), .var 1, .lit (.nat 0)]) (.ret (.var 2))) }

/-- `loop i n acc`: `acc + 0 + 1 + … + (n − 1)` on an unbounded counter (function 4). -/
private def loopFun : Fir.Fun :=
  { key := .const 997 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 9
    body :=
      .jp 0 [3, 4] true
        (.bind 6 (.prim .natBeq [.var 3, .var 1])
          (.case 6
            [ .mk boolTrueKey (.ret (.var 4)),
              .mk boolFalseKey
                (.bind 7 (.prim .natAdd [.var 3, .lit (.nat 1)])
                  (.bind 8 (.prim .natAdd [.var 4, .var 3])
                    (.jmp 0 [.var 7, .var 8]))) ]
            none))
        (.jmp 0 [.var 0, .var 2]) }

private def prog : Fir.Program :=
  { funs := Src.NatMap.ofDense [halfFun, macFun, fullFun, sumToFun, loopFun]
    size := 5
    exports := [0, 2, 3]
    ctors := boolCtors
    known := boolKnown }

private def layout : Raw.ArrLayout := Raw.inferArr prog

/-! ## 1. Raw and checked registers -/

private def _guard_1 (_ : Unit) : Bool :=
  Raw.arrLayoutOk prog layout
-- `mac`'s product and sum are unbounded naturals held raw at 64 bits; its parameters come
-- from export parameters (shape `.any`) and stay tagged
private def _guard_2 (_ : Unit) : Bool :=
  layout.varWidth 1 0 == none
private def _guard_3 (_ : Unit) : Bool :=
  layout.varWidth 1 3 == some .w64
private def _guard_4 (_ : Unit) : Bool :=
  layout.varWidth 1 4 == some .w64
private def _guard_5 (_ : Unit) : Bool :=
  layout.retWidth 1 == some .w64
private def _guard_6 (_ : Unit) : Bool :=
  layout.checkedVar 1 3 && layout.checkedVar 1 4
-- an export's parameters and result stay tagged
private def _guard_7 (_ : Unit) : Bool :=
  layout.varWidth 0 0 == none
private def _guard_8 (_ : Unit) : Bool :=
  layout.retWidth 0 == none
private def _guard_9 (_ : Unit) : Bool :=
  layout.retWidth 2 == none
-- the loop's counter and accumulator are raw and checked
private def _guard_10 (_ : Unit) : Bool :=
  layout.varWidth 4 1 == some .w64
private def _guard_11 (_ : Unit) : Bool :=
  layout.varWidth 4 3 == some .w64
private def _guard_12 (_ : Unit) : Bool :=
  layout.varWidth 4 4 == some .w64
private def _guard_13 (_ : Unit) : Bool :=
  layout.varWidth 4 7 == some .w64 && layout.checkedVar 4 7
private def _guard_14 (_ : Unit) : Bool :=
  layout.varWidth 4 8 == some .w64 && layout.checkedVar 4 8

/-! ## 2. Agreement at the word boundaries -/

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

private def lowered : Option Lir.Program := lowerArray prog

/-- The outcome of exported function `fn` on tagged `Nat` arguments: `some (some n)` for the
natural `n`, `some none` for a `natOverflow` failure, `none` otherwise. -/
private def evalLir (fn : Nat) (args : List Nat) (clock : Nat := 100000) : Option (Option Nat) :=
  match lowered with
  | none => none
  | some lp =>
    match Lir.eval { lp with main := fn } clock (args.map fun n => UInt64.ofNat (2 * n + 1))
        X86.Memory.unmapped 0 with
    | .ok ([w], _) => if w.toNat % 2 == 1 then some (some (w.toNat / 2)) else none
    | .resource .natOverflow => some none
    | _ => none

private def evalFir (fn : Nat) (args : List Nat) (clock : Nat := 100000) : Option Nat :=
  match Fir.run prog clock fn (args.map fun n => .lit (.nat n)) with
  | .ok (.lit (.nat n)) => some n
  | _ => none

/-- The lowered function returns the source's value. -/
private def same (fn : Nat) (args : List Nat) : Bool :=
  match evalFir fn args with
  | some v => evalLir fn args == some (some v)
  | none => false

/-- The lowered function fails with `natOverflow` where the source has a value. -/
private def overflows (fn : Nat) (args : List Nat) : Bool :=
  (evalFir fn args).isSome && evalLir fn args == some none

private def _guard_15 (_ : Unit) : Bool :=
  lowered.isSome

-- `natMul` into a checked register: products at `2^62`, `2^63`, `2^64 − 1`, then `2^64`
private def _guard_16 (_ : Unit) : Bool :=
  same 0 [2 ^ 31, 2 ^ 31, 0]
private def _guard_17 (_ : Unit) : Bool :=
  same 0 [2 ^ 32, 2 ^ 31, 0]
private def _guard_18 (_ : Unit) : Bool :=
  same 0 [2 ^ 32 - 1, 2 ^ 32 + 1, 0]
private def _guard_19 (_ : Unit) : Bool :=
  evalFir 0 [2 ^ 32 - 1, 2 ^ 32 + 1, 0] == some (2 ^ 63 - 1)
private def _guard_20 (_ : Unit) : Bool :=
  overflows 0 [2 ^ 32, 2 ^ 32, 0]
private def _guard_21 (_ : Unit) : Bool :=
  overflows 0 [2 ^ 62, 2 ^ 62, 0]

-- `natAdd` into a checked register: sums at `2^62`, `2^63`, `2^64 − 1`, then `2^64`
private def _guard_22 (_ : Unit) : Bool :=
  same 0 [1, 2 ^ 61, 2 ^ 61]
private def _guard_23 (_ : Unit) : Bool :=
  same 0 [1, 2 ^ 62, 2 ^ 62]
private def _guard_24 (_ : Unit) : Bool :=
  same 0 [3, 2 ^ 62, 2 ^ 62 - 1]
private def _guard_25 (_ : Unit) : Bool :=
  evalFir 0 [3, 2 ^ 62, 2 ^ 62 - 1] == some (2 ^ 63 - 1)
private def _guard_26 (_ : Unit) : Bool :=
  overflows 0 [3, 2 ^ 62, 2 ^ 62]
private def _guard_27 (_ : Unit) : Bool :=
  overflows 0 [2 ^ 32 - 1, 2 ^ 32 + 1, 1]

-- the raw result meets the tagged export result through `checked64`: below `2^63` it is
-- returned, in `[2^63, 2^64)` it fails rather than wraps
private def _guard_28 (_ : Unit) : Bool :=
  same 2 [1, 2 ^ 62, 2 ^ 62 - 1]
private def _guard_29 (_ : Unit) : Bool :=
  overflows 2 [1, 2 ^ 62, 2 ^ 62]
private def _guard_30 (_ : Unit) : Bool :=
  overflows 2 [2 ^ 32, 2 ^ 31, 0]
private def _guard_31 (_ : Unit) : Bool :=
  overflows 2 [2 ^ 32 - 1, 2 ^ 32 + 1, 0]
private def _guard_32 (_ : Unit) : Bool :=
  overflows 2 [2 ^ 32, 2 ^ 32, 0]

-- the index loop
private def _guard_33 (_ : Unit) : Bool :=
  [0, 1, 2, 10, 1000].all fun n => same 3 [n]

/-! ## 3. Wrong layouts are rejected -/

private def withVar (L : Raw.ArrLayout) (f x : Nat) (w : Src.Width) : Raw.ArrLayout :=
  { L with vars := L.vars.insert f ((L.vars.getD f .leaf).insert x w) }

-- an unbounded natural is raw only at 64 bits: a narrower register would wrap
private def _guard_34 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar layout 1 4 .w32)
private def _guard_35 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar layout 4 7 .w8)
private def _guard_36 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog { layout with rets := layout.rets.insert 1 .w32 }
-- a raw register on the loop's Boolean test, which is a constructor and not a natural
private def _guard_37 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar layout 4 6 .w64)
-- a raw parameter or result at an export, whose callers pass and expect tagged words
private def _guard_38 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog (withVar layout 2 0 .w64)
private def _guard_39 (_ : Unit) : Bool :=
  !Raw.arrLayoutOk prog { layout with rets := layout.rets.insert 2 .w64 }

/-! ## 4. The index loop has no tag traffic -/

private structure LoopStats where
  untagShr : Nat
  retagOr : Nat
  brOvf : Nat
  tagTests : Nat
  deriving Repr, DecidableEq

private def inspect (F : Lir.Func) : LoopStats :=
  F.blocks.foldl (init := ⟨0, 0, 0, 0⟩) fun st b =>
    let st1 := b.body.foldl (init := st) fun acc s =>
      match s with
      | .assign _ (.bin .shr .w64 _ (.imm 1)) => { acc with untagShr := acc.untagShr + 1 }
      | .assign _ (.bin .or .w64 _ (.imm 1)) => { acc with retagOr := acc.retagOr + 1 }
      | _ => acc
    match b.term with
    | .brOvf .. => { st1 with brOvf := st1.brOvf + 1 }
    | .br .tz _ _ (.imm 1) _ _ | .br .tnz _ _ (.imm 1) _ _ =>
      { st1 with tagTests := st1.tagTests + 1 }
    | _ => st1

private def _guard_40 (_ : Unit) : Bool :=
  match lowered with
    | none => false
    | some lp =>
      match lp.funcs[4]? with
      | none => false
      | some F => inspect F == ⟨0, 0, 2, 0⟩


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.CheckedRawTests"
  r.check "L102" (_guard_1 ())
  r.check "L105" (_guard_2 ())
  r.check "L106" (_guard_3 ())
  r.check "L107" (_guard_4 ())
  r.check "L108" (_guard_5 ())
  r.check "L109" (_guard_6 ())
  r.check "L111" (_guard_7 ())
  r.check "L112" (_guard_8 ())
  r.check "L113" (_guard_9 ())
  r.check "L115" (_guard_10 ())
  r.check "L116" (_guard_11 ())
  r.check "L117" (_guard_12 ())
  r.check "L118" (_guard_13 ())
  r.check "L119" (_guard_14 ())
  r.check "L163" (_guard_15 ())
  r.check "L166" (_guard_16 ())
  r.check "L167" (_guard_17 ())
  r.check "L168" (_guard_18 ())
  r.check "L169" (_guard_19 ())
  r.check "L170" (_guard_20 ())
  r.check "L171" (_guard_21 ())
  r.check "L174" (_guard_22 ())
  r.check "L175" (_guard_23 ())
  r.check "L176" (_guard_24 ())
  r.check "L177" (_guard_25 ())
  r.check "L178" (_guard_26 ())
  r.check "L179" (_guard_27 ())
  r.check "L183" (_guard_28 ())
  r.check "L184" (_guard_29 ())
  r.check "L185" (_guard_30 ())
  r.check "L186" (_guard_31 ())
  r.check "L187" (_guard_32 ())
  r.check "L190" (_guard_33 ())
  r.check "L198" (_guard_34 ())
  r.check "L199" (_guard_35 ())
  r.check "L200" (_guard_36 ())
  r.check "L202" (_guard_37 ())
  r.check "L204" (_guard_38 ())
  r.check "L205" (_guard_39 ())
  r.check "L229" (_guard_40 ())
  r.finish

end IxCCTests.Own.Plain.CheckedRawTests
