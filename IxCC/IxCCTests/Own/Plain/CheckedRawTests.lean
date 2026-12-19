import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Lir.Semantics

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

#guard Raw.arrLayoutOk prog layout
-- `mac`'s product and sum are unbounded naturals held raw at 64 bits; its parameters come
-- from export parameters (shape `.any`) and stay tagged
#guard layout.varWidth 1 0 == none
#guard layout.varWidth 1 3 == some .w64
#guard layout.varWidth 1 4 == some .w64
#guard layout.retWidth 1 == some .w64
#guard layout.checkedVar 1 3 && layout.checkedVar 1 4
-- an export's parameters and result stay tagged
#guard layout.varWidth 0 0 == none
#guard layout.retWidth 0 == none
#guard layout.retWidth 2 == none
-- the loop's counter and accumulator are raw and checked
#guard layout.varWidth 4 1 == some .w64
#guard layout.varWidth 4 3 == some .w64
#guard layout.varWidth 4 4 == some .w64
#guard layout.varWidth 4 7 == some .w64 && layout.checkedVar 4 7
#guard layout.varWidth 4 8 == some .w64 && layout.checkedVar 4 8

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

#guard lowered.isSome

-- `natMul` into a checked register: products at `2^62`, `2^63`, `2^64 − 1`, then `2^64`
#guard same 0 [2 ^ 31, 2 ^ 31, 0]
#guard same 0 [2 ^ 32, 2 ^ 31, 0]
#guard same 0 [2 ^ 32 - 1, 2 ^ 32 + 1, 0]
#guard evalFir 0 [2 ^ 32 - 1, 2 ^ 32 + 1, 0] == some (2 ^ 63 - 1)
#guard overflows 0 [2 ^ 32, 2 ^ 32, 0]
#guard overflows 0 [2 ^ 62, 2 ^ 62, 0]

-- `natAdd` into a checked register: sums at `2^62`, `2^63`, `2^64 − 1`, then `2^64`
#guard same 0 [1, 2 ^ 61, 2 ^ 61]
#guard same 0 [1, 2 ^ 62, 2 ^ 62]
#guard same 0 [3, 2 ^ 62, 2 ^ 62 - 1]
#guard evalFir 0 [3, 2 ^ 62, 2 ^ 62 - 1] == some (2 ^ 63 - 1)
#guard overflows 0 [3, 2 ^ 62, 2 ^ 62]
#guard overflows 0 [2 ^ 32 - 1, 2 ^ 32 + 1, 1]

-- the raw result meets the tagged export result through `checked64`: below `2^63` it is
-- returned, in `[2^63, 2^64)` it fails rather than wraps
#guard same 2 [1, 2 ^ 62, 2 ^ 62 - 1]
#guard overflows 2 [1, 2 ^ 62, 2 ^ 62]
#guard overflows 2 [2 ^ 32, 2 ^ 31, 0]
#guard overflows 2 [2 ^ 32 - 1, 2 ^ 32 + 1, 0]
#guard overflows 2 [2 ^ 32, 2 ^ 32, 0]

-- the index loop
#guard [0, 1, 2, 10, 1000].all fun n => same 3 [n]

/-! ## 3. Wrong layouts are rejected -/

private def withVar (L : Raw.ArrLayout) (f x : Nat) (w : Src.Width) : Raw.ArrLayout :=
  { L with vars := L.vars.insert f ((L.vars.getD f .leaf).insert x w) }

-- an unbounded natural is raw only at 64 bits: a narrower register would wrap
#guard !Raw.arrLayoutOk prog (withVar layout 1 4 .w32)
#guard !Raw.arrLayoutOk prog (withVar layout 4 7 .w8)
#guard !Raw.arrLayoutOk prog { layout with rets := layout.rets.insert 1 .w32 }
-- a raw register on the loop's Boolean test, which is a constructor and not a natural
#guard !Raw.arrLayoutOk prog (withVar layout 4 6 .w64)
-- a raw parameter or result at an export, whose callers pass and expect tagged words
#guard !Raw.arrLayoutOk prog (withVar layout 2 0 .w64)
#guard !Raw.arrLayoutOk prog { layout with rets := layout.rets.insert 2 .w64 }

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

#guard match lowered with
  | none => false
  | some lp =>
    match lp.funcs[4]? with
    | none => false
    | some F => inspect F == ⟨0, 0, 2, 0⟩

end IxCCTests.Own.Plain.CheckedRawTests
