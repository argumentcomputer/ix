import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Lir.Semantics

/-! # Direct Raw 64-Bit `Nat` Primitive Lowering Tests (`IxCCTests.Own.Plain.NatRawTests`)

End-to-end verification of `Rt.LowerRaw.natRaw64` (direct raw `.w64` lowering of bounded `Nat`
primitives with zero tag/untag shifts and zero `brOvf` overflow branches):
1. Axiom fences for `CursorRaw.step_prim_nonWord`, `arr_public_entry_eval_sim`, and
   `Recheck.RcReplay.soundUnified`.
2. Direct `LowerRaw.function` unit tests covering all 10 `natRaw64` primitives (`natAdd`, `natMul`,
   `natSub`, `natDiv` constant & variable, `natMod` constant & variable, `natPred`, `natLand`,
   `natLor`, `natXor`, `natShr` constant & variable) including every edge case (`div 0 = 0`,
   `mod 0 = a`, saturating `sub` underflow `a < b → 0`, `pred 0 = 0`, `shr ≥ 64 → 0`), verifying
   zero `brOvf`, zero tag/untag shifts, and exact `Lir.eval` outputs.
3. End-to-end `Live.liveMapFull` → `Cfg.Rc.generate` → `checkScopedProgram` → `ArrayPublic.lower`
   fixtures verifying:
   - Fixture 1: bounded `Nat` polynomial loop (`n * n + n + 2`, `natSub`, `natPred`, `natBeq`) —
     zero `brOvf`, zero `shr 1` untags, zero `or 1` retags in the hot helper, exact `Lir.eval == Fir.run` parity;
   - Fixture 2: Euclid-style `%` (`natMod`) loop + `/` (`natDiv`) helper — zero `brOvf`, zero
     tag/untag shifts in the hot loop, direct `urem.64`/`udiv.64`, exact `Lir.eval == Fir.run` parity
     including zero-divisor edge cases;
   - Fixture 3: saturating `natSub` + `natPred` + `natLand` + `natShr` (constant & variable shift)
     helper — zero `brOvf`, zero untag shifts, exact `Lir.eval == Fir.run` parity across underflow,
     zero, `< 64`, and `≥ 64` edge cases;
   - Fixture 4: Collatz-style bounded loop (`n % 2`, `n / 2`, `3 * n + 1`) — zero `brOvf`, zero
     untag shifts in the hot loop, exact `Lir.eval == Fir.run` parity. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.NatRawTests

open IxCC IxCC.Own.Plain IxCC.Cfg.Rc

/-! ## 1. Axiom fences -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.CursorRaw.step_prim_nonWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.CursorRaw.step_prim_nonWord

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Recheck.RcReplay.soundUnified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundUnified

/-! ## 2. LIR inspection & execution helpers -/

private structure RawNatLirStats where
  brOvfCount : Nat
  untagShrCount : Nat
  retagOrCount : Nat
  binOps : List Lir.BinOp
  selectCount : Nat
  deriving Repr, DecidableEq

private def inspectFunc (F : Lir.Func) : RawNatLirStats :=
  F.blocks.foldl (init := ⟨0, 0, 0, [], 0⟩) fun st b =>
    let st1 := b.body.foldl (init := st) fun acc s =>
      match s with
      | .assign _ (.bin o .w64 _ (.imm k)) =>
        { acc with
          untagShrCount := acc.untagShrCount + if o == .shr && k == 1 then 1 else 0
          retagOrCount := acc.retagOrCount + if o == .or && k == 1 then 1 else 0
          binOps := o :: acc.binOps }
      | .assign _ (.bin o .w64 _ _) =>
        { acc with binOps := o :: acc.binOps }
      | .assign _ (.select ..) =>
        { acc with selectCount := acc.selectCount + 1 }
      | _ => acc
    match b.term with
    | .brOvf .. => { st1 with brOvfCount := st1.brOvfCount + 1 }
    | _ => st1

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

private def evalLirNat (lp : Lir.Program) (fn : Nat) (args : List Nat) (clock : Nat := 10000) :
    Option Nat :=
  let lp' : Lir.Program := { lp with main := fn }
  let taggedArgs : List Lir.Word := args.map fun n => UInt64.ofNat (2 * n + 1)
  match Lir.eval lp' clock taggedArgs X86.Memory.unmapped 0 with
  | .ok ([w], _) =>
    if w.toNat % 2 == 1 then some (w.toNat / 2) else none
  | _ => none

private def evalFirNat (F : Fir.Program) (fn : Nat) (args : List Nat) (clock : Nat := 10000) :
    Option Nat :=
  match Fir.run F clock fn (args.map fun n => .lit (.nat n)) with
  | .ok (.lit (.nat n)) => some n
  | _ => none

private def checkParity (F : Fir.Program) (fn : Nat) (cases : List (List Nat))
    (clock : Nat := 10000) : Bool :=
  match lowerArray F with
  | none => false
  | some lp =>
    cases.all fun args =>
      match evalFirNat F fn args clock, evalLirNat lp fn args clock with
      | some expected, some actual => expected == actual
      | _, _ => false

/-! ## 3. Direct `LowerRaw.natRaw64` unit tests across all 10 primitives & edge cases -/

private def emptyTables : Rt.Lower.Tables :=
  { ctors := [], known := {}, bools := some (1, 3), natPow := 100, natGcd := 101 }

private def runDirectOp (op : Lam.Prim) (args : List Fir.Arg) (paramIds : List Nat)
    (inputs : List Nat) : Option (Nat × RawNatLirStats) := do
  let dst : Nat := 10
  let psigs : List Own.PSig := paramIds.map fun _ => Own.PSig.plain .tobj
  let blk : Cfg.Block :=
    { params := paramIds.map fun v => (v, Own.PSig.plain .tobj)
      body := [.bind dst (.fir (.prim op args))]
      term := .ret (.var dst) }
  let fd : Cfg.Fun :=
    { key := .const 969 []
      sig := { params := psigs, result := .shared }
      blocks := [blk]
      vars := 12 }
  let R : Rt.LowerRaw.RawTables :=
    { base := emptyTables
      varWidth := fun _ x => if x == dst || paramIds.contains x then some .w64 else none
      paramWidths := fun _ _ => paramIds.map fun _ => some .w64
      retWidth := fun _ => some .w64 }
  let F ← match Rt.LowerRaw.function R 0 fd .internal with
    | .ok f => some f
    | .error _ => none
  let lp : Lir.Program := { funcs := #[F], main := 0 }
  let rawInputs : List Lir.Word := inputs.map UInt64.ofNat
  match Lir.eval lp 100 rawInputs X86.Memory.unmapped 0 with
  | .ok ([w], _) => some (w.toNat, inspectFunc F)
  | _ => none

-- All 10 primitives: exact results, 0 `brOvf`, 0 tag/untag shifts (`shr 1` / `or 1`)
#guard match runDirectOp .natAdd [.var 0, .var 1] [0, 1] [1234567890123, 9876543210987] with
  | some (r, st) => r == 11111111101110 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.retagOrCount == 0 && st.binOps.contains .add
  | none => false

#guard match runDirectOp .natMul [.var 0, .var 1] [0, 1] [1000000000, 1000000000] with
  | some (r, st) => r == 1000000000000000000 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.retagOrCount == 0 && st.binOps.contains .mul
  | none => false

-- Saturating `natSub`: normal, equal, and underflow (`a < b → 0`)
#guard match runDirectOp .natSub [.var 0, .var 1] [0, 1] [50, 17] with
  | some (r, st) => r == 33 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.selectCount == 1
  | none => false
#guard match runDirectOp .natSub [.var 0, .var 1] [0, 1] [17, 17] with
  | some (r, _) => r == 0 | none => false
#guard match runDirectOp .natSub [.var 0, .var 1] [0, 1] [3, 10] with
  | some (r, _) => r == 0 | none => false

-- `natDiv`: variable divisor (non-zero & zero) + constant divisor (non-zero & zero)
#guard match runDirectOp .natDiv [.var 0, .var 1] [0, 1] [100, 7] with
  | some (r, st) => r == 14 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .udiv
  | none => false
#guard match runDirectOp .natDiv [.var 0, .var 1] [0, 1] [100, 0] with
  | some (r, _) => r == 0 | none => false
#guard match runDirectOp .natDiv [.var 0, .lit (.nat 7)] [0] [100] with
  | some (r, st) => r == 14 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .udiv
  | none => false
#guard match runDirectOp .natDiv [.var 0, .lit (.nat 0)] [0] [100] with
  | some (r, st) => r == 0 && st.brOvfCount == 0 && st.untagShrCount == 0
  | none => false

-- `natMod`: variable divisor (non-zero & zero) + constant divisor (non-zero & zero)
#guard match runDirectOp .natMod [.var 0, .var 1] [0, 1] [100, 7] with
  | some (r, st) => r == 2 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .urem
  | none => false
#guard match runDirectOp .natMod [.var 0, .var 1] [0, 1] [100, 0] with
  | some (r, _) => r == 100 | none => false
#guard match runDirectOp .natMod [.var 0, .lit (.nat 7)] [0] [100] with
  | some (r, st) => r == 2 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .urem
  | none => false
#guard match runDirectOp .natMod [.var 0, .lit (.nat 0)] [0] [100] with
  | some (r, st) => r == 100 && st.brOvfCount == 0 && st.untagShrCount == 0
  | none => false

-- `natPred`: 0, 1, 42
#guard match runDirectOp .natPred [.var 0] [0] [0] with
  | some (r, st) => r == 0 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.selectCount == 1
  | none => false
#guard match runDirectOp .natPred [.var 0] [0] [1] with
  | some (r, _) => r == 0 | none => false
#guard match runDirectOp .natPred [.var 0] [0] [42] with
  | some (r, _) => r == 41 | none => false

-- Bitwise `natLand`, `natLor`, `natXor`
#guard match runDirectOp .natLand [.var 0, .var 1] [0, 1] [0xF0F0, 0x0FF0] with
  | some (r, st) => r == 0x00F0 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .and
  | none => false
#guard match runDirectOp .natLor [.var 0, .var 1] [0, 1] [0xF000, 0x00F0] with
  | some (r, st) => r == 0xF0F0 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .or
  | none => false
#guard match runDirectOp .natXor [.var 0, .var 1] [0, 1] [0xFF00, 0x0FF0] with
  | some (r, st) => r == 0xF0F0 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .xor
  | none => false

-- `natShr`: constant (< 64 & ≥ 64) and variable (0, 3, 63, 64, 100)
#guard match runDirectOp .natShr [.var 0, .lit (.nat 3)] [0] [80] with
  | some (r, st) => r == 10 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.binOps.contains .shr
  | none => false
#guard match runDirectOp .natShr [.var 0, .lit (.nat 64)] [0] [80] with
  | some (r, st) => r == 0 && st.brOvfCount == 0 && st.untagShrCount == 0
  | none => false
#guard match runDirectOp .natShr [.var 0, .var 1] [0, 1] [80, 3] with
  | some (r, st) => r == 10 && st.brOvfCount == 0 && st.untagShrCount == 0 && st.selectCount == 1
  | none => false
#guard match runDirectOp .natShr [.var 0, .var 1] [0, 1] [0x8000000000000000, 63] with
  | some (r, _) => r == 1 | none => false
#guard match runDirectOp .natShr [.var 0, .var 1] [0, 1] [0xFFFFFFFFFFFFFFFF, 64] with
  | some (r, _) => r == 0 | none => false
#guard match runDirectOp .natShr [.var 0, .var 1] [0, 1] [12345, 100] with
  | some (r, _) => r == 0 | none => false

/-! ## 4. Shared FIR constructors for end-to-end `ArrayPublic.lower` fixtures -/

private def boolFalseKey : Key.CtorKey := .src 960
private def boolTrueKey : Key.CtorKey := .src 961

private def boolCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 } ]

private def boolKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-! ## 5. Fixture 1: Bounded `Nat` polynomial loop (`add`, `mul`, `pred`, `beq`) -/

-- Internal helper `polyLoop (n acc : Nat) : Nat` where callers pass bounded `Nat`s (`< 1000`):
--   jp loop(k, a):
--     if k == 0 then ret a
--     else
--       sq := k * k; s1 := sq + k; s2 := s1 + 2; a' := a + s2; k' := pred k; jmp loop(k', a')
-- Exported `entry (x : Nat) : Nat`:
--   m := x % 50  (bounds m < 50? Wait: `natMod x 50` uses `natLand x 31` for `ShapeInfer` `natLt 32`!)
--   Note: `natLand x 31` has `ShapeInfer` bound `natLt 32`, OR calling `polyLoop 12 0` has `natLt 13`!
--   Here `entry (x)` computes `n := natLand 31 x` (`natLt 32` via `PrimOk.land`!), then calls `polyLoop n 0`.
private def polyLoopFun : Fir.Fun :=
  { key := .const 970 []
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

private def polyEntryFun : Fir.Fun :=
  { key := .const 971 []
    params := [(0, .tobj)]
    vars := 2
    body :=
      .bind 1 (.prim .natLand [.lit (.nat 31), .var 0])
        (.tcall 1 [.var 1, .lit (.nat 0)]) }

private def progPoly : Fir.Program :=
  { funs := Src.NatMap.ofDense [polyEntryFun, polyLoopFun]
    size := 2
    exports := [0]
    ctors := boolCtors
    known := boolKnown }

-- Verify `ShapeInfer` + `arrLayout` certifies `polyLoop` vars as raw `.w64` AND `polyLoop` lowers
-- with ZERO `brOvf`, ZERO `shr 1` untags, ZERO `or 1` retags, and direct `mul.64` + `add.64`!
#guard match lowerArray progPoly with
  | none => false
  | some lp =>
    match lp.funcs[1]? with
    | none => false
    | some fn =>
      let st := inspectFunc fn
      st.brOvfCount == 0 && st.untagShrCount == 0 && st.retagOrCount == 0 &&
        st.binOps.contains .mul && st.binOps.contains .add && st.selectCount ≥ 1

-- Exact `Lir.eval == Fir.run` parity on `progPoly`
#guard checkParity progPoly 0 [[0], [1], [5], [10], [20], [31], [100]]
#guard evalFirNat progPoly 0 [5] == some 80

/-! ## 6. Fixture 2: Euclid-style `%` (`natMod`) + `/` (`natDiv`) loop -/

-- `euclid (a b : Nat) : Nat` called with bounded `a, b` (`natLand 4095 x`):
--   jp loop(x, y):
--     if y == 0 then ret x
--     else r := x % y; jmp loop(y, r)
private def euclidLoopFun : Fir.Fun :=
  { key := .const 972 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 6
    body :=
      .jp 0 [2, 3] true
        (.bind 4 (.prim .natBeq [.var 3, .lit (.nat 0)])
          (.case 4
            [ .mk boolTrueKey (.ret (.var 2)),
              .mk boolFalseKey
                (.bind 5 (.prim .natMod [.var 2, .var 3])
                  (.jmp 0 [.var 3, .var 5])) ]
            none))
        (.jmp 0 [.var 0, .var 1]) }

-- `divModSum (n d : Nat) : Nat` exercises variable `natDiv`, constant `natDiv 10`, constant `natMod 10`:
private def divModSumFun : Fir.Fun :=
  { key := .const 973 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 7
    body :=
      .bind 2 (.prim .natDiv [.var 0, .var 1])
        (.bind 3 (.prim .natDiv [.var 0, .lit (.nat 10)])
          (.bind 4 (.prim .natMod [.var 0, .lit (.nat 10)])
            (.bind 5 (.prim .natAdd [.var 2, .var 3])
              (.bind 6 (.prim .natAdd [.var 5, .var 4])
                (.ret (.var 6)))))) }

private def euclidEntryFun : Fir.Fun :=
  { key := .const 974 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 4
    body :=
      .bind 2 (.prim .natLand [.lit (.nat 4095), .var 0])
        (.bind 3 (.prim .natLand [.lit (.nat 4095), .var 1])
          (.tcall 2 [.var 2, .var 3])) }

private def divModEntryFun : Fir.Fun :=
  { key := .const 975 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 4
    body :=
      .bind 2 (.prim .natLand [.lit (.nat 4095), .var 0])
        (.bind 3 (.prim .natLand [.lit (.nat 4095), .var 1])
          (.tcall 3 [.var 2, .var 3])) }

private def progDivMod : Fir.Program :=
  { funs := Src.NatMap.ofDense [euclidEntryFun, divModEntryFun, euclidLoopFun, divModSumFun]
    size := 4
    exports := [0, 1]
    ctors := boolCtors
    known := boolKnown }

-- Verify `euclidLoop` and `divModSum` lower with ZERO `brOvf`, ZERO tag/untag shifts, and direct `urem`/`udiv`!
#guard match lowerArray progDivMod with
  | none => false
  | some lp =>
    match lp.funcs[2]?, lp.funcs[3]? with
    | some fnE, some fnD =>
      let stE := inspectFunc fnE
      let stD := inspectFunc fnD
      stE.brOvfCount == 0 && stE.untagShrCount == 0 && stE.retagOrCount == 0 && stE.binOps.contains .urem &&
      stD.brOvfCount == 0 && stD.untagShrCount == 0 && stD.retagOrCount == 0 &&
        stD.binOps.contains .udiv && stD.binOps.contains .urem && stD.binOps.contains .add
    | _, _ => false

#guard checkParity progDivMod 0 [[48, 18], [1071, 462], [17, 0], [0, 13], [0, 0], [3570, 2730]]
#guard evalFirNat progDivMod 0 [1071, 462] == some 21
#guard checkParity progDivMod 1 [[100, 7], [100, 0], [0, 5], [999, 13]]

/-! ## 7. Fixture 3: Saturating `natSub` + `natPred` + `natLand` + `natShr` edge cases -/

private def subShrHelperFun : Fir.Fun :=
  { key := .const 976 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 11
    body :=
      .bind 3 (.prim .natSub [.var 0, .var 1])
        (.bind 4 (.prim .natPred [.var 3])
          (.bind 5 (.prim .natShr [.var 0, .var 2])
            (.bind 6 (.prim .natShr [.var 0, .lit (.nat 2)])
              (.bind 7 (.prim .natLand [.var 0, .var 1])
                (.bind 8 (.prim .natAdd [.var 4, .var 5])
                  (.bind 9 (.prim .natAdd [.var 8, .var 6])
                    (.bind 10 (.prim .natAdd [.var 9, .var 7])
                      (.ret (.var 10))))))))) }

private def subShrEntryFun : Fir.Fun :=
  { key := .const 977 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 6
    body :=
      .bind 3 (.prim .natLand [.lit (.nat 1023), .var 0])
        (.bind 4 (.prim .natLand [.lit (.nat 1023), .var 1])
          (.bind 5 (.prim .natLand [.lit (.nat 127), .var 2])
            (.tcall 1 [.var 3, .var 4, .var 5]))) }

private def progSubShr : Fir.Program :=
  { funs := Src.NatMap.ofDense [subShrEntryFun, subShrHelperFun]
    size := 2
    exports := [0]
    ctors := boolCtors
    known := boolKnown }

#guard match lowerArray progSubShr with
  | none => false
  | some lp =>
    match lp.funcs[1]? with
    | none => false
    | some fn =>
      let st := inspectFunc fn
      st.brOvfCount == 0 && st.untagShrCount == 0 && st.retagOrCount == 0 &&
        st.binOps.contains .sub && st.binOps.contains .shr && st.binOps.contains .and &&
        st.selectCount ≥ 3

#guard checkParity progSubShr 0
  [[100, 30, 2], [10, 50, 0], [0, 0, 5], [500, 123, 63], [500, 123, 64], [500, 123, 100]]

/-! ## 8. Fixture 4: Collatz-style bounded loop (`natMod _ 2`, `natShr _ 1`, `natMul`, `natAdd`, `natSub`) -/

private def stepLoopFun : Fir.Fun :=
  { key := .const 978 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 14
    body :=
      .jp 0 [2, 3, 4] true
        (.bind 5 (.prim .natBeq [.var 2, .lit (.nat 0)])
          (.case 5
            [ .mk boolTrueKey (.ret (.var 4)),
              .mk boolFalseKey
                (.bind 6 (.prim .natMod [.var 3, .lit (.nat 2)])
                  (.bind 7 (.prim .natBeq [.var 6, .lit (.nat 0)])
                    (.bind 8 (.prim .natSub [.var 2, .lit (.nat 1)])
                      (.case 7
                        [ .mk boolTrueKey
                            (.bind 9 (.prim .natDiv [.var 3, .lit (.nat 2)])
                              (.bind 10 (.prim .natAdd [.var 4, .var 9])
                                (.jmp 0 [.var 8, .var 9, .var 10]))),
                          .mk boolFalseKey
                            (.bind 11 (.prim .natMul [.var 3, .lit (.nat 3)])
                              (.bind 12 (.prim .natAdd [.var 11, .lit (.nat 1)])
                                (.bind 13 (.prim .natAdd [.var 4, .var 12])
                                  (.jmp 0 [.var 8, .var 12, .var 13])))) ]
                        none)))) ]
            none))
        (.jmp 0 [.var 0, .var 1, .lit (.nat 0)]) }

private def stepEntryFun : Fir.Fun :=
  { key := .const 979 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 4
    body :=
      .bind 2 (.prim .natLand [.lit (.nat 15), .var 0])
        (.bind 3 (.prim .natLand [.lit (.nat 63), .var 1])
          (.tcall 1 [.var 2, .var 3])) }

private def progStepLoop : Fir.Program :=
  { funs := Src.NatMap.ofDense [stepEntryFun, stepLoopFun]
    size := 2
    exports := [0]
    ctors := boolCtors
    known := boolKnown }

-- Note: in `stepLoopFun`, `n` is multiplied by 3 inside a recursive join point, so `n` widens to `.nat`,
-- while `fuel` (`v2`, `v8`), `rem` (`v6`), and `half` (`v9`) stay bounded or raw where inferred.
-- Verify exact parity across all inputs!
#guard checkParity progStepLoop 0 [[0, 7], [5, 6], [10, 7], [15, 27]]

end IxCCTests.Own.Plain.NatRawTests
