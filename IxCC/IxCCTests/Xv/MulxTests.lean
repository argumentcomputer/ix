import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# BMI2 `mulx` Selection Tests (`IxCCTests.Xv.MulxTests`)

End-to-end `#guard` controls verifying that `selectMulWide` emits BMI2
`X86.Op.mulxVRM .w64` (zero legacy `mulM`) for:
1. Two consecutive `mulWide64`s sharing `x` in read-only `rdx` (`addMul2RowW` pattern).
2. Load-sunk `mulWide64` (`a[i] * m` with `m` read-only in `rdx` and `a[i]` folded into `rm`).
3. `mulAddCarry64` full (2-addend), 1-addend, and 0-addend branches with load-sunk `mulx`.
4. Full backend pipeline `Select → Alloc → Validate → Stacking → checkK → X86.Encode`
   and bit-exact `Xv.eval == Lir.eval` parity on boundary 64-bit inputs.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.MulxTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCCTests.Lir

private def lowerAndCheck (p : VProgram) (nParams : Nat) : Bool :=
  match Alloc.run {} p with
  | .error _ => false
  | .ok res =>
      match Validate.run {} p res.outs with
      | .error _ => false
      | .ok lp =>
          let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
            if g == p.main then some (List.replicate nParams .word) else none
          match Stacking.run lp (Stacking.produce lp) reps {} with
          | .error _ => false
          | .ok st =>
              match st.program.checkK with
              | .error _ => false
              | .ok checked =>
                  match X86.Encode.encode checked with
                  | .error _ => false
                  | .ok enc => enc.text.size > 0

private def countOp (p : VProgram) (pred : X86.Op → List (XArg VReg) → Bool) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .op o _ args => acc + (if pred o args then 1 else 0)
        | .chain parts =>
            parts.foldl (init := acc) fun a (o, _, args) => a + (if pred o args then 1 else 0)
        | _ => acc

private def isMemArg : XArg VReg → Bool
  | .m _ => true
  | _ => false

private def memFromWords (words : List Word) : X86.Memory :=
  let m := Region.initial 7
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w64 (Region.heap + UInt64.ofNat (i * 8)) w with
    | .ok acc' => acc'
    | .error _ => acc

private def sameDone : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

private def checkSelectEval (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (checkVp : VProgram → Bool) : Bool :=
  match Select.select p with
  | .error _ => false
  | .ok vp =>
      checkVp vp &&
      lowerAndCheck vp args.length &&
      sameDone (Xv.eval vp 100 args mem Region.ctx) (Lir.eval p 100 args mem Region.ctx)

/-! ## 1. Double `mulWide64` sharing `x` in `rdx` (`mulxVRM` reg-reg) -/

private def mulxSharedProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .limb 10 11 (.mulWide64 (.v 0) (.v 1)),
      .limb 12 13 (.mulWide64 (.v 0) (.v 2)),
      .assign 14 (.bin .xor .w64 (.v 10) (.v 11)),
      .assign 15 (.bin .xor .w64 (.v 12) (.v 13)),
      .assign 16 (.bin .add .w64 (.v 14) (.v 15))
    ]
    term := .ret [.v 16]
  }
  { funcs := #[{ name := "mulx_shared", conv := .sysvExport "mulx_shared", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_1 (_ : Unit) : Bool :=
  checkSelectEval mulxSharedProg [0xFFFFFFFFFFFFFFFB, 0x123456789ABCDEF1, 0xFEDCBA9876543217] (Region.initial 0) fun vp =>
    countOp vp (fun o _ => o == X86.Op.mulxVRM .w64) == 2 &&
    countOp vp (fun o _ => o == X86.Op.mulM .w64) == 0

/-! ## 2. Load-sunk `mulWide64` (`a[0] * m` with `m` in `rdx` and `a[0]` in `rm`) -/

private def mulxLoadSinkProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .limb 11 12 (.mulWide64 (.v 10) (.v 1)),
      .assign 13 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .limb 14 15 (.mulWide64 (.v 1) (.v 13)),
      .assign 16 (.bin .add .w64 (.v 11) (.v 14)),
      .assign 17 (.bin .xor .w64 (.v 12) (.v 15)),
      .assign 18 (.bin .add .w64 (.v 16) (.v 17))
    ]
    term := .ret [.v 18]
  }
  { funcs := #[{ name := "mulx_load", conv := .sysvExport "mulx_load", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_2 (_ : Unit) : Bool :=
  checkSelectEval mulxLoadSinkProg [Region.heap, 0xFFFFFFFFFFFFFFFD]
    (memFromWords [0xFFFFFFFFFFFFFFFE, 0xABCDEF0123456789]) fun vp =>
    countOp vp (fun o args => o == X86.Op.mulxVRM .w64 && args.any isMemArg) == 2 &&
    countOp vp (fun o _ => o == X86.Op.mulM .w64) == 0

/-! ## 3. `mulAddCarry64` (0-addend, 1-addend, 2-addend) with load-sunk `mulxVRM` -/

private def mulAddCarryMulxProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .limb 11 12 (.mulAddCarry64 (.v 10) (.v 1) (.imm 0) (.imm 0)),
      .assign 13 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .limb 14 15 (.mulAddCarry64 (.v 13) (.v 1) (.v 12) (.imm 0)),
      .assign 16 (.load .w64 .zero { base := some (.v 0), disp := 16 }),
      .assign 17 (.load .w64 .zero { base := some (.v 0), disp := 24 }),
      .limb 18 19 (.mulAddCarry64 (.v 16) (.v 1) (.v 17) (.v 15)),
      .store .w64 { base := some (.v 0), disp := 24 } (.v 18),
      .assign 20 (.bin .xor .w64 (.v 11) (.v 14)),
      .assign 21 (.bin .xor .w64 (.v 20) (.v 18)),
      .assign 22 (.bin .add .w64 (.v 21) (.v 19))
    ]
    term := .ret [.v 22]
  }
  { funcs := #[{ name := "mac_mulx", conv := .sysvExport "mac_mulx", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_3 (_ : Unit) : Bool :=
  checkSelectEval mulAddCarryMulxProg [Region.heap, 0xFFFFFFFFFFFFFFFF]
    (memFromWords [0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF, 0xFEDCBA9876543210, 0xABCDEF0123456789]) fun vp =>
    countOp vp (fun o args => o == X86.Op.mulxVRM .w64 && args.any isMemArg) == 3 &&
    countOp vp (fun o _ => o == X86.Op.mulM .w64) == 0


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.MulxTests"
  r.check "L93" (_guard_1 ())
  r.check "L115" (_guard_2 ())
  r.check "L142" (_guard_3 ())
  r.finish

end IxCCTests.Xv.MulxTests
