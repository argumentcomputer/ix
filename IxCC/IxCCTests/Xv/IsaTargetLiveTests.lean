import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.Proof.Target
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCCTests.Lir.Region

/-!
# Live target selection (`IxCCTests.Xv.IsaTargetLiveTests`)

`Select.selectFor` on a small program with a variable shift, constant rotates
and a widening multiply:

- `none` is `select` (today's selection: `mulx`, portable shifts/rotates);
- `.v3` selects BMI2 `rorx`/`shlx`/`shrx`/`sarx` and `mulx`, and its typed x86
  program is refused by `.base` admission (`IsaTarget.programAllows`);
- `.base` selects no BMI2/ADX row (`mul r/m64` for the multiply), and its typed
  x86 program passes `.base` admission;
- every target computes the Lir program's result.
-/

namespace IxCCTests.Xv.IsaTargetLiveTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCCTests.Lir

private def countOp (p : VProgram) (pred : X86.Op → Bool) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .op o _ _ => acc + (if pred o then 1 else 0)
        | .fused p _ c _ _ => acc + (if pred p then 1 else 0) + (if pred c then 1 else 0)
        | .chain parts => parts.foldl (init := acc) fun a (o, _, _) => a + (if pred o then 1 else 0)
        | _ => acc

private def isBmi2 (o : X86.Op) : Bool :=
  o.mn == .rorx || o.mn == .shlx || o.mn == .shrx || o.mn == .sarx || o.mn == .mulx

/-- The typed x86 program of a selected program, through allocation and stacking. -/
private def lowerTyped (p : VProgram) (nParams : Nat) : Option X86.Program :=
  match Alloc.run {} p with
  | .error _ => none
  | .ok res =>
      match Validate.run {} p res.outs with
      | .error _ => none
      | .ok lp =>
          let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
            if g == p.main then some (List.replicate nParams .word) else none
          match Stacking.run lp (Stacking.produce lp) reps {} with
          | .error _ => none
          | .ok st =>
              match st.program.checkK with
              | .error _ => none
              | .ok _ => some st.program

private def sameDone : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

private def prog : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.bin .ror .w64 (.v 0) (.imm 13)),
      .assign 11 (.bin .rol .w32 (.v 1) (.imm 9)),
      .assign 12 (.bin .shl .w64 (.v 10) (.v 2)),
      .assign 13 (.bin .shr .w64 (.v 12) (.v 2)),
      .assign 14 (.bin .sar .w64 (.v 13) (.v 2)),
      .limb 15 16 (.mulWide64 (.v 14) (.v 11)),
      .assign 17 (.bin .xor .w64 (.v 15) (.v 16))
    ]
    term := .ret [.v 17]
  }
  { funcs := #[{ name := "isa_live", conv := .sysvExport "isa_live", params := [0, 1, 2], results := 1,
                 blocks := #[b0] }], main := 0 }

private def args : List Word := [0xFEDCBA9876543210, 0x89ABCDEF01234567, 5]

private def ref : Lir.Outcome := Lir.eval prog 200 args (Region.initial 0) Region.ctx

private def evalsLikeLir (vp : VProgram) : Bool :=
  sameDone (Xv.eval vp 200 args (Region.initial 0) Region.ctx) ref

/-! ## No target: `select` -/

#guard match selectFor none prog, select prog with
  | .ok a, .ok b => countOp a isBmi2 == countOp b isBmi2 && a.funcs.size == b.funcs.size
  | _, _ => false

#guard match selectFor none prog with
  | .ok vp => countOp vp (· == X86.Op.mulxVRM .w64) == 1 && !progAllowsIsa .base vp && evalsLikeLir vp
  | .error _ => false

/-! ## `.modern` / `.avx512`: BMI2 rows -/

#guard match selectFor (some .modern) prog with
  | .ok vp =>
      countOp vp (·.mn == .rorx) == 2 &&
      countOp vp (·.mn == .shlx) == 1 &&
      countOp vp (·.mn == .shrx) == 1 &&
      countOp vp (·.mn == .sarx) == 1 &&
      countOp vp (· == X86.Op.mulxVRM .w64) == 1 &&
      countOp vp (· == X86.Op.mulM .w64) == 0 &&
      progAllowsIsa .modern vp && progAllowsIsa .avx512 vp && !progAllowsIsa .base vp &&
      evalsLikeLir vp
  | .error _ => false

#guard match selectFor (some .modern) prog with
  | .ok vp =>
      match lowerTyped vp 3 with
      | some x => IsaTarget.modern.programAllows x && IsaTarget.avx512.programAllows x &&
          !IsaTarget.base.programAllows x &&
          programAllowsIsa (some .modern) x && programAllowsIsa (some .avx512) x &&
          !programAllowsIsa (some .base) x && programAllowsIsa none x &&
          IsaTarget.programFeatures x != 0
      | none => false
  | .error _ => false

#guard match selectFor (some .avx512) prog with
  | .ok vp =>
      countOp vp (·.mn == .rorx) == 2 &&
      countOp vp (· == X86.Op.mulxVRM .w64) == 1 &&
      progAllowsIsa .avx512 vp && !progAllowsIsa .base vp &&
      evalsLikeLir vp
  | .error _ => false

/-! ## `.base`: portable rows only -/

#guard match selectFor (some .base) prog with
  | .ok vp =>
      countOp vp isBmi2 == 0 &&
      countOp vp (· == X86.Op.mulM .w64) == 1 &&
      progAllowsIsa .base vp &&
      evalsLikeLir vp
  | .error _ => false

#guard match selectFor (some .base) prog with
  | .ok vp =>
      match lowerTyped vp 3 with
      | some x => IsaTarget.base.programAllows x && programAllowsIsa (some .base) x &&
          IsaTarget.programFeatures x == 0
      | none => false
  | .error _ => false

/-! ## `runFor` agrees with `selectFor` -/

#guard (([none, some .base, some .modern, some .avx512] : List (Option IsaTarget)).all fun isa =>
  match runFor isa prog, selectFor isa prog with
  | .ok (a, _), .ok b => countOp a isBmi2 == countOp b isBmi2 &&
      countOp a (· == X86.Op.mulM .w64) == countOp b (· == X86.Op.mulM .w64)
  | _, _ => false)

/-- info: 'IxCC.Xv.Select.selectFor_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.selectFor_sim

/-- info: 'IxCC.Xv.Select.runFor_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.runFor_sim

end IxCCTests.Xv.IsaTargetLiveTests
