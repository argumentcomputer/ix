import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.Proof.Target
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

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

set_option compiler.extract_closed false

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

private def _guard_1 (_ : Unit) : Bool :=
  match selectFor none prog, select prog with
    | .ok a, .ok b => countOp a isBmi2 == countOp b isBmi2 && a.funcs.size == b.funcs.size
    | _, _ => false

private def _guard_2 (_ : Unit) : Bool :=
  match selectFor none prog with
    | .ok vp => countOp vp (· == X86.Op.mulxVRM .w64) == 1 && !progAllowsIsa .base vp && evalsLikeLir vp
    | .error _ => false

/-! ## `.modern` / `.avx512`: BMI2 rows -/

private def _guard_3 (_ : Unit) : Bool :=
  match selectFor (some .modern) prog with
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

private def _guard_4 (_ : Unit) : Bool :=
  match selectFor (some .modern) prog with
    | .ok vp =>
        match lowerTyped vp 3 with
        | some x => IsaTarget.modern.programAllows x && IsaTarget.avx512.programAllows x &&
            !IsaTarget.base.programAllows x &&
            programAllowsIsa (some .modern) x && programAllowsIsa (some .avx512) x &&
            !programAllowsIsa (some .base) x && programAllowsIsa none x &&
            IsaTarget.programFeatures x != 0
        | none => false
    | .error _ => false

private def _guard_5 (_ : Unit) : Bool :=
  match selectFor (some .avx512) prog with
    | .ok vp =>
        countOp vp (·.mn == .rorx) == 2 &&
        countOp vp (· == X86.Op.mulxVRM .w64) == 1 &&
        progAllowsIsa .avx512 vp && !progAllowsIsa .base vp &&
        evalsLikeLir vp
    | .error _ => false

/-! ## `.base`: portable rows only -/

private def _guard_6 (_ : Unit) : Bool :=
  match selectFor (some .base) prog with
    | .ok vp =>
        countOp vp isBmi2 == 0 &&
        countOp vp (· == X86.Op.mulM .w64) == 1 &&
        progAllowsIsa .base vp &&
        evalsLikeLir vp
    | .error _ => false

private def _guard_7 (_ : Unit) : Bool :=
  match selectFor (some .base) prog with
    | .ok vp =>
        match lowerTyped vp 3 with
        | some x => IsaTarget.base.programAllows x && programAllowsIsa (some .base) x &&
            IsaTarget.programFeatures x == 0
        | none => false
    | .error _ => false

/-! ## `runFor` agrees with `selectFor` -/

private def _guard_8 (_ : Unit) : Bool :=
  (([none, some .base, some .modern, some .avx512] : List (Option IsaTarget)).all fun isa =>
    match runFor isa prog, selectFor isa prog with
    | .ok (a, _), .ok b => countOp a isBmi2 == countOp b isBmi2 &&
        countOp a (· == X86.Op.mulM .w64) == countOp b (· == X86.Op.mulM .w64)
    | _, _ => false)

/-! ## SSSE3 `pshufb` vector rotates on `.modern` / `.avx512`, SSE2 fallback on `.base` -/

private def countPshufb (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .vec (.vbin .pshufb _ _) => acc + 1
        | _ => acc

private def arxAddr (disp : Int) : Lir.Addr := { base := some (.v 0), disp }

private def arxPshufbProg : Lir.Program :=
  let initLoads : List Lir.Stmt := [
    .assign 10 (.load .w32 .zero (arxAddr 0)),  .assign 11 (.load .w32 .zero (arxAddr 4)),
    .assign 12 (.load .w32 .zero (arxAddr 8)),  .assign 13 (.load .w32 .zero (arxAddr 12)),
    .assign 20 (.load .w32 .zero (arxAddr 16)), .assign 21 (.load .w32 .zero (arxAddr 20)),
    .assign 22 (.load .w32 .zero (arxAddr 24)), .assign 23 (.load .w32 .zero (arxAddr 28))
  ]
  let (rounds, a0, a1, a2, a3, b0, b1, b2, b3) :=
    (List.range 8).foldl
      (init := (initLoads, 10, 11, 12, 13, 20, 21, 22, 23))
      fun (acc, a0, a1, a2, a3, b0, b1, b2, b3) idx =>
        let base := 100 + idx * 32
        let s0 := base;      let s1 := base + 1;  let s2 := base + 2;  let s3 := base + 3
        let x0 := base + 4;  let x1 := base + 5;  let x2 := base + 6;  let x3 := base + 7
        let r0 := base + 8;  let r1 := base + 9;  let r2 := base + 10; let r3 := base + 11
        let t0 := base + 12; let t1 := base + 13; let t2 := base + 14; let t3 := base + 15
        let u0 := base + 16; let u1 := base + 17; let u2 := base + 18; let u3 := base + 19
        let q0 := base + 20; let q1 := base + 21; let q2 := base + 22; let q3 := base + 23
        let step : List Lir.Stmt := [
          .assign s0 (.bin .add .w32 (.v a0) (.v b0)),
          .assign s1 (.bin .add .w32 (.v a1) (.v b1)),
          .assign s2 (.bin .add .w32 (.v a2) (.v b2)),
          .assign s3 (.bin .add .w32 (.v a3) (.v b3)),
          .assign x0 (.bin .xor .w32 (.v b0) (.v s0)),
          .assign x1 (.bin .xor .w32 (.v b1) (.v s1)),
          .assign x2 (.bin .xor .w32 (.v b2) (.v s2)),
          .assign x3 (.bin .xor .w32 (.v b3) (.v s3)),
          .assign r0 (.bin .ror .w32 (.v x0) (.imm 16)),
          .assign r1 (.bin .ror .w32 (.v x1) (.imm 16)),
          .assign r2 (.bin .ror .w32 (.v x2) (.imm 16)),
          .assign r3 (.bin .ror .w32 (.v x3) (.imm 16)),
          .assign t0 (.bin .add .w32 (.v s0) (.v r0)),
          .assign t1 (.bin .add .w32 (.v s1) (.v r1)),
          .assign t2 (.bin .add .w32 (.v s2) (.v r2)),
          .assign t3 (.bin .add .w32 (.v s3) (.v r3)),
          .assign u0 (.bin .xor .w32 (.v r0) (.v t0)),
          .assign u1 (.bin .xor .w32 (.v r1) (.v t1)),
          .assign u2 (.bin .xor .w32 (.v r2) (.v t2)),
          .assign u3 (.bin .xor .w32 (.v r3) (.v t3)),
          .assign q0 (.bin .ror .w32 (.v u0) (.imm 8)),
          .assign q1 (.bin .ror .w32 (.v u1) (.imm 8)),
          .assign q2 (.bin .ror .w32 (.v u2) (.imm 8)),
          .assign q3 (.bin .ror .w32 (.v u3) (.imm 8))
        ]
        (acc ++ step, t0, t1, t2, t3, q0, q1, q2, q3)
  let stores : List Lir.Stmt := [
    .store .w32 (arxAddr 0) (.v a0),  .store .w32 (arxAddr 4) (.v a1),
    .store .w32 (arxAddr 8) (.v a2),  .store .w32 (arxAddr 12) (.v a3),
    .store .w32 (arxAddr 16) (.v b0), .store .w32 (arxAddr 20) (.v b1),
    .store .w32 (arxAddr 24) (.v b2), .store .w32 (arxAddr 28) (.v b3)
  ]
  let b0 : Lir.Block := { params := [], body := (rounds ++ stores).toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "arx_pshufb", conv := .sysvExport "arx_pshufb", params := [0],
                 results := 1, blocks := #[b0] }], main := 0 }

private def arxMem : X86.Memory :=
  let init := Region.initial 64
  let words : List UInt64 := [
    0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c
  ]
  words.zipIdx.foldl (init := init) fun m (w, i) =>
    m.write .w32 (Region.heap + UInt64.ofNat (i * 4)) w

private def arxRef : Lir.Outcome :=
  Lir.eval arxPshufbProg 2000 [Region.heap] arxMem Region.ctx

private def sameArxMem (m1 m2 : X86.Memory) : Bool :=
  (List.range 8).all fun i =>
    m1.read .w32 (Region.heap + UInt64.ofNat (i * 4)) ==
    m2.read .w32 (Region.heap + UInt64.ofNat (i * 4))

private def arxMatchesRef (vp : VProgram) : Bool :=
  match arxRef, Xv.eval vp 2000 [Region.heap] arxMem Region.ctx with
  | .ok (v1, m1), .ok (v2, m2) => v1 == v2 && sameArxMem m1 m2
  | _, _ => false

private def _guard_9 (_ : Unit) : Bool :=
  match selectFor (some .base) arxPshufbProg with
    | .ok vp =>
        countPshufb vp == 0 &&
        progAllowsIsa .base vp &&
        arxMatchesRef vp &&
        match lowerTyped vp 1 with
        | some x => IsaTarget.base.programAllows x
        | none => false
    | .error _ => false

private def _guard_10 (_ : Unit) : Bool :=
  match selectFor (some .modern) arxPshufbProg with
    | .ok vp =>
        countPshufb vp == 16 &&
        !progAllowsIsa .base vp &&
        progAllowsIsa .modern vp &&
        arxMatchesRef vp &&
        match lowerTyped vp 1 with
        | some x => IsaTarget.modern.programAllows x && !IsaTarget.base.programAllows x
        | none => false
    | .error _ => false

private def _guard_11 (_ : Unit) : Bool :=
  match selectFor (some .avx512) arxPshufbProg with
    | .ok vp =>
        countPshufb vp == 16 &&
        progAllowsIsa .avx512 vp &&
        arxMatchesRef vp
    | .error _ => false

/-- info: 'IxCC.Xv.Select.selectFor_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.selectFor_sim

/-- info: 'IxCC.Xv.Select.runFor_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.runFor_sim


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.IsaTargetLiveTests"
  r.check "L86" (_guard_1 ())
  r.check "L90" (_guard_2 ())
  r.check "L96" (_guard_3 ())
  r.check "L108" (_guard_4 ())
  r.check "L119" (_guard_5 ())
  r.check "L129" (_guard_6 ())
  r.check "L137" (_guard_7 ())
  r.check "L147" (_guard_8 ())
  r.check "L242" (_guard_9 ())
  r.check "L252" (_guard_10 ())
  r.check "L263" (_guard_11 ())
  r.finish

end IxCCTests.Xv.IsaTargetLiveTests
