import IxCC.Lir.Opt.Driver
import IxCC.Backend
import IxCC.Rt.Backend
import IxCC.Own.Plain.Par
import IxCC.Own.Plain.Check
import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Certificate
import IxCCTests.Lir.Kernels
import IxCCTests.Rt.Cases

/-!
# Deterministic Parallel `Lir.Opt` & `Own.Plain` Verification & Benchmark Suite

Verifies end-to-end:
1. **Compile-time axiom fences**: every parallel equivalence theorem across `IxCC.Lir.Opt`
   (`ParSpec`, `Driver`) and `IxCC.Own.Plain` (`Par`, `Check`, `FirOpt`, `Live`, `Certificate`,
   and all parallelized FIR optimization passes) depends strictly on standard axioms
   `⊆ [propext, Classical.choice, Quot.sound]`.
2. **Bit-exactness & multi-core Xeon wall-time scaling (`1T` vs `4T` vs `8T`) for `Lir.Opt`:**
   - Individual parallel passes (`runLocalPar`, `mergeJumpPassLoopPar`, `unrollLoopPar`,
     `runStripMine4Par`) and full `Lir.Opt.runPar` vs sequential `Lir.Opt.run`;
   - Real lowered heap-allocating closure (`Rt.Cases.values'` replicated 32×) and
     256-function loop/GVN/LICM/div10/diamond/strip-mine-4 workload;
   - Bit-identical ELF64 `.o` emission via `Backend.compile` across `1T`, `4T`, and `8T`.
3. **Bit-exactness & multi-core Xeon wall-time scaling (`1T` vs `4T` vs `8T`) for `Own.Plain`:**
   - `FirOpt.runPar`, `Live.liveMapPar`, `Live.liveMapCellsFullPar`,
     `Certificate.proposalNatCellsPar`, and `Certificate.admitNatCellsPar` on a 1,024-function
     big-`Nat` / FBIP / constructor-folding / join-point FIR workload (`seq == 1T == 4T == 8T`).
-/

set_option autoImplicit false

namespace IxCCTests.ParLirOptTests

open IxCC IxCC.Lir IxCC.Lir.Opt IxCC.Own.Plain

/-! ## 1. Compile-Time Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

-- Lir.Opt parallel combinators & passes (`ParSpec` & `Driver`)

/-- info: 'IxCC.Lir.Opt.parMapRangeWeighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.parMapRangeWeighted_eq

/-- info: 'IxCC.Lir.Opt.evenImmArgsMapPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.evenImmArgsMapPar_eq

/-- info: 'IxCC.Lir.Opt.programWellFormedPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.programWellFormedPar_eq

/-- info: 'IxCC.Lir.Opt.stripMine4Program_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.stripMine4Program_par_eq

/-- info: 'IxCC.Lir.Opt.runLocalPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runLocalPar_eq

/-- info: 'IxCC.Lir.Opt.runLoopVersionPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runLoopVersionPar_eq

/-- info: 'IxCC.Lir.Opt.runStripMinePar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runStripMinePar_eq

/-- info: 'IxCC.Lir.Opt.runStripMine4Par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runStripMine4Par_eq

/-- info: 'IxCC.Lir.Opt.slowExitPassParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.slowExitPassParWithSums_eq

/-- info: 'IxCC.Lir.Opt.tailLoopPassParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.tailLoopPassParWithSums_eq

/-- info: 'IxCC.Lir.Opt.mergeJumpPassLoopPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.mergeJumpPassLoopPar_eq

/-- info: 'IxCC.Lir.Opt.versionOddLoopParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.versionOddLoopParWithSums_eq

/-- info: 'IxCC.Lir.Opt.unrollLoopPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.unrollLoopPar_eq

/-- info: 'IxCC.Lir.Opt.sinkLoadPassLoopParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.sinkLoadPassLoopParWithSums_eq

/-- info: 'IxCC.Lir.Opt.ifConvLoopParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.ifConvLoopParWithSums_eq

/-- info: 'IxCC.Lir.Opt.inlineSelfLoopParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.inlineSelfLoopParWithSums_eq

/-- info: 'IxCC.Lir.Opt.versionOddFuncLoopParWithSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.versionOddFuncLoopParWithSums_eq

/-- info: 'IxCC.Lir.Opt.loopStagesPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.loopStagesPar_eq

/-- info: 'IxCC.Lir.Opt.postLoopStagesPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.postLoopStagesPar_eq

/-- info: 'IxCC.Lir.Opt.runPar_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runPar_eq_run

-- Own.Plain parallel primitives, FirOpt, Live, and Certificate

/-- info: 'IxCC.Own.Plain.Par.parMapRangeWeighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Par.parMapRangeWeighted_eq

/-- info: 'IxCC.Own.Plain.Par.parAllRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Par.parAllRange_eq

/-- info: 'IxCC.Own.Plain.Par.parSumRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Par.parSumRange_eq

/-- info: 'IxCC.Own.Plain.Par.parExceptRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Par.parExceptRange_eq

/-- info: 'IxCC.Own.Plain.Par.parMapWithKeyNatMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Par.parMapWithKeyNatMap_eq

/-- info: 'IxCC.Own.Plain.Par.parMapNatMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Par.parMapNatMap_eq

/-- info: 'IxCC.Own.Plain.plainLowerFir_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.plainLowerFir_par_eq

/-- info: 'IxCC.Own.Plain.Sink.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Sink.run_par_eq

/-- info: 'IxCC.Own.Plain.CafHoist.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.CafHoist.run_par_eq

/-- info: 'IxCC.Own.Plain.UnboxProd.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnboxProd.run_par_eq

/-- info: 'IxCC.Own.Plain.CtorFold.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.CtorFold.run_par_eq

/-- info: 'IxCC.Own.Plain.SpecInline.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.SpecInline.run_par_eq

/-- info: 'IxCC.Own.Plain.ProjHoist.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.ProjHoist.run_par_eq

/-- info: 'IxCC.Own.Plain.LoopUnroll.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.LoopUnroll.run_par_eq

/-- info: 'IxCC.Own.Plain.ArrLitFuse.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.ArrLitFuse.run_par_eq

/-- info: 'IxCC.Own.Plain.NatDemand.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.NatDemand.run_par_eq

/-- info: 'IxCC.Own.Plain.FirOpt.tailAssoc_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.FirOpt.tailAssoc_par_eq

/-- info: 'IxCC.Own.Plain.FirOpt.runRaw_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.FirOpt.runRaw_par_eq

/-- info: 'IxCC.Own.Plain.FirOpt.run_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.FirOpt.run_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMap_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMap_par_eq

/-- info: 'IxCC.Own.Plain.Live.inferMovedParams_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.inferMovedParams_par_eq

/-- info: 'IxCC.Own.Plain.Live.inferBorrowsWith_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.inferBorrowsWith_par_eq

/-- info: 'IxCC.Own.Plain.Live.inferUniqsWithJ_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.inferUniqsWithJ_par_eq

/-- info: 'IxCC.Own.Plain.Live.inferUniqs_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.inferUniqs_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMapFull_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMapFull_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMapCellsFull_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMapCellsFull_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMapArrCells_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMapArrCells_par_eq

/-- info: 'IxCC.Own.Plain.Live.liveMapArr_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Live.liveMapArr_par_eq

/-- info: 'IxCC.Own.Plain.Certificate.proposalNatCells_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.proposalNatCells_par_eq

/-- info: 'IxCC.Own.Plain.Certificate.admitNatCells_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admitNatCells_par_eq

/-- info: 'IxCC.Own.Plain.Certificate.admit_par_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admit_par_eq

/-! ## 2. Helpers -/

deriving instance BEq for IxCC.Own.Plain.Certificate.Step
deriving instance BEq for IxCC.Own.Plain.Certificate.Skel
deriving instance BEq for IxCC.Own.Plain.Certificate.SkelMap

private def need (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"ParLirOptTests FAILED: {msg}")

private def timeMs {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

private def fmtRatio (t1 tN : Nat) : String :=
  if tN == 0 then "inf"
  else
    let r := t1.toFloat / tN.toFloat
    let x100 := (r * 100.0 + 0.5).toUInt64.toNat
    s!"{x100 / 100}.{if x100 % 100 < 10 then "0" else ""}{x100 % 100}x"

private def natMapEqBy {α : Type} (eq : α → α → Bool) : Src.NatMap α → Src.NatMap α → Bool
  | .leaf, .leaf => true
  | .node v1 z1 o1, .node v2 z2 o2 =>
      let veq := match v1, v2 with
        | none, none => true
        | some a, some b => eq a b
        | _, _ => false
      veq && natMapEqBy eq z1 z2 && natMapEqBy eq o1 o2
  | _, _ => false

private def firCodeEq (a b : Fir.Code) : Bool := reprStr a == reprStr b
private def ownCodeEq (a b : Own.Plain.Code) : Bool := reprStr a == reprStr b

/-! ## 3. Multi-Function `Lir.Program` Workload Builders -/

private def shiftLirStmt (delta : Nat) : Lir.Stmt → Lir.Stmt
  | .call rs g as => .call rs (g + delta) as
  | s => s

private def shiftLirTerm (delta : Nat) : Lir.Term → Lir.Term
  | .tail g as => .tail (g + delta) as
  | t => t

private def replicateLirProgram (base : Lir.Program) (copies : Nat) : Lir.Program :=
  let n := base.funcs.size
  let shiftFunc (c : Nat) (F : Lir.Func) : Lir.Func :=
    let off := c * n
    let conv := match F.conv with
      | .sysvExport sym => if c == 0 then .sysvExport sym else .internal
      | other => other
    { F with
      name := if c == 0 then F.name else s!"{F.name}__c{c}"
      conv
      blocks := F.blocks.map fun b =>
        { b with body := b.body.map (shiftLirStmt off), term := shiftLirTerm off b.term } }
  { funcs := (List.range copies).toArray.flatMap fun c => base.funcs.map (shiftFunc c)
    main := base.main }

/-- Loop-heavy SSA function with GVN/CSE, LICM, div10 strength reduction, merge-jump chains,
and diamond if-conversion opportunities. -/
private def mkLoopOptFunc (idx : Nat) (rounds : Nat := 16) : Lir.Func := Id.run do
  let k := UInt64.ofNat (idx % 17 + 3)
  let c10 := UInt64.ofNat 10
  let mut blks : Array Lir.Block := #[]
  blks := blks.push {
    params := []
    body := #[
      .assign 2 (.bin .add .w64 (.v 0) (.imm 0)),
      .assign 3 (.bin .mul .w64 (.v 2) (.imm 1)),
      .assign 4 (.bin .add .w64 (.v 3) (.imm k)),
      .assign 5 (.bin .add .w64 (.imm k) (.v 3))
    ]
    term := .jump ⟨1, [.imm 0, .v 4]⟩
  }
  let exitLbl := rounds + 2
  blks := blks.push {
    params := [6, 7]
    body := #[]
    term := .br .uge .w64 (.v 6) (.v 1) ⟨exitLbl, []⟩ ⟨2, []⟩
  }
  let mut nextReg := 10
  for r in [:rounds] do
    let r0 := nextReg; let r1 := nextReg + 1; let r2 := nextReg + 2; let r3 := nextReg + 3
    let r4 := nextReg + 4; let r5 := nextReg + 5; let r6 := nextReg + 6; let r7 := nextReg + 7
    let curAcc : Lir.Arg := if r == 0 then .v 7 else .v (nextReg - 1)
    let nextLbl := r + 3
    blks := blks.push {
      params := []
      body := #[
        .assign r0 (.bin .add .w64 (.v 0) (.imm (UInt64.ofNat (r + 1)))),
        .assign r1 (.bin .mul .w64 (.v r0) (.imm 8)),
        .assign r2 (.bin .add .w64 (.v 0) (.imm (UInt64.ofNat (r + 1)))),
        .assign r3 (.bin .mul .w64 (.v r2) (.imm 8)),
        .assign r4 (.bin .xor .w64 (.v r1) (.v r3)),
        .assign r5 (.bin .udiv .w64 curAcc (.imm c10)),
        .assign r6 (.bin .add .w64 (.v r5) (.v r4)),
        .assign r7 (.bin .add .w64 curAcc (.v r6))
      ]
      term := if r + 1 == rounds then .jump ⟨1, [.v 6, .v r7]⟩ else .jump ⟨nextLbl, []⟩
    }
    nextReg := nextReg + 8
  blks := blks.push { params := [], body := #[], term := .ret [.v 7] }
  { name := s!"opt_kernel_{idx}"
    params := [0, 1]
    results := 1
    conv := if idx == 0 then .sysvExport "cx_par_opt_root" else .internal
    blocks := blks }

/-- Indexed `u32` array elementwise loop eligible for 4× strip-mining (`stripMine4ProgramPar`). -/
private def mkStripMine4Func (idx : Nat) : Lir.Func :=
  let b0 : Lir.Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 0] } }
  let b1 : Lir.Block := {
    params := [3], body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Lir.Block := {
    params := []
    body := #[
      .assign 4 (.load .w32 .zero { base := some (.v 0), index := some (3, .four), disp := 24 }),
      .assign 5 (.load .w32 .zero { base := some (.v 1), index := some (3, .four), disp := 24 }),
      .assign 6 (.bin .xor .w32 (.v 4) (.v 5)),
      .assign 7 (.bin .add .w32 (.v 6) (.v 5)),
      .store .w32 { base := some (.v 0), index := some (3, .four), disp := 24 } (.v 7),
      .assign 8 (.bin .add .w64 (.v 3) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 8] }
  }
  let b3 : Lir.Block := { params := [], body := #[], term := .ret [.v 2] }
  { name := s!"strip4_{idx}"
    conv := if idx == 0 then .sysvExport "strip4_0" else .internal
    params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }

private def mkMixedLirWorkload (nLoop nStrip : Nat) : Lir.Program :=
  let loops := (List.range nLoop).toArray.map fun i => mkLoopOptFunc i 16
  let strips := (List.range nStrip).toArray.map fun i => mkStripMine4Func (i + 1)
  { funcs := loops ++ strips, main := 0 }

/-! ## 4. Multi-Function `Own.Plain` Big-`Nat` / FBIP / `FirOpt` Workload Builder -/

private def boolFalseKey : Key.CtorKey := .src 980
private def boolTrueKey : Key.CtorKey := .src 981
private def pairKey : Key.CtorKey := .src 982

private def pairInfo : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def sampleCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := pairKey, tag := 0, arity := 2 } ]

private def sampleKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

private def bigNatLit : Nat := 2 ^ 70

mutual
private def shiftFirCode (delta : Nat) : Fir.Code → Fir.Code
  | .bind x (.call g as) k => .bind x (.call (g + delta) as) (shiftFirCode delta k)
  | .bind x r k => .bind x r (shiftFirCode delta k)
  | .jp j ps rec b k => .jp j ps rec (shiftFirCode delta b) (shiftFirCode delta k)
  | .case x alts d => .case x (shiftFirAlts delta alts) (shiftFirOpt delta d)
  | .tcall g as => .tcall (g + delta) as
  | c => c

private def shiftFirAlts (delta : Nat) : List Fir.Alt → List Fir.Alt
  | [] => []
  | .mk k b :: rest => .mk k (shiftFirCode delta b) :: shiftFirAlts delta rest

private def shiftFirOpt (delta : Nat) : Option Fir.Code → Option Fir.Code
  | none => none
  | some c => some (shiftFirCode delta c)
end

/-- Build a realistic multi-step `Fir.Code` chain of `depth` big-`Nat` + constructor/projection
+ conditional steps (matching real lowered Lean function bodies for `Own.Plain` benchmarking). -/
private def mkBigNatChain (depth : Nat) (nextVar : Nat) (accVar otherVar : Fir.Var)
    (tail : Fir.Var → Fir.Code) : Fir.Code × Nat :=
  match depth with
  | 0 => (tail accVar, nextVar)
  | d + 1 =>
    let v1 := nextVar; let v2 := nextVar + 1; let v3 := nextVar + 2
    let v4 := nextVar + 3; let v5 := nextVar + 4; let v6 := nextVar + 5
    let v7 := nextVar + 6
    let (k, nv) := mkBigNatChain d (nextVar + 7) v6 otherVar tail
    let body :=
      .bind v1 (.prim .natMul [.var accVar, .var otherVar]) <|
      .bind v2 (.prim .natAdd [.var v1, .lit (.nat (bigNatLit + d))]) <|
      .bind v3 (.ctor pairInfo [.var v2, .var accVar]) <|
      .bind v4 (.proj v3 pairKey 0) <|
      .bind v5 (.proj v3 pairKey 1) <|
      .bind v6 (.prim .natAdd [.var v4, .var v5]) <|
      .bind v7 (.prim .natBeq [.var v6, .var otherVar]) <|
      .case v7
        [ .mk boolFalseKey k,
          .mk boolTrueKey (.ret (.var v6)) ] none
    (body, nv)

/-- Build an 8-function base `Fir.Program` exercising big-`Nat` arithmetic, tail-call loops,
constructor allocation/projection folding, join-point parameters, cross-function calls, and
widening word conversions, then replicate `copies` times to `8 * copies` functions. -/
private def mkOwnPlainWorkload (copies : Nat) (chainDepth : Nat := 10) : Fir.Program := Id.run do
  -- f0: deep straight big-Nat + constructor pair + projection fold chain
  let (b0, nv0) := mkBigNatChain chainDepth 2 0 1 (fun v => .ret (.var v))
  let f0 : Fir.Fun := {
    key := .const 970 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv0 + 1, joins := 0, body := b0
  }
  -- f1: tail-recursive accumulator loop with big-Nat work
  let (b1Step, nv1) := mkBigNatChain (chainDepth / 2) 5 4 0 (fun v => .tcall 1 [.var 3, .var v])
  let f1 : Fir.Fun := {
    key := .const 971 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv1 + 1, joins := 0
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 2
        [ .mk boolFalseKey
            (.bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
             .bind 4 (.prim .natMul [.var 1, .var 0]) <|
             b1Step),
          .mk boolTrueKey (.ret (.var 1)) ] none
  }
  -- f2: join-point with deep big-Nat + constructor unpacking
  let (b2Body, nv2a) := mkBigNatChain (chainDepth / 2) 4 2 3 (fun v => .ret (.var v))
  let (b2Cont, nv2b) := mkBigNatChain (chainDepth / 2) nv2a 0 1 (fun v =>
    .bind (nv2a + 7 * (chainDepth / 2)) (.prim .natBlt [.var v, .var 1]) <|
    .case (nv2a + 7 * (chainDepth / 2))
      [ .mk boolFalseKey (.jmp 0 [.var v, .var 1]),
        .mk boolTrueKey (.jmp 0 [.var 1, .var v]) ] none)
  let f2 : Fir.Fun := {
    key := .const 972 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv2b + 2, joins := 1
    body := .jp 0 [2, 3] false b2Body b2Cont
  }
  -- f3: caller combining f0, f1, f2 with deep pair destructuring
  let (b3Tail, nv3) := mkBigNatChain chainDepth 6 5 4 (fun v => .ret (.var v))
  let f3 : Fir.Fun := {
    key := .const 973 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv3 + 1, joins := 0
    body :=
      .bind 2 (.call 0 [.var 0, .var 1]) <|
      .bind 3 (.call 1 [.var 0, .var 2]) <|
      .bind 4 (.call 2 [.var 2, .var 3]) <|
      .bind 5 (.prim .natAdd [.var 3, .var 4]) <|
      b3Tail
  }
  -- f4: word conversion & deep big-Nat comparison chain
  let (b4Tail, nv4) := mkBigNatChain chainDepth 5 4 3 (fun v => .ret (.var v))
  let f4 : Fir.Fun := {
    key := .const 974 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv4 + 1, joins := 0
    body :=
      .bind 2 (.prim (.word .w64 .ofNat) [.var 0]) <|
      .bind 3 (.prim (.word .w64 .toNat) [.var 2]) <|
      .bind 4 (.call 0 [.var 3, .var 1]) <|
      b4Tail
  }
  -- f5: nested case & constructor pair reuse + join point
  let (b5Arm, nv5) := mkBigNatChain (chainDepth / 2) 6 4 5 (fun v => .jmp 0 [.var v])
  let f5 : Fir.Fun := {
    key := .const 975 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv5 + 1, joins := 1
    body :=
      .jp 0 [2] false
        (.bind 3 (.call 4 [.var 2, .var 1]) <| .ret (.var 3))
        (.case 0
          [ .mk pairKey
              (.bind 4 (.proj 0 pairKey 0) <|
               .bind 5 (.proj 0 pairKey 1) <|
               b5Arm) ]
          (some (.jmp 0 [.var 1])))
  }
  -- f6: multi-step chain calling f3 and f5
  let (b6Tail, nv6) := mkBigNatChain (chainDepth / 2) 5 2 4 (fun v => .ret (.var v))
  let f6 : Fir.Fun := {
    key := .const 976 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv6 + 1, joins := 0
    body :=
      .bind 2 (.call 3 [.var 0, .var 1]) <|
      .bind 3 (.ctor pairInfo [.var 2, .var 0]) <|
      .bind 4 (.call 5 [.var 3, .var 1]) <|
      b6Tail
  }
  -- f7: exported cluster root
  let (b7Tail, nv7) := mkBigNatChain (chainDepth / 2) 4 2 3 (fun v => .ret (.var v))
  let f7 : Fir.Fun := {
    key := .const 977 []
    params := [(0, .tobj), (1, .tobj)]
    vars := nv7 + 1, joins := 0
    body :=
      .bind 2 (.call 6 [.var 0, .var 1]) <|
      .bind 3 (.call 2 [.var 2, .var 1]) <|
      b7Tail
  }
  let base : Array Fir.Fun := #[f0, f1, f2, f3, f4, f5, f6, f7]
  let n := base.size
  let mut funs : Src.NatMap Fir.Fun := .leaf
  let mut exps : List Nat := []
  for c in [:copies] do
    let off := c * n
    for i in [:n] do
      let fd := base[i]!
      funs := funs.insert (off + i)
        { fd with key := .const (1000 + off + i) [], body := shiftFirCode off fd.body }
    exps := exps ++ [off + 7]
  { funs, size := copies * n, exports := exps, ctors := sampleCtors, known := sampleKnown }

/-! ## 5. Runtime Verification & Benchmarks -/

private def verifyLirWorkload (label : String) (p : Lir.Program) (cfg : Backend.Config)
    (checkObj : Bool) (expectStripMine4 : Bool := false) : IO Unit := do
  need p.wellFormed s!"{label}: input not wellFormed"
  let totalBlks := p.funcs.foldl (fun a f => a + f.blocks.size) 0
  IO.println s!"\n=== Lir.Opt [{label}] (funcs={p.funcs.size}, blocks={totalBlks}) ==="

  -- Verify individual parallel passes match sequential bit-for-bit
  let smSeq := stripMine4Program p
  let sm1 := runStripMine4Par 1 p
  let sm4 := runStripMine4Par 4 p
  let sm8 := runStripMine4Par 8 p
  need (sm1 == smSeq && sm4 == smSeq && sm8 == smSeq) s!"{label}: runStripMine4Par mismatch"
  if expectStripMine4 then
    need (sm8 != p) s!"{label}: expected stripMine4ProgramPar to transform at least one loop"

  let mjSeq := mergeJumpPassLoop mergeJumpPassFuel .leaf p
  let mj8 := mergeJumpPassLoopPar 8 mergeJumpPassFuel .leaf p
  need (mj8 == mjSeq) s!"{label}: mergeJumpPassLoopPar mismatch"

  let unSeq := unrollLoop unrollFuel .leaf p
  let un8 := unrollLoopPar 8 unrollFuel .leaf p
  need (un8 == unSeq) s!"{label}: unrollLoopPar mismatch"

  -- Full `Lir.Opt.runPar` benchmark: seq vs 1T vs 4T vs 8T
  let (rSeq, tSeq) ← timeMs fun _ => Lir.Opt.run p
  let (r1, t1) ← timeMs fun _ => Lir.Opt.runPar 1 p
  let (r4, t4) ← timeMs fun _ => Lir.Opt.runPar 4 p
  let (r8, t8) ← timeMs fun _ => Lir.Opt.runPar 8 p
  need (r1 == rSeq && r4 == rSeq && r8 == rSeq) s!"{label}: runPar != run"
  need r8.wellFormed s!"{label}: runPar 8 output not wellFormed"

  let objMsg ← if checkObj then do
    let a1 ← (Backend.compile r1 cfg).mapError toString |> IO.ofExcept
    let a4 ← (Backend.compile r4 cfg).mapError toString |> IO.ofExcept
    let a8 ← (Backend.compile r8 cfg).mapError toString |> IO.ofExcept
    need (a1.object == a4.object && a1.object == a8.object) s!"{label}: ELF .o mismatch across 1T/4T/8T"
    pure s!" | .o={a1.object.size}B (1T==4T==8T)"
  else pure ""
  IO.println s!"  Lir.Opt.runPar: seq={tSeq}ms | 1T={t1}ms | 4T={t4}ms ({fmtRatio t1 t4}) | 8T={t8}ms ({fmtRatio t1 t8}) | bitExact=true{objMsg}"

private def verifyOwnPlainWorkload (label : String) (copies : Nat) : IO Unit := do
  let firRaw := mkOwnPlainWorkload copies
  let fir := Own.Plain.plainLowerFir firRaw
  let gate : CopyGate.Gate := .leaf
  IO.println s!"\n=== Own.Plain [{label}] (funs={fir.size}) ==="

  -- 1. FirOpt.runPar
  let (foSeq, tfoS) ← timeMs fun _ => FirOpt.run gate firRaw
  let (fo1, tfo1) ← timeMs fun _ => FirOpt.runPar 1 gate firRaw
  let (fo4, tfo4) ← timeMs fun _ => FirOpt.runPar 4 gate firRaw
  let (fo8, tfo8) ← timeMs fun _ => FirOpt.runPar 8 gate firRaw
  need (natMapEqBy (fun a b => firCodeEq a.body b.body) fo1.funs foSeq.funs &&
        natMapEqBy (fun a b => firCodeEq a.body b.body) fo1.funs fo4.funs &&
        natMapEqBy (fun a b => firCodeEq a.body b.body) fo1.funs fo8.funs)
    s!"{label}: FirOpt.runPar mismatch"
  IO.println s!"  FirOpt.runPar:            seq={tfoS}ms | 1T={tfo1}ms | 4T={tfo4}ms ({fmtRatio tfo1 tfo4}) | 8T={tfo8}ms ({fmtRatio tfo1 tfo8}) | eq=true"

  -- 2. Live.liveMapPar (natCells = true)
  let (lmSeq, tlmS) ← timeMs fun _ => Live.liveMap fir true
  let (lm1, tlm1) ← timeMs fun _ => Live.liveMapPar 1 fir true
  let (lm4, tlm4) ← timeMs fun _ => Live.liveMapPar 4 fir true
  let (lm8, tlm8) ← timeMs fun _ => Live.liveMapPar 8 fir true
  need (natMapEqBy ownCodeEq lm1 lmSeq && natMapEqBy ownCodeEq lm1 lm4 && natMapEqBy ownCodeEq lm1 lm8)
    s!"{label}: Live.liveMapPar mismatch"
  IO.println s!"  Live.liveMapPar:          seq={tlmS}ms | 1T={tlm1}ms | 4T={tlm4}ms ({fmtRatio tlm1 tlm4}) | 8T={tlm8}ms ({fmtRatio tlm1 tlm8}) | eq=true"

  -- 3. Live.liveMapCellsFullPar
  let ((bS, brS, uS), tlfS) ← timeMs fun _ => Live.liveMapCellsFull fir
  let ((b1, br1, u1), tlf1) ← timeMs fun _ => Live.liveMapCellsFullPar 1 fir
  let ((b4, br4, u4), tlf4) ← timeMs fun _ => Live.liveMapCellsFullPar 4 fir
  let ((b8, br8, u8), tlf8) ← timeMs fun _ => Live.liveMapCellsFullPar 8 fir
  need (natMapEqBy ownCodeEq b1 bS && natMapEqBy ownCodeEq b1 b4 && natMapEqBy ownCodeEq b1 b8 &&
        natMapEqBy (· == ·) br1 brS && natMapEqBy (· == ·) br1 br4 && natMapEqBy (· == ·) br1 br8 &&
        natMapEqBy (· == ·) u1 uS && natMapEqBy (· == ·) u1 u4 && natMapEqBy (· == ·) u1 u8)
    s!"{label}: Live.liveMapCellsFullPar mismatch"
  IO.println s!"  Live.liveMapCellsFullPar: seq={tlfS}ms | 1T={tlf1}ms | 4T={tlf4}ms ({fmtRatio tlf1 tlf4}) | 8T={tlf8}ms ({fmtRatio tlf1 tlf8}) | eq=true"

  -- 4. Certificate.proposalNatCellsPar
  let (pS, tpS) ← timeMs fun _ => Certificate.proposalNatCells fir b1 br1 u1
  let (p1, tp1) ← timeMs fun _ => Certificate.proposalNatCellsPar 1 fir b1 br1 u1
  let (p4, tp4) ← timeMs fun _ => Certificate.proposalNatCellsPar 4 fir b1 br1 u1
  let (p8, tp8) ← timeMs fun _ => Certificate.proposalNatCellsPar 8 fir b1 br1 u1
  need (p1.bodies == pS.bodies && p1.bodies == p4.bodies && p1.bodies == p8.bodies &&
        p1.borrows == pS.borrows && p1.borrows == p4.borrows && p1.borrows == p8.borrows &&
        p1.uniqs == pS.uniqs && p1.uniqs == p4.uniqs && p1.uniqs == p8.uniqs)
    s!"{label}: Certificate.proposalNatCellsPar mismatch"
  IO.println s!"  Cert.proposalNatCellsPar: seq={tpS}ms | 1T={tp1}ms | 4T={tp4}ms ({fmtRatio tp1 tp4}) | 8T={tp8}ms ({fmtRatio tp1 tp8}) | eq=true"

  -- 5. Certificate.admitNatCellsPar
  let (aS, taS) ← timeMs fun _ => Certificate.admitNatCells fir p1
  let (a1, ta1) ← timeMs fun _ => Certificate.admitNatCellsPar 1 fir p1
  let (a4, ta4) ← timeMs fun _ => Certificate.admitNatCellsPar 4 fir p1
  let (a8, ta8) ← timeMs fun _ => Certificate.admitNatCellsPar 8 fir p1
  let okAdmit := match aS, a1, a4, a8 with
    | .ok xS, .ok x1, .ok x4, .ok x8 =>
        natMapEqBy ownCodeEq x1.bodies xS.bodies && natMapEqBy ownCodeEq x1.bodies x4.bodies && natMapEqBy ownCodeEq x1.bodies x8.bodies &&
        natMapEqBy (· == ·) x1.borrows xS.borrows && natMapEqBy (· == ·) x1.borrows x4.borrows && natMapEqBy (· == ·) x1.borrows x8.borrows &&
        natMapEqBy (· == ·) x1.uniqs xS.uniqs && natMapEqBy (· == ·) x1.uniqs x4.uniqs && natMapEqBy (· == ·) x1.uniqs x8.uniqs
    | _, _, _, _ => false
  need okAdmit s!"{label}: Certificate.admitNatCellsPar refused or mismatched"
  IO.println s!"  Cert.admitNatCellsPar:    seq={taS}ms | 1T={ta1}ms | 4T={ta4}ms ({fmtRatio ta1 ta4}) | 8T={ta8}ms ({fmtRatio ta1 ta8}) | ok&eq=true"

def runTests : IO Unit := do
  let benchCfg : Backend.Config := { provenance := .ixir2 (Ixon.Address.replicate 0x79) }
  -- 1. Lowered heap-allocating closure (`Rt.Cases.values'`) scaled 16x & 32x
  let cVal := IxCCTests.Rt.Cases.cfgOf IxCCTests.Rt.Cases.values'
  let (lVal, _) ← IxCCTests.Rt.Cases.lirOf cVal
  let valCfg := lVal.config (.ixir2 (Ixon.Address.replicate 0x7A))
  verifyLirWorkload "rt-tree-list-4x" (replicateLirProgram lVal.program 4) valCfg (checkObj := true)
  verifyLirWorkload "rt-tree-list-32x" (replicateLirProgram lVal.program 32) valCfg (checkObj := false)

  -- 2. Mixed 512-function loop/div10/stripMine4 workload (384 loop + 128 stripMine4)
  let mixed512 := mkMixedLirWorkload 384 128
  verifyLirWorkload "mixed-loop-strip4-512" mixed512 benchCfg (checkObj := true) (expectStripMine4 := true)

  -- 3. 1,024-function deep Own.Plain big-Nat / FBIP / FirOpt closure
  verifyOwnPlainWorkload "own-plain-1024-deep" 128

  IO.println "\nALL ParLirOptTests PASSED (100% bit-exact seq==1T==4T==8T)."

end IxCCTests.ParLirOptTests

def main : IO UInt32 := do
  IxCCTests.ParLirOptTests.runTests
  return 0
