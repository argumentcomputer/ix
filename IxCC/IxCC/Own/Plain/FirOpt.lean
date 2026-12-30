import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist
import IxCC.Own.Plain.TailAssoc
import IxCC.Own.Plain.UnboxProd
import IxCC.Own.Plain.ArityRaise
import IxCC.Own.Plain.SmallInline
import IxCC.Own.Plain.CtorFold
import IxCC.Own.Plain.UnboxReturn
import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.ProjHoist
import IxCC.Own.Plain.LoopUnroll
import IxCC.Own.Plain.ArrLitFuse
import IxCC.Own.Plain.NatDemand
import IxCC.Own.Plain.PreLoopAlias
import IxCC.Own.Plain.WordToNatFuse
import IxCC.Own.Plain.UntailBorrow
import IxCC.Own.Plain.AlphaRename
import IxCC.Own.Plain.Check

/-! # Combined certified FIR optimization pipeline (`IxCC.Own.Plain.FirOpt`)

Composes the formally proved `Fir.Program → Fir.Program` passes before ownership placement:
1. `Own.Plain.Sink`: sinks pure bindings into branches;
2. `Own.Plain.CafHoist`: hoists 0-arity pure CAFs (direct or bundled) to program exports;
3. `Own.Plain.TailAssoc`: associative/commutative accumulator introduction (`TRE`) for self-recursive scalar arithmetic functions;
4. `Own.Plain.UnboxProd`: loop-carried constructed-product worker-wrapper unboxing;
5. `Own.Plain.ArityRaise`: worker-wrapper arity raising for non-escaping single-constructor record/struct parameters (two rounds);
6. `Own.Plain.SmallInline`: non-recursive DAG small-helper & single-use inliner (2 bottom-up rounds);
   it and `UnboxReturn` are the passes that copy a function's body into its callers, and both
   consult the copy gate `A` (`CopyGate.mayCopy`): asserted code is copied only into callers whose
   assertions subsume it. The passes that create workers (`TailAssoc`, `UnboxProd`, `ArityRaise`,
   `UnboxProd`'s return workers) key them `.worker`/`.spec` of the original key or keep that key,
   so a worker keeps its origin and is checked under its origin's assertions;
7. `Own.Plain.UnboxReturn`: multi-value return unboxing for small single-constructor record returns;
8. `Own.Plain.SpecInline`: join-point constructor parameter unpacking and dead constructor cleanup;
9. `Own.Plain.ProjHoist`: join-point hoisting, known-constructor `jp` case-inlining, top-down single-constructor `jp` unpacking, dominated `.proj` CSE, and pre-call canonical-constructor `.proj` hoisting;
10. `Own.Plain.Sink` (second pass): sinks constructor allocations left dead on hot arms after unboxing/inlining/folding;
11. `Own.Plain.LoopUnroll`: guard-hoisted constant-bound counted-loop straight-line specialization (`2 ≤ N ≤ 16`);
12. `Own.Plain.ArrLitFuse`: fuses single-use literal `List.nil`/`List.cons` → `arrOfList` chains (`≤ 32`) into direct `arrEmpty`/`arrReplicate` + `arrSet` builders and drops dead cons spines;
13. `Own.Plain.NatDemand`: static Nat-demand immediate narrowing for borrowed loads (`arrGet`/`proj`);
14. `Own.Plain.PreLoopAlias`: introduces fresh SSA aliases before mutating loop/self-recursive calls for `ensureUnique`;
15. `Own.Plain.WordToNatFuse`: folds `UInt*.toNat` directly into raw comparisons (`natBeq`/`natBle`/`natBlt`) and word `ofNat` narrowing;
16. `Own.Plain.UntailBorrow`: untails non-self acyclic borrow-poisoning tail calls so read-only callees retain `@borrowed` parameters;
17. `Own.Plain.AlphaRename`: restores monotone binder IDs and tight `fd.vars` bounds for `Cfg.Rc`.

`Own.Plain.Sink.run` and `Own.Plain.Sink.run_sim` remain untouched for existing callers and
fence tests. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir (Program)

/-- Run the certified FIR optimization pipeline, preserving surface contract metadata
(`contracts`, `result`, `letContracts`) for contract-aware ownership analysis and
written-contract enforcement (`writtenHonoured`). -/
def runRaw (A : CopyGate.Gate) (P : Fir.Program) : Fir.Program :=
  AlphaRename.run (UntailBorrow.run (WordToNatFuse.run (PreLoopAlias.run (NatDemand.run (ArrLitFuse.run (LoopUnroll.run (Sink.run
    (CtorFold.run (UnboxProd.step (CtorFold.run (ProjHoist.run (SpecInline.run (UnboxReturn.run A (CtorFold.run (SmallInline.run A (ArityRaise.run
      (UnboxProd.run (TailAssoc.run (CafHoist.run (Sink.run P))))))))))))))))))))

/-- Run the certified FIR optimization pipeline and normalize surface contract metadata
via `plainLowerFir` (identity whenever `programDomain = true`) so contract-annotated
programs enter the plain-RC checker/lowering pipeline while preserving exact `Fir.firRun`
semantics. -/
def run (A : CopyGate.Gate) (P : Fir.Program) : Fir.Program :=
  plainLowerFir (runRaw A P)

end IxCC.Own.Plain.FirOpt
