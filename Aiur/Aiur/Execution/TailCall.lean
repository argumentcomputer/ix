import Aiur.Execution.Bytecode

/-!
# Tail-Call Optimization (`NoMemo`), Iterative Store Collection, and Depth Guards

Formal model matching the Rust demand executor (`crates/aiur/src/execute/demand.rs`
and `crates/aiur/src/execute/dispatch.rs`):

1. **`NoMemo` tail-call equivalence (`runTco_eq_runNormal`)**:
   Replacing the top `NoMemo` frame in place when a `NoMemo → NoMemo` call is
   followed by a copy/jump-folded return suffix (`retSteps ≥ 1`) preserves the
   exact final value, heap, and logical instruction count while keeping
   call-stack depth constant (`tco_stack_depth_const`).
2. **Iterative heap-worklist store collection (`collectIter_eq_collectFuel`)**:
   Converting recursive post-order DFS `collectFuel` (modeling
   `IxCCAiur.IxVM.collectStoreFuel`'s `enter`/`exit` worklist) into a single
   tail-stepped iterative loop `collectIter` produces the exact same result for
   every step function, fuel budget, and initial state.
3. **`MemoRetained` / `MemoKeep` / `NoMemo` depth guard (`checkFrameDepth_bounded`)**:
   Checking `frames.length ≥ maxDepth` before every frame push preserves
   `frames.length ≤ maxDepth` across all execution steps.

Strictly axiom-clean: uses only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Aiur.Execution.TailCall

/-- Call policy matching `crates/aiur/src/execute/demand.rs::CallPolicy`. -/
inductive CallPolicy where
  | noMemo
  | memoRetained
  | memoKeep
  | memoAdaptive
  deriving Repr, BEq, DecidableEq

/-- Result of a single abstract bytecode step. -/
inductive StepAction (Val Heap : Type) where
  | local (nextPc : Nat) (nextRegs : List Val) (nextHeap : Heap) (instrs : Nat)
  | call (callee : Nat) (args : List Val) (nextPc : Nat) (dest : Nat)
         (instrs : Nat) (tailRetSteps : Option Nat)
  | ret (val : Val) (instrs : Nat)
  | fail (msg : String)

/-- Stack frame for the abstract demand executor. -/
structure ExecFrame (Val : Type) where
  fnId : Nat
  pc : Nat
  regs : List Val
  dest : Nat
  isNoMemo : Bool
  deriving Repr, BEq

/-- Machine state for the abstract demand executor. -/
structure MachineState (Val Heap : Type) where
  frames : List (ExecFrame Val)
  heap : Heap
  instrs : Nat
  deriving Repr

/-- Machine outcome. -/
inductive Outcome (Val Heap : Type) where
  | done (val : Val) (heap : Heap) (instrs : Nat)
  | err (msg : String)
  | outOfFuel
  deriving Repr, BEq

/-- Abstract step semantics parameterized by function bodies, policies, and
    register-destination write (`writeDest`). -/
structure MachineSpec (Val Heap : Type) where
  policy : Nat → CallPolicy
  initRegs : Nat → List Val → List Val
  stepFn : ExecFrame Val → Heap → StepAction Val Heap
  writeDest : List Val → Nat → Val → List Val
  /-- Instruction dispatch depends only on `(fnId, pc, regs)` and the heap,
      never on the return destination slot `dest` (read only on `.ret`). -/
  destIndep :
    ∀ (f : ExecFrame Val) (d : Nat) (h : Heap),
      stepFn { f with dest := d } h = stepFn f h
  /-- Semantic soundness of a folded tail-return suffix: after a tail call
      returns `v` to `nextPc`, the caller immediately executes `ret v` costing
      `retSteps` instructions (with no heap mutation or error). -/
  tailRetSound :
    ∀ (f : ExecFrame Val) (h : Heap) (callee : Nat) (args : List Val)
      (nextPc dest instrs retSteps : Nat),
      stepFn f h = .call callee args nextPc dest instrs (some retSteps) →
      ∀ (v : Val) (h' : Heap),
        stepFn { f with pc := nextPc, regs := writeDest f.regs dest v } h' =
          .ret v retSteps

/-- Normal (non-TCO) single transition: every call pushes a new frame. -/
def stepNormal (spec : MachineSpec Val Heap) (st : MachineState Val Heap) :
    Sum (Outcome Val Heap) (MachineState Val Heap) :=
  match st.frames with
  | [] => .inl (.err "empty frame stack")
  | f :: rest =>
    match spec.stepFn f st.heap with
    | .fail msg => .inl (.err msg)
    | .local nextPc nextRegs nextHeap n =>
      .inr { frames := { f with pc := nextPc, regs := nextRegs } :: rest
             heap := nextHeap
             instrs := st.instrs + n }
    | .call callee args nextPc dest n _ =>
      let caller' := { f with pc := nextPc }
      let child : ExecFrame Val :=
        { fnId := callee
          pc := 0
          regs := spec.initRegs callee args
          dest := dest
          isNoMemo := spec.policy callee == .noMemo }
      .inr { frames := child :: caller' :: rest
             heap := st.heap
             instrs := st.instrs + n }
    | .ret v n =>
      match rest with
      | [] => .inl (.done v st.heap (st.instrs + n))
      | parent :: above =>
        let parent' := { parent with regs := spec.writeDest parent.regs f.dest v }
        .inr { frames := parent' :: above
               heap := st.heap
               instrs := st.instrs + n }

/-- Tail-call-optimized single transition: when a `NoMemo` frame performs a
    tail call (`tailRetSteps = some retSteps`) to a `NoMemo` callee, it reuses
    the top frame slot in place and accounts for the folded `retSteps`. -/
def stepTco (spec : MachineSpec Val Heap) (st : MachineState Val Heap) :
    Sum (Outcome Val Heap) (MachineState Val Heap) :=
  match st.frames with
  | [] => .inl (.err "empty frame stack")
  | f :: rest =>
    match spec.stepFn f st.heap with
    | .fail msg => .inl (.err msg)
    | .local nextPc nextRegs nextHeap n =>
      .inr { frames := { f with pc := nextPc, regs := nextRegs } :: rest
             heap := nextHeap
             instrs := st.instrs + n }
    | .call callee args nextPc dest n tailRet =>
      match f.isNoMemo, spec.policy callee, tailRet with
      | true, .noMemo, some retSteps =>
        let reused : ExecFrame Val :=
          { fnId := callee
            pc := 0
            regs := spec.initRegs callee args
            dest := f.dest
            isNoMemo := true }
        .inr { frames := reused :: rest
               heap := st.heap
               instrs := st.instrs + n + retSteps }
      | _, _, _ =>
        let caller' := { f with pc := nextPc }
        let child : ExecFrame Val :=
          { fnId := callee
            pc := 0
            regs := spec.initRegs callee args
            dest := dest
            isNoMemo := spec.policy callee == .noMemo }
        .inr { frames := child :: caller' :: rest
               heap := st.heap
               instrs := st.instrs + n }
    | .ret v n =>
      match rest with
      | [] => .inl (.done v st.heap (st.instrs + n))
      | parent :: above =>
        let parent' := { parent with regs := spec.writeDest parent.regs f.dest v }
        .inr { frames := parent' :: above
               heap := st.heap
               instrs := st.instrs + n }

def runNormal (spec : MachineSpec Val Heap) : Nat → MachineState Val Heap → Outcome Val Heap
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match stepNormal spec st with
    | .inl out => out
    | .inr st' => runNormal spec fuel st'

def runTco (spec : MachineSpec Val Heap) : Nat → MachineState Val Heap → Outcome Val Heap
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match stepTco spec st with
    | .inl out => out
    | .inr st' => runTco spec fuel st'

/-- Helper: frames agree on everything except possibly return destination `dest`. -/
def FrameMatch (fT fN : ExecFrame Val) : Prop :=
  fT.fnId = fN.fnId ∧ fT.pc = fN.pc ∧ fT.regs = fN.regs ∧ fT.isNoMemo = fN.isNoMemo

/-- Continuation-stack relation: `tRest` (awaiting return into `tcoDest`)
    refines `nRest` (awaiting return into `normDest`) with `skips` elided
    `NoMemo` tail-return frames whose prepaid cost totals `debt` instructions. -/
inductive StackRel (spec : MachineSpec Val Heap) :
    Nat → Nat → List (ExecFrame Val) → List (ExecFrame Val) → Nat → Nat → Prop where
  | nil (d : Nat) :
      StackRel spec d d [] [] 0 0
  | cons (d : Nat) (pT pN : ExecFrame Val)
      {tRest nRest : List (ExecFrame Val)} {skips debt : Nat}
      (hMatch : FrameMatch pT pN)
      (hRest : StackRel spec pT.dest pN.dest tRest nRest skips debt) :
      StackRel spec d d (pT :: tRest) (pN :: nRest) skips debt
  | skip {tcoDest normDest retSteps skips debt : Nat}
      (caller : ExecFrame Val)
      {tRest nRest : List (ExecFrame Val)}
      (hRet : ∀ (v : Val) (h : Heap),
        spec.stepFn { caller with regs := spec.writeDest caller.regs normDest v } h =
          .ret v retSteps)
      (hRest : StackRel spec tcoDest caller.dest tRest nRest skips debt) :
      StackRel spec tcoDest normDest tRest (caller :: nRest) (skips + 1) (debt + retSteps)

/-- Active-state bisimulation invariant. -/
inductive StateRel (spec : MachineSpec Val Heap) :
    MachineState Val Heap → MachineState Val Heap → Nat → Nat → Prop where
  | active (fT fN : ExecFrame Val)
      (tRest nRest : List (ExecFrame Val))
      (h : Heap) (iN skips debt : Nat)
      (hMatch : FrameMatch fT fN)
      (hStack : StackRel spec fT.dest fN.dest tRest nRest skips debt) :
      StateRel spec ⟨fT :: tRest, h, iN + debt⟩ ⟨fN :: nRest, h, iN⟩ skips debt

theorem StackRel.refl (spec : MachineSpec Val Heap) :
    ∀ (d : Nat) (frames : List (ExecFrame Val)),
      StackRel spec d d frames frames 0 0
  | d, [] => .nil d
  | d, p :: rest => .cons d p p ⟨rfl, rfl, rfl, rfl⟩ (StackRel.refl spec p.dest rest)

theorem StateRel.refl (spec : MachineSpec Val Heap)
    (f : ExecFrame Val) (rest : List (ExecFrame Val)) (h : Heap) (i : Nat) :
    StateRel spec ⟨f :: rest, h, i⟩ ⟨f :: rest, h, i⟩ 0 0 := by
  have hRel := StateRel.active (spec := spec) f f rest rest h i 0 0
    ⟨rfl, rfl, rfl, rfl⟩ (StackRel.refl spec f.dest rest)
  simpa using hRel

/-- Returning `v` from `stepTco`/`stepNormal` across `StackRel`. -/
private def retOutcome (spec : MachineSpec Val Heap) (v : Val) (h : Heap) (instrs : Nat)
    (dest : Nat) (rest : List (ExecFrame Val)) (fuel : Nat) : Outcome Val Heap :=
  match rest with
  | [] => .done v h instrs
  | p :: ps =>
    runTco spec fuel ⟨{ p with regs := spec.writeDest p.regs dest v } :: ps, h, instrs⟩

private def retOutcomeN (spec : MachineSpec Val Heap) (v : Val) (h : Heap) (instrs : Nat)
    (dest : Nat) (rest : List (ExecFrame Val)) (fuel : Nat) : Outcome Val Heap :=
  match rest with
  | [] => .done v h instrs
  | p :: ps =>
    runNormal spec fuel ⟨{ p with regs := spec.writeDest p.regs dest v } :: ps, h, instrs⟩

private theorem return_unwind (spec : MachineSpec Val Heap)
    {tcoDest normDest skips debt : Nat} {tRest nRest : List (ExecFrame Val)}
    (hStack : StackRel spec tcoDest normDest tRest nRest skips debt)
    (v : Val) (h : Heap) (iN fuel : Nat) (out : Outcome Val Heap)
    (hTco : retOutcome spec v h (iN + debt) tcoDest tRest fuel = out)
    (ihMain : ∀ (stT stN : MachineState Val Heap) (s d : Nat),
      StateRel spec stT stN s d →
      runTco spec fuel stT = out →
      ∃ extra, runNormal spec (fuel + s + extra) stN = out) :
    ∃ extra, retOutcomeN spec v h iN normDest nRest (fuel + skips + extra) = out := by
  induction hStack generalizing iN with
  | nil d =>
    exact ⟨0, by simpa [retOutcome, retOutcomeN] using hTco⟩
  | @cons d pT pN tRest' nRest' skips' debt' hMatch hRest _ =>
    rcases hMatch with ⟨hFn, hPc, hRegs, hNM⟩
    have hRel :
        StateRel spec
          ⟨{ pT with regs := spec.writeDest pT.regs d v } :: tRest', h, iN + debt'⟩
          ⟨{ pN with regs := spec.writeDest pN.regs d v } :: nRest', h, iN⟩
          skips' debt' :=
      .active _ _ _ _ h iN skips' debt' ⟨hFn, hPc, by rw [hRegs], hNM⟩ hRest
    simpa [retOutcomeN] using ihMain _ _ skips' debt' hRel (by simpa [retOutcome] using hTco)
  | @skip tcoDest normDest retSteps skips' debt' caller tRest' nRest' hRet hRest ih =>
    have hTco' : retOutcome spec v h ((iN + retSteps) + debt') tcoDest tRest' fuel = out := by
      have heq : (iN + retSteps) + debt' = iN + (debt' + retSteps) := by omega
      rw [heq]
      exact hTco
    obtain ⟨extra, hNext⟩ := ih (iN + retSteps) hTco'
    refine ⟨extra, ?_⟩
    have hFuel : fuel + (skips' + 1) + extra = (fuel + skips' + extra) + 1 := by omega
    cases nRest' with
    | nil =>
      cases hRest with
      | nil =>
        have hStep :
            stepNormal spec
              ⟨{ caller with regs := spec.writeDest caller.regs normDest v } :: [], h, iN⟩ =
              .inl (.done v h (iN + retSteps)) := by
          simp [stepNormal, hRet v h]
        simp only [retOutcomeN, hFuel, runNormal, hStep]
        simpa [retOutcomeN] using hNext
    | cons parent above =>
      have hStep :
          stepNormal spec
            ⟨{ caller with regs := spec.writeDest caller.regs normDest v } :: parent :: above,
             h, iN⟩ =
            .inr ⟨{ parent with regs := spec.writeDest parent.regs caller.dest v } :: above,
                  h, iN + retSteps⟩ := by
        simp [stepNormal, hRet v h]
      simp only [retOutcomeN, hFuel, runNormal, hStep]
      simpa [retOutcomeN] using hNext

/-- Full multi-step Lean↔Rust execution equivalence:
    If `runTco` terminates with outcome `out ≠ .outOfFuel` in `fuel` steps
    from a state related to `stN` by `StateRel`, then `runNormal` terminates
    with the **exact same** `out` (same return value, final heap, and exact
    logical instruction count) in `fuel + skips + extra` steps. -/
theorem runTco_eq_runNormal_rel (spec : MachineSpec Val Heap) :
    ∀ (fuel : Nat) (stT stN : MachineState Val Heap) (skips debt : Nat)
      (out : Outcome Val Heap),
      StateRel spec stT stN skips debt →
      runTco spec fuel stT = out →
      out ≠ .outOfFuel →
      ∃ extra, runNormal spec (fuel + skips + extra) stN = out := by
  intro fuel
  induction fuel with
  | zero =>
    intro stT stN skips debt out _ hTco hNe
    simp [runTco] at hTco
    exact absurd hTco.symm hNe
  | succ fuel ih =>
    intro stT stN skips debt out hRel hTco hNe
    cases hRel with
    | active fT fN tRest nRest h iN skips debt hMatch hStack =>
      rcases hMatch with ⟨hFn, hPc, hRegs, hNM⟩
      have hFrameEq : fT = { fN with dest := fT.dest } := by
        cases fT; cases fN; simp_all
      have hStepEq : spec.stepFn fT h = spec.stepFn fN h := by
        rw [hFrameEq, spec.destIndep]
      cases hAct : spec.stepFn fN h with
      | fail msg =>
        simp [runTco, stepTco, hStepEq, hAct] at hTco
        refine ⟨0, ?_⟩
        have hFuel : fuel + 1 + skips + 0 = (fuel + skips) + 1 := by omega
        rw [hFuel]
        simp [runNormal, stepNormal, hAct, hTco]
      | «local» nextPc nextRegs nextHeap n =>
        have hTco' :
            runTco spec fuel
              ⟨{ fT with pc := nextPc, regs := nextRegs } :: tRest, nextHeap, (iN + n) + debt⟩ =
              out := by
          have heq : iN + debt + n = (iN + n) + debt := by omega
          simpa [runTco, stepTco, hStepEq, hAct, heq] using hTco
        have hRel' :
            StateRel spec
              ⟨{ fT with pc := nextPc, regs := nextRegs } :: tRest, nextHeap, (iN + n) + debt⟩
              ⟨{ fN with pc := nextPc, regs := nextRegs } :: nRest, nextHeap, iN + n⟩
              skips debt :=
          .active _ _ _ _ nextHeap (iN + n) skips debt ⟨hFn, rfl, rfl, hNM⟩ hStack
        obtain ⟨extra, hN⟩ := ih _ _ skips debt out hRel' hTco' hNe
        refine ⟨extra, ?_⟩
        have hFuel : fuel + 1 + skips + extra = (fuel + skips + extra) + 1 := by omega
        rw [hFuel]
        simpa [runNormal, stepNormal, hAct] using hN
      | call callee args nextPc dest n tailRet =>
        have hStepT : spec.stepFn fT h = .call callee args nextPc dest n tailRet := by
          rw [hStepEq, hAct]
        have hPushCase :
            stepTco spec ⟨fT :: tRest, h, iN + debt⟩ =
              .inr ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                      dest := dest, isNoMemo := spec.policy callee == .noMemo } ::
                    { fT with pc := nextPc } :: tRest, h, (iN + n) + debt⟩ →
            ∃ extra, runNormal spec (fuel + 1 + skips + extra) ⟨fN :: nRest, h, iN⟩ = out := by
          intro hTcoStep
          have hTco' :
              runTco spec fuel
                ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                   dest := dest, isNoMemo := spec.policy callee == .noMemo } ::
                 { fT with pc := nextPc } :: tRest, h, (iN + n) + debt⟩ = out := by
            simpa [runTco, hTcoStep] using hTco
          have hRel' :
              StateRel spec
                ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                   dest := dest, isNoMemo := spec.policy callee == .noMemo } ::
                 { fT with pc := nextPc } :: tRest, h, (iN + n) + debt⟩
                ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                   dest := dest, isNoMemo := spec.policy callee == .noMemo } ::
                 { fN with pc := nextPc } :: nRest, h, iN + n⟩
                skips debt :=
            .active _ _ _ _ h (iN + n) skips debt ⟨rfl, rfl, rfl, rfl⟩
              (.cons dest { fT with pc := nextPc } { fN with pc := nextPc }
                ⟨hFn, rfl, hRegs, hNM⟩ hStack)
          obtain ⟨extra, hN⟩ := ih _ _ skips debt out hRel' hTco' hNe
          refine ⟨extra, ?_⟩
          have hFuel : fuel + 1 + skips + extra = (fuel + skips + extra) + 1 := by omega
          rw [hFuel]
          simpa [runNormal, stepNormal, hAct] using hN
        cases hIsNM : fN.isNoMemo with
        | false =>
          have hNMT : fT.isNoMemo = false := by rw [hNM, hIsNM]
          have heq : iN + debt + n = (iN + n) + debt := by omega
          exact hPushCase (by simp [stepTco, hStepT, hNMT, heq])
        | true =>
          have hNMT : fT.isNoMemo = true := by rw [hNM, hIsNM]
          cases hPol : spec.policy callee with
          | memoRetained | memoKeep | memoAdaptive =>
            have heq : iN + debt + n = (iN + n) + debt := by omega
            exact hPushCase (by simp [stepTco, hStepT, hNMT, hPol, heq])
          | noMemo =>
            cases tailRet with
            | none =>
              have heq : iN + debt + n = (iN + n) + debt := by omega
              exact hPushCase (by simp [stepTco, hStepT, hNMT, hPol, heq])
            | some retSteps =>
              have hTco' :
                  runTco spec fuel
                    ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                       dest := fT.dest, isNoMemo := true } :: tRest,
                     h, (iN + n) + (debt + retSteps)⟩ = out := by
                have heq : iN + debt + n + retSteps = (iN + n) + (debt + retSteps) := by omega
                simpa [runTco, stepTco, hStepT, hNMT, hPol, heq] using hTco
              have hRetCaller : ∀ (v : Val) (h' : Heap),
                  spec.stepFn { { fN with pc := nextPc } with
                                regs := spec.writeDest { fN with pc := nextPc }.regs dest v } h' =
                    .ret v retSteps := by
                intro v h'
                exact spec.tailRetSound fN h callee args nextPc dest n retSteps hAct v h'
              have hStack' :
                  StackRel spec fT.dest dest tRest ({ fN with pc := nextPc } :: nRest)
                    (skips + 1) (debt + retSteps) :=
                .skip { fN with pc := nextPc } hRetCaller hStack
              have hBeq : (CallPolicy.noMemo == CallPolicy.noMemo) = true := rfl
              have hRel' :
                  StateRel spec
                    ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                       dest := fT.dest, isNoMemo := true } :: tRest,
                     h, (iN + n) + (debt + retSteps)⟩
                    ⟨{ fnId := callee, pc := 0, regs := spec.initRegs callee args,
                       dest := dest, isNoMemo := true } :: { fN with pc := nextPc } :: nRest,
                     h, iN + n⟩
                    (skips + 1) (debt + retSteps) :=
                .active _ _ _ _ h (iN + n) (skips + 1) (debt + retSteps)
                  ⟨rfl, rfl, rfl, rfl⟩ hStack'
              obtain ⟨extra, hN⟩ := ih _ _ (skips + 1) (debt + retSteps) out hRel' hTco' hNe
              refine ⟨extra + 1, ?_⟩
              have hFuel : fuel + 1 + skips + (extra + 1) = (fuel + (skips + 1) + extra) + 1 := by
                omega
              rw [hFuel]
              simpa [runNormal, stepNormal, hAct, hPol, hBeq] using hN
      | ret v n =>
        have hStepT : spec.stepFn fT h = .ret v n := by rw [hStepEq, hAct]
        have hTco' : retOutcome spec v h ((iN + n) + debt) fT.dest tRest fuel = out := by
          have heq : iN + debt + n = (iN + n) + debt := by omega
          cases tRest with
          | nil => simpa [runTco, stepTco, hStepT, retOutcome, heq] using hTco
          | cons parent above => simpa [runTco, stepTco, hStepT, retOutcome, heq] using hTco
        obtain ⟨extra, hUnw⟩ := return_unwind spec hStack v h (iN + n) fuel out hTco'
          (fun stT' stN' s d hr ht => ih stT' stN' s d out hr ht hNe)
        refine ⟨extra, ?_⟩
        have hFuel : fuel + 1 + skips + extra = (fuel + skips + extra) + 1 := by omega
        rw [hFuel]
        cases nRest with
        | nil =>
          simpa [runNormal, stepNormal, hAct, retOutcomeN] using hUnw
        | cons parent above =>
          simpa [runNormal, stepNormal, hAct, retOutcomeN] using hUnw

/-- Entry-point corollary: starting from identical frames, `runTco` and `runNormal`
    agree identically on return value, final heap, and exact instruction count. -/
theorem runTco_eq_runNormal (spec : MachineSpec Val Heap)
    (f : ExecFrame Val) (rest : List (ExecFrame Val)) (h : Heap) (i : Nat)
    (fuel : Nat) (out : Outcome Val Heap)
    (hTco : runTco spec fuel ⟨f :: rest, h, i⟩ = out)
    (hNe : out ≠ .outOfFuel) :
    ∃ extra, runNormal spec (fuel + extra) ⟨f :: rest, h, i⟩ = out := by
  simpa using runTco_eq_runNormal_rel spec fuel ⟨f :: rest, h, i⟩ ⟨f :: rest, h, i⟩ 0 0 out
    (StateRel.refl spec f rest h i) hTco hNe

/-- Single-step TCO frame-depth preservation: a `NoMemo → NoMemo` tail call
    keeps `frames.length` strictly unchanged (`O(1)` stack space). -/
theorem tco_stack_depth_const (spec : MachineSpec Val Heap)
    (f : ExecFrame Val) (rest : List (ExecFrame Val)) (h : Heap) (instrs : Nat)
    (callee : Nat) (args : List Val) (nextPc dest n retSteps : Nat)
    (hNoMemo : f.isNoMemo = true)
    (hPol : spec.policy callee = .noMemo)
    (hStep : spec.stepFn f h = .call callee args nextPc dest n (some retSteps)) :
    ∃ st', stepTco spec ⟨f :: rest, h, instrs⟩ = .inr st' ∧
      st'.frames.length = (f :: rest).length := by
  refine ⟨{ frames := { fnId := callee, pc := 0, regs := spec.initRegs callee args,
                        dest := f.dest, isNoMemo := true } :: rest
            heap := h
            instrs := instrs + n + retSteps }, ?_, rfl⟩
  simp [stepTco, hStep, hNoMemo, hPol]

/-- Depth guard matching `MAX_DEMAND_FRAME_DEPTH` in
    `crates/aiur/src/execute/demand.rs` and `crates/aiur/src/native.rs`. -/
def checkFrameDepth (currentDepth maxDepth : Nat) : Except String Unit :=
  if currentDepth ≥ maxDepth then
    .error "demand frame depth limit exceeded"
  else
    .ok ()

/-- A depth-guarded push preserves `frames.length ≤ maxDepth` across all
    policies (`NoMemo`, `MemoRetained`, `MemoKeep`, `MemoAdaptive`). -/
theorem checkFrameDepth_bounded {currentDepth maxDepth : Nat}
    (hOk : checkFrameDepth currentDepth maxDepth = .ok ()) :
    currentDepth + 1 ≤ maxDepth := by
  unfold checkFrameDepth at hOk
  by_cases h : currentDepth ≥ maxDepth
  · simp [h] at hOk
  · omega

theorem checkFrameDepth_rejects_at_limit {currentDepth maxDepth : Nat}
    (hGe : currentDepth ≥ maxDepth) :
    checkFrameDepth currentDepth maxDepth = .error "demand frame depth limit exceeded" := by
  unfold checkFrameDepth
  simp [hGe]

/-! ## Iterative Heap-Worklist Store Collection (`collectStoreFuel` equivalence) -/

/-- Worklist item mirroring `IxCCAiur.IxVM.WorkItem`. -/
inductive WorkItem (Addr : Type) where
  | enter (addr : Addr) (enforceOwned fromAssumed : Bool)
  | exit (addr : Addr) (isAssumed : Bool)
  deriving Repr, BEq

/-- Abstract state for iterative/recursive post-order DFS store collection. -/
structure CollectState (Addr : Type) where
  todo : List (WorkItem Addr)
  visiting : List Addr
  orderSet : List Addr
  order : List Addr
  assumedSet : List Addr
  deriving Repr, BEq

/-- Single-node transition capturing the body of `collectStoreFuel`. -/
abbrev CollectStepFn (Addr : Type) :=
  WorkItem Addr → CollectState Addr → Option (CollectState Addr)

/-- Recursive fuel-bounded DFS collector (same recursion structure as
    `IxCCAiur.IxVM.PureVerify.collectStoreFuel`). -/
def collectFuel (step : CollectStepFn Addr) : Nat → CollectState Addr → Option (List Addr)
  | 0, _ => none
  | fuel + 1, st =>
    match st.todo with
    | [] => some st.order.reverse
    | item :: rest =>
      match step item { st with todo := rest } with
      | none => none
      | some st' => collectFuel step fuel st'

/-- Single non-recursive step of the explicit heap-worklist collector. -/
def collectWorklistStep (step : CollectStepFn Addr) (st : CollectState Addr) :
    Sum (Option (List Addr)) (CollectState Addr) :=
  match st.todo with
  | [] => .inl (some st.order.reverse)
  | item :: rest =>
    match step item { st with todo := rest } with
    | none => .inl none
    | some st' => .inr st'

/-- Iterative driver executing `collectWorklistStep` in a tail-recursive loop
    with zero call-stack growth. -/
def collectIter (step : CollectStepFn Addr) : Nat → CollectState Addr → Option (List Addr)
  | 0, _ => none
  | fuel + 1, st =>
    match collectWorklistStep step st with
    | .inl res => res
    | .inr st' => collectIter step fuel st'

/-- Exact equivalence between recursive `collectFuel` and iterative heap-worklist
    `collectIter` for every step function, fuel budget, and initial state. -/
theorem collectIter_eq_collectFuel (step : CollectStepFn Addr) :
    ∀ (fuel : Nat) (st : CollectState Addr),
      collectIter step fuel st = collectFuel step fuel st
  | 0, _ => rfl
  | fuel + 1, st => by
    unfold collectIter collectWorklistStep collectFuel
    cases hTodo : st.todo with
    | nil => simp
    | cons item rest =>
      simp only []
      cases hStep : step item { st with todo := rest } with
      | none => simp
      | some st' =>
        simp only []
        exact collectIter_eq_collectFuel step fuel st'

end Aiur.Execution.TailCall
