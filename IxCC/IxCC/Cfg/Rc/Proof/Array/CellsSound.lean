import IxCC.Cfg.Rc.Proof.Array.CellsWholeCode
import IxCC.Cfg.Rc.Proof.Array.CellsStageSim
import IxCC.Cfg.Rc.Proof.Array.CellsEntry
import IxCC.Cfg.Rc.Proof.Array.CellsRoot
import IxCC.Backend.Proof.Exports

/-! # End-to-End Soundness for the Counted-Cells Lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Composes `CellsWholeCode` (`checked_physical_cells_of_entries`, `checked_physical_cells_of_none`),
`CellsStageSim` (`cells_inlined_eval_sim`), `CellsEntry` (`placeNatArgs_ready`), `CellsRoot`
(`rootWrapper_spec`), and `Backend.call_sim_export` into the end-to-end simulation chain for
`ArrayInline.lowerPublic … true slow`:

* `CellsReturnedOutput`, `CellsObservedOutput`, and the `CellsResultAt` → `Sem.Sim` bridges
  (`cellsResultAt_eval_sim_succ`, `cellsResultAt_eval_sim_succ_caller`);
* `CellsBoxedEntry` and `CellsBoxedEntry.of_export` (every exported user root has tagged ABI,
  unconstrained `.any` parameter shapes, and no word-defined or unique parameters);
* `cells_entry_eval_sim_boxed`, `cells_public_entry_eval_sim_boxed`, `cells_public_entry_eval_sim`,
  `cells_public_entry_eval_refines`, `cells_object_call_sound`, plus `_of_none` corollaries;
* `cells_placeNatArgs_public_sim`, `cells_placedExport_public_sim`,
  `cells_placedExport_object_call_sound` (`Rt.placeNatArgs` + `placedExport` bridge);
* `cells_rootWrapper_stage_sim`, `cells_rootWrapper_public_sim`,
  `cells_rootWrapper_object_call_sound` (`Rt.NatCells.rootWrapper` bridge from empty heap);
* `cells_public_drop_protected` / `cells_public_drop_sound` (`cx_drop` on `CellsHeapState`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: `CellsReturned` / `CellsResultAt` → `Sem.Sim` -/

/-- Final return step of a `CellsReturned` frame at the top of an empty call stack. -/
theorem CellsReturned.finish {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap true} {addresses₀ : AddressMap} {mem₀ : X86.Memory} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (after : CellsReturned P pairs lp H₀ addresses₀ mem₀ external context base limit regionBytes
      logical ctors retUniq priv retW retWord retShape strictCtor0 retDun)
    {initial : Lir.State} {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp) initial cost
      { mem := after.memory, ctx := context, stack := [after.frame] }) :
    Sem.Reaches (Lir.semStep lp) initial cost (.ok ([after.word], after.memory)) := by
  obtain ⟨_, fnR, blkR, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := after.terminator
  have hdone : Lir.step lp { mem := after.memory, ctx := context, stack := [after.frame] } =
      .done [after.word] after.memory :=
    Lir.step_ret_done hfnR hblkR hposR htermR (by simp [Lir.evalArgs, hevalR])
  exact Sem.Reaches.of_final trace (Lir.semStep_done.mpr hdone ▸ .done) (Nat.le_refl _)

/-- Final return step of a `CellsReturned` frame returning through a single-call wrapper frame
(`rootWrapper` or `placedExport`) whose terminator returns the call destination `dst`. -/
theorem CellsReturned.finish_caller {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H₀ : Own.Heap true} {addresses₀ : AddressMap} {mem₀ : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {logical : Fir.Val} {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (after : CellsReturned P pairs lp H₀ addresses₀ mem₀ external context base limit regionBytes
      logical ctors retUniq priv retW retWord retShape strictCtor0 retDun)
    {wfn lbl dst : Nat} {wF : Lir.Func} {wBlk : Lir.Block} {ρ : Lir.Env}
    (hwF : lp.funcs[wfn]? = some wF) (hwB : wF.blocks[lbl]? = some wBlk)
    (hwPos : wBlk.body.size = 1) (hwTerm : wBlk.term = .ret [.v dst])
    {initial : Lir.State} {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp) initial cost
      { mem := after.memory, ctx := context,
        stack := [after.frame, { fn := wfn, label := lbl, pos := 1, env := ρ, dsts := [dst] }] }) :
    Sem.Reaches (Lir.semStep lp) initial cost (.ok ([after.word], after.memory)) := by
  obtain ⟨_, fnR, blkR, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := after.terminator
  have hretCaller := Lir.step_ret_caller (p := lp) (fr := after.frame) (mem := after.memory)
    (ctx := context) (rest' := [])
    (caller := { fn := wfn, label := lbl, pos := 1, env := ρ, dsts := [dst] })
    (ρ := ρ.insert dst after.word) hfnR hblkR hposR htermR (vals := [after.word])
    (by simp [Lir.evalArgs, hevalR]) rfl
  have hdone : Lir.step lp
      { mem := after.memory, ctx := context,
        stack := [{ fn := wfn, label := lbl, pos := 1, env := ρ.insert dst after.word }] } =
      .done [after.word] after.memory :=
    Lir.step_ret_done hwF hwB (by simp [hwPos]) hwTerm (by simp [Lir.evalArgs, Lir.Arg.eval])
  have hstar' := trace.trans (Lir.star_of_step hretCaller)
  exact Sem.Reaches.of_final hstar' (Lir.semStep_done.mpr hdone ▸ .done) (by simp)

/-- Complete returned physical output witness at a specific certified return shape `retShape` on
the counted-cells route at a tagged (`retW = none`) return. -/
def CellsReturnedOutputAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap true) (addresses : AddressMap) (originMem : X86.Memory)
    (external : Nat → Nat) (context base limit : Lir.Word) (regionBytes : Nat)
    (retShape : Fir.Shape.ShapeCert × Shape.Shape)
    (logical : Fir.Val) (output : List Lir.Word × X86.Memory) : Prop :=
  ∃ (ctors : List Lam.CtorInfo) (retUniq : Bool) (retWord : Bool)
    (strictCtor0 retDun : Bool)
    (returned : CellsReturned P pairs lp origin addresses originMem external context base limit
      regionBytes logical ctors retUniq (fun _ => False) none retWord retShape strictCtor0
      retDun),
    output = ([returned.word], returned.memory)

/-- Complete returned physical output witness on the counted-cells route at a tagged (`retW = none`)
return. -/
def CellsReturnedOutput (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap true) (addresses : AddressMap) (originMem : X86.Memory)
    (external : Nat → Nat) (context base limit : Lir.Word) (regionBytes : Nat)
    (logical : Fir.Val) (output : List Lir.Word × X86.Memory) : Prop :=
  ∃ (ctors : List Lam.CtorInfo) (retUniq : Bool) (retWord : Bool)
    (retShape : Fir.Shape.ShapeCert × Shape.Shape) (strictCtor0 retDun : Bool)
    (returned : CellsReturned P pairs lp origin addresses originMem external context base limit
      regionBytes logical ctors retUniq (fun _ => False) none retWord retShape strictCtor0
      retDun),
    output = ([returned.word], returned.memory)

theorem CellsReturnedOutputAt.toOutput {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {logical : Fir.Val}
    {output : List Lir.Word × X86.Memory}
    (h : CellsReturnedOutputAt P pairs lp origin addresses originMem external context base limit
      regionBytes retShape logical output) :
    CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
      regionBytes logical output :=
  let ⟨ctors, retUniq, retWord, strictCtor0, retDun, returned, hEq⟩ := h
  ⟨ctors, retUniq, retWord, retShape, strictCtor0, retDun, returned, hEq⟩

/-- Post-state output witness on the counted-cells route carrying everything readback needs: the
post-call heap, address map, memory, `CellsHeapState`, denotation, and tagged result word. -/
def CellsObservedOutput (P : Program) (pairs : List (Nat × Cfg.Fun))
    (context base limit : Lir.Word) (regionBytes : Nat)
    (logical : Fir.Val) (output : List Lir.Word × X86.Memory) : Prop :=
  ∃ (H : Own.Heap true) (addresses : AddressMap) (mem : X86.Memory) (external : Nat → Nat)
    (bump : Lir.Word) (slots : List Slot) (lists : Nat → List Lir.Word)
    (value : Own.RVal) (word : Lir.Word),
    output = ([word], mem) ∧
    Own.Proof.Den H value logical ∧
    valueWord addresses value = some word ∧
    CellsHeapState P pairs H addresses mem external [value]
      context base bump limit regionBytes slots lists

theorem CellsReturnedOutput.toObserved {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {logical : Fir.Val} {output : List Lir.Word × X86.Memory}
    (h : CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
      regionBytes logical output) :
    CellsObservedOutput P pairs context base limit regionBytes logical output := by
  obtain ⟨_, _, _, _, _, _, returned, rfl⟩ := h
  exact ⟨returned.heap, returned.addresses, returned.memory, external, returned.bump,
    returned.slots, returned.lists, returned.value, returned.word, rfl, returned.den,
    returned.represented, returned.state⟩

theorem CellsResultAt.eval_forward_at {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (execution : CellsResultAt P pairs lp origin addresses originMem external context base limit
      regionBytes clock initial [] result ctors retUniq (fun _ => False) none retWord retShape
      strictCtor0 retDun)
    (regular : result ≠ .timeout) :
    ∃ targetClock, Sem.Result.Refines
      (CellsReturnedOutputAt P pairs lp origin addresses originMem external context base limit
        regionBytes retShape)
      result (Lir.eval lp targetClock words memory context) := by
  have runs := Lir.runs_eval initialized
  have failed : FailsHeap lp initial →
      ∃ targetClock, Sem.Result.Refines
        (CellsReturnedOutputAt P pairs lp origin addresses originMem external context base limit
          regionBytes retShape)
        result (Lir.eval lp targetClock words memory context) := by
    intro failure
    obtain ⟨targetClock, resource, reached⟩ := Sem.Forward.reaches_of_fails failure.fails
    exact ⟨targetClock, by rw [runs.eq reached]; exact .resource resource⟩
  cases result with
  | ok logical =>
    rcases execution with ⟨returned, cost, trace⟩ | failure
    · exact ⟨cost, by
        rw [runs.eq (returned.finish trace)]
        exact .ok ⟨_, _, _, _, _, returned, rfl⟩⟩
    · exact failed failure
  | timeout => exact False.elim (regular rfl)
  | resource _ => exact failed execution
  | trap =>
    rcases execution with ⟨cost, final, trace, trapped⟩ | failure
    · have finalStep := Lir.semStep_trap.2 trapped
      have reached : Sem.Reaches (Lir.semStep lp) initial cost .trap :=
        .of_final trace (finalStep ▸ .trap) (Nat.le_refl _)
      exact ⟨cost, by rw [runs.eq reached]; exact .trap⟩
    · exact failed failure
  | stuck => exact ⟨0, .stuck⟩

theorem CellsResultAt.eval_forward {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (execution : CellsResultAt P pairs lp origin addresses originMem external context base limit
      regionBytes clock initial [] result ctors retUniq (fun _ => False) none retWord retShape
      strictCtor0 retDun)
    (regular : result ≠ .timeout) :
    ∃ targetClock, Sem.Result.Refines
      (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
        regionBytes)
      result (Lir.eval lp targetClock words memory context) := by
  obtain ⟨tc, h⟩ := CellsResultAt.eval_forward_at initialized execution regular
  exact ⟨tc, h.mono fun _ _ hr => hr.toOutput⟩

theorem CellsResultAt.eval_forward_caller {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {wfn lbl dst : Nat} {wF : Lir.Func} {wBlk : Lir.Block} {ρ : Lir.Env}
    (hwF : lp.funcs[wfn]? = some wF) (hwB : wF.blocks[lbl]? = some wBlk)
    (hwPos : wBlk.body.size = 1) (hwTerm : wBlk.term = .ret [.v dst])
    {clock : Nat} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (execution : CellsResultAt P pairs lp origin addresses originMem external context base limit
      regionBytes clock initial [{ fn := wfn, label := lbl, pos := 1, env := ρ, dsts := [dst] }]
      result ctors retUniq (fun _ => False) none retWord retShape strictCtor0 retDun)
    (regular : result ≠ .timeout) :
    ∃ targetClock, Sem.Result.Refines
      (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
        regionBytes)
      result (Lir.eval lp targetClock words memory context) := by
  have runs := Lir.runs_eval initialized
  have failed : FailsHeap lp initial →
      ∃ targetClock, Sem.Result.Refines
        (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
          regionBytes)
        result (Lir.eval lp targetClock words memory context) := by
    intro failure
    obtain ⟨targetClock, resource, reached⟩ := Sem.Forward.reaches_of_fails failure.fails
    exact ⟨targetClock, by rw [runs.eq reached]; exact .resource resource⟩
  cases result with
  | ok logical =>
    rcases execution with ⟨returned, cost, trace⟩ | failure
    · exact ⟨cost, by
        rw [runs.eq (returned.finish_caller hwF hwB hwPos hwTerm trace)]
        exact .ok ⟨_, _, _, _, _, _, returned, rfl⟩⟩
    · exact failed failure
  | timeout => exact False.elim (regular rfl)
  | resource _ => exact failed execution
  | trap =>
    rcases execution with ⟨cost, final, trace, trapped⟩ | failure
    · have finalStep := Lir.semStep_trap.2 trapped
      have reached : Sem.Reaches (Lir.semStep lp) initial cost .trap :=
        .of_final trace (finalStep ▸ .trap) (Nat.le_refl _)
      exact ⟨cost, by rw [runs.eq reached]; exact .trap⟩
    · exact failed failure
  | stuck => exact ⟨0, .stuck⟩

theorem CellsResultAt.eval_timeout {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat} {callers : List Lir.Frame}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    (execution : CellsResultAt P pairs lp origin addresses originMem external context base limit
      regionBytes clock initial callers .timeout ctors retUniq (fun _ => False) none retWord
      retShape strictCtor0 retDun) :
    Lir.eval lp clock words memory context = .timeout ∨
      ∃ resource, Lir.eval lp clock words memory context = .resource resource := by
  rcases execution with timeout | failure
  · exact .inl ((Lir.runs_eval initialized).eq timeout)
  · exact .inr ⟨.heap, (Lir.runs_eval initialized).eq failure⟩

theorem cellsResultAt_eval_sim_succ {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      CellsResultAt P pairs lp origin addresses originMem external context base limit regionBytes
        clock initial [] (source (clock + 1)) ctors retUniq (fun _ => False) none retWord retShape
        strictCtor0 retDun) :
    Sem.Sim
      (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
        regionBytes)
      Nat.succ source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact CellsResultAt.eval_forward initialized execution regular
  timeout clock timedOut := by
    obtain ⟨initial, initialized, execution⟩ := physical clock
    rw [timedOut] at execution
    exact CellsResultAt.eval_timeout initialized execution

/-- Combined clock map for the counted-cells route with `PtrEq` fast-path guards: scales
`ArrayInline.arrLoweredClock p k` by `PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes`
plus `1` for entry. -/
def cellsPtrEqEntryClock (F : Fir.Program) (regionBytes : Nat) (p : Lir.Program) (k : Nat) : Nat :=
  PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes * (ArrayInline.arrLoweredClock p k + 1)

theorem cellsResultAt_eval_sim_scaled {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    {scale : Nat} (hscale : 1 ≤ scale)
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      CellsResultAt P pairs lp origin addresses originMem external context base limit regionBytes
        (clock / scale) initial [] (source (clock + 1)) ctors retUniq (fun _ => False) none retWord
        retShape strictCtor0 retDun) :
    Sem.Sim
      (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
        regionBytes)
      (fun k => scale * (k + 1)) source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact CellsResultAt.eval_forward initialized execution regular
  timeout clock timedOut := by
    have hmul : scale * (clock + 1) = scale * clock + scale := Nat.mul_succ scale clock
    have hsub : scale * clock + (scale - 1) + 1 = scale * (clock + 1) := by omega
    have hdiv : (scale * clock + (scale - 1)) / scale = clock := by
      rw [Nat.mul_add_div (by omega : 0 < scale), Nat.div_eq_of_lt (by omega : scale - 1 < scale),
        Nat.add_zero]
    obtain ⟨initial, initialized, execution⟩ := physical (scale * clock + (scale - 1))
    rw [hsub, timedOut, hdiv] at execution
    exact CellsResultAt.eval_timeout initialized execution

theorem cellsResultAt_eval_sim_scaled_at {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    {scale : Nat} (hscale : 1 ≤ scale)
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      CellsResultAt P pairs lp origin addresses originMem external context base limit regionBytes
        (clock / scale) initial [] (source (clock + 1)) ctors retUniq (fun _ => False) none retWord
        retShape strictCtor0 retDun) :
    Sem.Sim
      (CellsReturnedOutputAt P pairs lp origin addresses originMem external context base limit
        regionBytes retShape)
      (fun k => scale * (k + 1)) source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact CellsResultAt.eval_forward_at initialized execution regular
  timeout clock timedOut := by
    have hmul : scale * (clock + 1) = scale * clock + scale := Nat.mul_succ scale clock
    have hsub : scale * clock + (scale - 1) + 1 = scale * (clock + 1) := by omega
    have hdiv : (scale * clock + (scale - 1)) / scale = clock := by
      rw [Nat.mul_add_div (by omega : 0 < scale), Nat.div_eq_of_lt (by omega : scale - 1 < scale),
        Nat.add_zero]
    obtain ⟨initial, initialized, execution⟩ := physical (scale * clock + (scale - 1))
    rw [hsub, timedOut, hdiv] at execution
    exact CellsResultAt.eval_timeout initialized execution

theorem cellsResultAt_eval_sim_scaled_caller {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {wfn lbl dst : Nat} {wF : Lir.Func} {wBlk : Lir.Block} {ρ : Lir.Env}
    (hwF : lp.funcs[wfn]? = some wF) (hwB : wF.blocks[lbl]? = some wBlk)
    (hwPos : wBlk.body.size = 1) (hwTerm : wBlk.term = .ret [.v dst])
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    {scale : Nat} (hscale : 1 ≤ scale)
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      CellsResultAt P pairs lp origin addresses originMem external context base limit regionBytes
        (clock / scale) initial [{ fn := wfn, label := lbl, pos := 1, env := ρ, dsts := [dst] }]
        (source (clock + 1)) ctors retUniq (fun _ => False) none retWord retShape strictCtor0
        retDun) :
    Sem.Sim
      (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
        regionBytes)
      (fun k => scale * (k + 1)) source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact CellsResultAt.eval_forward_caller initialized hwF hwB hwPos hwTerm execution regular
  timeout clock timedOut := by
    have hmul : scale * (clock + 1) = scale * clock + scale := Nat.mul_succ scale clock
    have hsub : scale * clock + (scale - 1) + 1 = scale * (clock + 1) := by omega
    have hdiv : (scale * clock + (scale - 1)) / scale = clock := by
      rw [Nat.mul_add_div (by omega : 0 < scale), Nat.div_eq_of_lt (by omega : scale - 1 < scale),
        Nat.add_zero]
    obtain ⟨initial, initialized, execution⟩ := physical (scale * clock + (scale - 1))
    rw [hsub, timedOut, hdiv] at execution
    exact CellsResultAt.eval_timeout initialized execution

theorem cellsResultAt_eval_sim_succ_caller {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {origin : Own.Heap true} {addresses : AddressMap} {originMem : X86.Memory}
    {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {wfn lbl dst : Nat} {wF : Lir.Func} {wBlk : Lir.Block} {ρ : Lir.Env}
    (hwF : lp.funcs[wfn]? = some wF) (hwB : wF.blocks[lbl]? = some wBlk)
    (hwPos : wBlk.body.size = 1) (hwTerm : wBlk.term = .ret [.v dst])
    {ctors : List Lam.CtorInfo} {retUniq retWord : Bool}
    {retShape : Fir.Shape.ShapeCert × Shape.Shape} {strictCtor0 retDun : Bool}
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      CellsResultAt P pairs lp origin addresses originMem external context base limit regionBytes
        clock initial [{ fn := wfn, label := lbl, pos := 1, env := ρ, dsts := [dst] }]
        (source (clock + 1)) ctors retUniq (fun _ => False) none retWord retShape strictCtor0
        retDun) :
    Sem.Sim
      (CellsReturnedOutput P pairs lp origin addresses originMem external context base limit
        regionBytes)
      Nat.succ source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact CellsResultAt.eval_forward_caller initialized hwF hwB hwPos hwTerm execution regular
  timeout clock timedOut := by
    obtain ⟨initial, initialized, execution⟩ := physical clock
    rw [timedOut] at execution
    exact CellsResultAt.eval_timeout initialized execution

/-! ## Section 2: Layout invariants, `CellsBoxedEntry`, and stage lookups -/

private theorem layoutOfCert_rets_inv (F : Fir.Program) (sc : Fir.Shape.ShapeCert) :
    Src.NatMap.Inv (Raw.layoutOfCert F sc).rets := by
  unfold Raw.layoutOfCert
  suffices h : ∀ (xs : List (Fir.FunId × Fir.Fun))
      (acc : Src.NatMap (Src.NatMap Src.Width) × Src.NatMap Src.Width),
      Src.NatMap.Inv acc.2 →
      Src.NatMap.Inv (xs.foldl (fun (vmAll, rmAll) (f, fd) =>
        let fs := sc.fn f
        let isExp := F.exports.contains f
        let expPs : Src.NatSet :=
          if isExp then Src.NatSet.ofList (fd.params.map (·.1)) else .leaf
        let bad := Raw.nonNatSwitchVars F.known fd.body expPs
        let addIfRaw (m : Src.NatMap Src.Width) (x : Fir.Var) (σ : Shape.Shape) :=
          if bad.contains x then m
          else match Raw.rawWidthOf σ with
            | some w => m.insert x w
            | none => m
        let vm0 := (fd.params.zip fs.params).foldl (init := (.leaf : Src.NatMap Src.Width))
          fun m (p, σ) => addIfRaw m p.1 σ
        let vm1 := fs.vars.toList.foldl (init := vm0) fun m (x, σ) => addIfRaw m x σ
        let vm2 := (Raw.joinParams fd.body).foldl (init := vm1) fun m (j, xs) =>
          (xs.zip (fs.join j)).foldl (init := m) fun m (x, σ) => addIfRaw m x σ
        let vmAll' := if vm2.toList.isEmpty then vmAll else vmAll.insert f vm2
        let rmAll' :=
          if isExp then rmAll
          else match Raw.rawWidthOf fs.ret with
            | some w => rmAll.insert f w
            | none => rmAll
        (vmAll', rmAll')) acc).2 from
    h F.funs.toList (.leaf, .leaf) Src.NatMap.inv_leaf
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons p xs ih =>
    intro acc hacc
    obtain ⟨f, fd⟩ := p
    apply ih
    dsimp only
    split
    · exact hacc
    · cases Raw.rawWidthOf (sc.fn f).ret with
      | none => exact hacc
      | some w => exact Src.NatMap.inv_insert hacc f w

private theorem demote_apply_rets_inv (L : Raw.ArrLayout) (d : Raw.Demote.Drop)
    (h : Src.NatMap.Inv L.rets) : Src.NatMap.Inv (Raw.Demote.apply L d).rets := by
  unfold Raw.Demote.apply
  suffices hfold : ∀ (gs : List Nat) (m : Src.NatMap Src.Width),
      Src.NatMap.Inv m → Src.NatMap.Inv (gs.foldl (fun m g => m.erase g) m) from
    hfold d.rets L.rets h
  intro gs
  induction gs with
  | nil => exact fun _ hm => hm
  | cons g gs ih => exact fun m hm => ih _ (Src.NatMap.inv_erase hm g)

private theorem demote_loop_rets_inv (F : Fir.Program) :
    ∀ (fuel : Nat) (L : Raw.ArrLayout), Src.NatMap.Inv L.rets →
      Src.NatMap.Inv (Raw.Demote.loop F fuel L).rets
  | 0, _, h => h
  | fuel + 1, L, h => by
    unfold Raw.Demote.loop
    dsimp only
    split
    · exact h
    · exact demote_loop_rets_inv F fuel _ (demote_apply_rets_inv L _ h)

private structure RetsInv (L : Raw.ArrLayout) : Prop where
  inv : Src.NatMap.Inv L.rets

private theorem RetsInv.ite {c : Bool} {A B : Raw.ArrLayout}
    (hA : RetsInv A) (hB : RetsInv B) : RetsInv (if c then A else B) := by
  cases c <;> assumption

private theorem inferArr_retsInv (F : Fir.Program) : RetsInv (Raw.inferArr F) := by
  have hdem : ∀ sc, RetsInv (Raw.demote F (Raw.layoutOfCert F sc)) := fun sc =>
    ⟨demote_loop_rets_inv F _ _ (layoutOfCert_rets_inv F sc)⟩
  rcases hrun : Fir.ShapeInfer.run F with ⟨sc, ok⟩
  rw [Raw.inferArr, hrun]
  refine RetsInv.ite (c := ok && Raw.arrLayoutOk F (Raw.demote F (Raw.layoutOfCert F sc)))
    (hdem sc) ?_
  have hrepCase : ∀ o : Option Fir.Shape.ShapeCert,
      RetsInv (match o with
        | none => Raw.trivialArrLayout F
        | some sc' =>
          let cand' := Raw.demote F (Raw.layoutOfCert F sc')
          if Raw.arrLayoutOk F cand' then cand' else Raw.trivialArrLayout F) := by
    intro o
    cases o with
    | none => exact ⟨Src.NatMap.inv_leaf⟩
    | some sc' =>
      exact RetsInv.ite (c := Raw.arrLayoutOk F (Raw.demote F (Raw.layoutOfCert F sc')))
        (hdem sc') ⟨Src.NatMap.inv_leaf⟩
  exact hrepCase _

private theorem inferArrCells_retsInv (F : Fir.Program) :
    RetsInv (ArrayNative.inferArrCells F) := by
  have hdem : ∀ sc, RetsInv (Raw.demote F (Raw.layoutOfCert F sc)) := fun sc =>
    ⟨demote_loop_rets_inv F _ _ (layoutOfCert_rets_inv F sc)⟩
  unfold ArrayNative.inferArrCells
  dsimp only
  split
  · exact hdem _
  · exact inferArr_retsInv F

private theorem cellsArrL_retsInv (F : Fir.Program) : RetsInv (cellsArrL F) := by
  unfold cellsArrL ArrayNative.verifiedArrLayoutCells
  dsimp only
  split
  · exact inferArrCells_retsInv F
  · exact ⟨Src.NatMap.inv_leaf⟩

private theorem cellsLayout_retWidth_sub {W : WordDefs.WordDefs} {L : Raw.ArrLayout}
    (hinv : RetsInv L) {f : Nat} {w : Src.Width}
    (h : (NatCells.cellsLayout W L).retWidth f = some w) : L.retWidth f = some w := by
  simp only [Raw.ArrLayout.retWidth, NatCells.cellsLayout] at h ⊢
  have hm := ofList_get?_mem h
  simp only [List.mem_filter] at hm
  exact Src.NatMap.get?_of_mem_toList hinv.inv hm.1

/-- Any raw return width of `cellsL F P` is also a raw return width of `cellsArrL F`. -/
theorem cellsL_retWidth_sub {F : Fir.Program} {P : Program} {f : Nat} {w : Src.Width}
    (h : (cellsL F P).retWidth f = some w) : (cellsArrL F).retWidth f = some w := by
  unfold cellsL at h
  exact cellsLayout_retWidth_sub (cellsArrL_retsInv F) h

/-- An exported root that is not a slow library entry belongs to `NatCells.userSet F slow`. -/
theorem userSet_of_export {F : Fir.Program} {slow : Rt.NatCells.NatSlow} {root : Fir.FunId}
    (hexp : root ∈ F.exports)
    (hnotLib : ∀ op ∈ Rt.NatCells.natPrims, slow.entry op ≠ some root) :
    (NatCells.userSet F slow).contains root = true := by
  refine NatCells.reachFrom_roots (List.mem_filter.mpr ⟨hexp, ?_⟩)
  cases hc : (Rt.NatCells.natPrims.filterMap slow.entry).contains root with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨op, hop, hsome⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
    exact hnotLib op hop hsome

/-- Root `f` with source function `fd` has a typed tagged-ABI user entry interface on the cells
route: tagged return, every parameter tagged (not raw scalar) and non-word-defined, and on the
program's side (`userSet`). Unlike `CellsBoxedEntry`, parameters may carry packed array or packed
struct shapes (`ValsOk`/`ValRepOk` supplied by the caller, e.g. DR3 `StreamShell` `.packed .w8`
`ByteArray` or cross-export packed `Table32`/`EnvX` handoff). -/
def CellsTypedEntry (F : Fir.Program) (P : Program) (slow : Rt.NatCells.NatSlow)
    (f : Nat) (fd : Fir.Fun) : Prop :=
  (cellsL F P).retWidth f = none ∧
    (∀ p ∈ fd.params, (cellsL F P).varWidth f p.1 = none ∧ (cellsW F P).mem f p.1 = false) ∧
    (NatCells.userSet F slow).contains f = true

/-- Root `f` with source function `fd` has the boxed user entry interface on the cells route:
tagged return, every parameter tagged with `.any` shape and non-word-defined, no unique parameters,
and on the program's side (`userSet`). -/
def CellsBoxedEntry (F : Fir.Program) (P : Program) (uniqs : Own.Plain.UniqSigs)
    (slow : Rt.NatCells.NatSlow) (f : Nat) (fd : Fir.Fun) : Prop :=
  (cellsL F P).retWidth f = none ∧
    (∀ p ∈ fd.params, (cellsL F P).varWidth f p.1 = none ∧
      ((cellsL F P).cert.fn f).var p.1 = .any ∧ (cellsW F P).mem f p.1 = false) ∧
    ((uniqs.getD f ([], false)).1).all (!·) = true ∧
    (NatCells.userSet F slow).contains f = true

theorem CellsBoxedEntry.of_export {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {root : Nat} {sourceFunction : Fir.Fun}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (exported : root ∈ F.exports)
    (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction) :
    CellsBoxedEntry F P uniqs slow root sourceFunction := by
  have hexp := (arrLayoutOk_parts adm.arrLayoutOk).exportsOk exported sourceLookup
  have hretNone : (cellsL F P).retWidth root = none := by
    cases h : (cellsL F P).retWidth root with
    | none => rfl
    | some w =>
      have hsub := cellsL_retWidth_sub h
      rw [hexp.1] at hsub
      cases hsub
  obtain ⟨cfd, _, hcfd, -, -, hparamsEq, -⟩ := adm.consumed_source sourceLookup
  have hWok := NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1
  have hexpP : root ∈ (consumed P pairs).exports := by
    show root ∈ P.base.exports
    rw [generate_exports (checkScopedProgramN_generate adm.scopedProgram)]
    exact exported
  have hWparams := (hWok.roots root hexpP).2 cfd hcfd
  refine ⟨hretNone, fun p hp => ⟨?_, ?_, ?_⟩, ?_, huser⟩
  · cases h : (cellsL F P).varWidth root p.1 with
    | none => rfl
    | some w =>
      have hsub := adm.varWidth_sub h
      rw [(hexp.2 p hp).1] at hsub
      cases hsub
  · rw [cellsL_cert]
    exact (hexp.2 p hp).2
  · exact hWparams p.1 (by rw [hparamsEq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
  · exact Own.Plain.uniqsValid_export
      (checkScopedProgramN_ownedParts adm.scopedProgram).2.2.2.2 exported

/-- No exported root is ever instrumented by `cellsPtrEqPlan` (`buildEntry?` explicitly excludes
`F.exports`). -/
theorem cellsExport_ptrEq_none {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow} {root : Nat}
    (exported : root ∈ F.exports) :
    PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = none := by
  cases he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root with
  | none => rfl
  | some e =>
    exfalso
    obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
    obtain ⟨hfid', _, _, _, _, _, hexpF, _⟩ := PtrEq.buildEntry?_spec hbuild
    have hcfEq : cand.fid = root := hfid'.symm.trans hfidEq
    rw [hcfEq] at hexpF
    exact absurd (List.contains_iff_mem.mpr exported) (by rw [hexpF]; decide)

/-- **Exact decomposition of an accepted cells `lowerPublic`**: pins the wrapped roots list to
`ArrayInline.cellsUserRoots slow (rootsOf config P)` and equates `main`, `pairs`, `functions` with
the compile's `CellsAdmission`. -/
theorem cells_lowerPublic_exact {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {lowered : Public.Lowered}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered) :
    let rs := ArrayInline.cellsUserRoots slow (rootsOf config P)
    lowered.runtime.program.funcs =
      (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll).funcs ++
      (cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
        [Public.dropWrapper (layoutOf P).decProc]).toArray ∧
    lowered.runtime.program.main = (cellsBase P functions main ll).funcs.size ∧
    lowered.runtime.roots =
      NatCells.wrappedRoots (cellsBase P functions main ll).funcs.size rs ∧
    lowered.runtime.init = (layoutOf P).init ∧
    lowered.drop = (cellsBase P functions main ll).funcs.size + 2 * rs.length := by
  obtain ⟨original, native, rfl, -⟩ := cells_lowerPublic_parts accepted
  unfold ArrayInline.lowerNative at native
  simp only [↓reduceIte, bind, Except.bind, pure, Except.pure] at native
  cases hsc : checkScopedProgramN true F bodies P borrows uniqs with
  | false => simp [hsc, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hsc, ↓reduceIte] at native
  cases hna : (!P.base.ctors.any (·.key == .arr)) with
  | false => simp [hna, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hna, ↓reduceIte] at native
  cases hkn : (P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr) with
  | false => simp [hkn, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hkn, ↓reduceIte] at native
  cases hll : ll.ok with
  | false => simp [hll, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hll, ↓reduceIte] at native
  cases hlm : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
      ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) with
  | false => simp [hlm, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hlm, ↓reduceIte] at native
  cases hsw : Rt.checkSwitches P.base with
  | error _ => simp [hsw, Except.mapError] at native
  | ok u =>
  cases u
  simp only [hsw, Except.mapError] at native
  cases hm : P.base.exports.head? with
  | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at native
  | some main' =>
  simp only [hm] at native
  have hmainEq : main' = main := Option.some.inj (hm.symm.trans adm.exportsHead)
  subst main'
  cases hok : (P.base.ctors.filter (fun c => c.arity > 0)).all
      (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) with
  | false => simp [hok, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hok, ↓reduceIte] at native
  cases hal : Raw.arrLayoutOk F (ArrayNative.verifiedArrLayoutCells F) with
  | false => simp [hal, throw, throwThe, MonadExceptOf.throw] at native
  | true =>
  simp only [hal, ↓reduceIte] at native
  cases hlib : NatCells.libraryRefusal F (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F)) slow with
  | some why => simp [hlib, throw, throwThe, MonadExceptOf.throw] at native
  | none =>
  simp only [hlib] at native
  cases hca : ArrayNative.consumeAll P
      (NatCells.cellsLayout
        (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
          (ArrayNative.verifiedArrLayoutCells F))
        (ArrayNative.verifiedArrLayoutCells F))
      (DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs true))
      true true with
  | error _ => simp [hca] at native
  | ok pairs' =>
  simp only [hca] at native
  have hpairsEq : pairs' = pairs := Except.ok.inj (hca.symm.trans adm.consuming)
  subst pairs'
  cases hfn : NatCells.lowerFunctions F ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
      (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F))
      { P.base with funs := Src.NatMap.ofList pairs } slow P.base.size with
  | error _ => simp [hfn] at native
  | ok funcs' =>
  simp only [hfn] at native
  have hfuncsEq : funcs' = functions := Except.ok.inj (hfn.symm.trans adm.lowering)
  subst funcs'
  split at native
  · cases native
  · simp only [Except.ok.injEq] at native
    subst original
    have hszInst : (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll).funcs.size =
        (cellsBase P functions main ll).funcs.size :=
      cellsBase_inst_size F P borrows slow functions main ll
    have hszUnf := hszInst
    conv at hszUnf =>
      lhs
      dsimp only [cellsBase, cellsInstFuncs, cellsPtrEqPlan, cellsL, cellsW, cellsArrL, layoutOf]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · simp only [Public.Spec.assemble, wrapRoots_funcs, cellsBase, cellsInstFuncs,
        cellsPtrEqPlan, cellsL, cellsW, cellsArrL, layoutOf, rootsOf]
      rw [← Array.toList_inj]
      simp
      rfl
    · simp only [Public.Spec.assemble, wrapRoots_main]
      exact hszUnf
    · simp only [Public.Spec.assemble, rootsOf]
      rw [hszUnf]
    · simp only [Public.Spec.assemble, wrapRoots_funcs, Array.size_append, List.size_toArray,
        cellsRootFuncs_length, rootsOf]
      rw [hszUnf]

/-- The base size `(cellsBase P functions main ll).funcs.size` matches the raw program prefix of
`cellsStage` (everything before the appended root wrappers, placed exports, and `cx_drop`). -/
theorem cellsStage_baseSize {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout) :
    (cellsBase P functions main ll).funcs.size =
      (ArrayNative.rawProgram (layoutOf P)
        ((List.range P.base.size).map (cellsRawSource R (consumed P pairs)))
        entry ll).funcs.size := by
  simp only [cellsBase, Lir.Program.splitCriticalEdges_eq, Array.size_map,
    ArrayInline.finishProgram_funcs_size, ArrayNative.rawProgram, List.size_toArray,
    List.length_append, List.length_map, List.length_range, hlen]

/-- Lookup of the `i`-th root wrapper inside `cellsStage`. -/
theorem cellsStage_rootWrapper {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout)
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    (cellsStage R P pairs rs entry ll).funcs[(cellsBase P functions main ll).funcs.size + i]? =
      some (Rt.NatCells.rootWrapper (ArrayNative.packedOpsFns (layoutOf P) .w64).alloc f
        (rootArity (consumed P pairs) f) s) := by
  rw [cellsStage_baseSize (R := R) (pairs := pairs) hlen main entry ll]
  exact cellsLowered_rootWrapper (B := ArrayNative.rawProgram (layoutOf P)
    ((List.range P.base.size).map (cellsRawSource R (consumed P pairs))) entry ll) rfl hi

/-- Lookup of the `i`-th placed export inside `cellsStage`. -/
theorem cellsStage_placed {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout)
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    let idx := (cellsBase P functions main ll).funcs.size + rs.length + i
    (cellsStage R P pairs rs entry ll).funcs[idx]? =
      some (NatCells.placedExport f (rootArity (consumed P pairs) f) s) := by
  dsimp only
  rw [cellsStage_baseSize (R := R) (pairs := pairs) hlen main entry ll]
  exact cellsLowered_placed (B := ArrayNative.rawProgram (layoutOf P)
    ((List.range P.base.size).map (cellsRawSource R (consumed P pairs))) entry ll) rfl hi

/-- Lookup of `cx_drop` inside `cellsStage`. -/
theorem cellsStage_drop {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout) :
    let idx := (cellsBase P functions main ll).funcs.size + 2 * rs.length
    (cellsStage R P pairs rs entry ll).funcs[idx]? =
      some (Public.dropWrapper (layoutOf P).decProc) := by
  dsimp only
  rw [cellsStage_baseSize (R := R) (pairs := pairs) hlen main entry ll]
  exact cellsLowered_drop (B := ArrayNative.rawProgram (layoutOf P)
    ((List.range P.base.size).map (cellsRawSource R (consumed P pairs))) entry ll) rfl

theorem cellsPtrEqStage_baseSize {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout) :
    (cellsBase P functions main ll).funcs.size =
      (ArrayNative.rawProgram (layoutOf P)
        ((List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow))
        entry ll).funcs.size := by
  simp only [cellsBase, Lir.Program.splitCriticalEdges_eq, Array.size_map,
    ArrayInline.finishProgram_funcs_size, ArrayNative.rawProgram, List.size_toArray,
    List.length_append, List.length_map, List.length_range, hlen]

theorem cellsPtrEqStage_rootWrapper {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout)
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    (cellsPtrEqStage F P pairs borrows slow rs entry ll).funcs[(cellsBase P functions main ll).funcs.size + i]? =
      some (Rt.NatCells.rootWrapper (ArrayNative.packedOpsFns (layoutOf P) .w64).alloc f
        (rootArity (consumed P pairs) f) s) := by
  rw [cellsPtrEqStage_baseSize (F := F) (pairs := pairs) (borrows := borrows) (slow := slow) hlen
    main entry ll]
  exact cellsLowered_rootWrapper (B := ArrayNative.rawProgram (layoutOf P)
    ((List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow)) entry ll) rfl hi

theorem cellsPtrEqStage_placed {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout)
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    let idx := (cellsBase P functions main ll).funcs.size + rs.length + i
    (cellsPtrEqStage F P pairs borrows slow rs entry ll).funcs[idx]? =
      some (NatCells.placedExport f (rootArity (consumed P pairs) f) s) := by
  dsimp only
  rw [cellsPtrEqStage_baseSize (F := F) (pairs := pairs) (borrows := borrows) (slow := slow) hlen
    main entry ll]
  exact cellsLowered_placed (B := ArrayNative.rawProgram (layoutOf P)
    ((List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow)) entry ll) rfl hi

theorem cellsPtrEqStage_drop {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    (hlen : functions.length = P.base.size) (main entry : Nat) (ll : ListLayout) :
    let idx := (cellsBase P functions main ll).funcs.size + 2 * rs.length
    (cellsPtrEqStage F P pairs borrows slow rs entry ll).funcs[idx]? =
      some (Public.dropWrapper (layoutOf P).decProc) := by
  dsimp only
  rw [cellsPtrEqStage_baseSize (F := F) (pairs := pairs) (borrows := borrows) (slow := slow) hlen
    main entry ll]
  exact cellsLowered_drop (B := ArrayNative.rawProgram (layoutOf P)
    ((List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow)) entry ll) rfl

/-! ## Section 3: Direct root entry simulation & backend soundness -/

private theorem cellSlots_of_tagged_listRel {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {words : List Lir.Word},
      (∀ w ∈ ws, w = none) →
      Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) vs words →
      CellSlots addresses ws vs words
  | ws, [], [], _, .nil => .nil ws
  | ws, _ :: _, _ :: _, hall, .cons h1 hrest => by
    have hhd : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w _ => exact hall w List.mem_cons_self
    have htl : ∀ w ∈ ws.tail, w = none := by
      intro w hw
      cases ws with
      | nil => cases hw
      | cons _ _ => exact hall w (List.mem_cons_of_mem _ hw)
    exact .cons (by rw [hhd]; exact h1) (cellSlots_of_tagged_listRel htl hrest)

private theorem cells_export_valsOk {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {logical : List Fir.Val},
      Fir.Shape.ParamsOk fs ps σs → (∀ p ∈ ps, fs.var p = .any) → logical.length = ps.length →
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs logical
  | [], [], [], .nil, _, _ => .nil
  | p :: ps, _ :: σs, w :: ws, .cons hps, hall, hlen => by
    have hp : fs.var p = .any := hall p List.mem_cons_self
    rw [hp]
    exact .cons (.any w) (cells_export_valsOk hps
      (fun q hq => hall q (List.mem_cons_of_mem _ hq)) (by simpa using hlen))
  | _ :: _, _, [], .cons _, _, hlen => by simp at hlen
  | [], [], _ :: _, .nil, _, hlen => by simp at hlen

private theorem cells_export_repsOk {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {values : List Own.RVal},
      Fir.Shape.ParamsOk fs ps σs → (∀ p ∈ ps, fs.var p = .any) → values.length = ps.length →
      (∀ v ∈ values, RawW.AllBoxed rep v) →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs values
  | [], [], [], .nil, _, _, _ => .nil
  | p :: ps, _ :: σs, v :: vs, .cons hps, hall, hlen, hbox => by
    have hp : fs.var p = .any := hall p List.mem_cons_self
    rw [hp]
    exact .cons (.any (hbox v List.mem_cons_self))
      (cells_export_repsOk hps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        (by simpa using hlen) (fun u hu => hbox u (List.mem_cons_of_mem _ hu)))
  | _ :: _, _, [], .cons _, _, hlen, _ => by simp at hlen
  | [], [], _ :: _, .nil, _, hlen, _ => by simp at hlen

section EntrySim
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
  {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func} {lowered : Public.Lowered}
  {root : Nat} {sourceFunction : Fir.Fun}
  {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
  {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
  {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
  {slots : List Slot} {lists : Nat → List Lir.Word}

/-- **Entry simulation on `cellsPtrEqStage`**, at any root with `CellsBoxedEntry`, parametric in
`EntriesCover` and the stage's wrapped roots `rs`. -/
theorem cells_entry_eval_sim_boxed
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String))
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (entry : CellsBoxedEntry F P uniqs slow root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let lp := cellsPtrEqStage F P pairs borrows slow rs root ll
    Sem.Sim
      (CellsReturnedOutput P pairs lp H addresses memory external context base limit regionBytes)
      (fun k => PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes * (k + 1))
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval lp clock words memory context) := by
  dsimp only
  let lp := cellsPtrEqStage F P pairs borrows slow rs root ll
  have progOk := adm.programOk rs root entries
  have facts := adm.funFacts
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  obtain ⟨hretNone, hparamsExp, hnoUniq, huser⟩ := entry
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs root sourceFunction sourceLookup
  have hparamW : ∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths root 0, w = none := by
    intro w hw
    rw [facts.paramWidths root sourceFunction sourceLookup, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).1
  have hparamsAny : ∀ p ∈ sourceFunction.params.map Prod.fst,
      ((cellsL F P).cert.fn root).var p = .any := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).2.1
  have hpsOkL : Fir.Shape.ParamsOk ((cellsL F P).cert.fn root)
      (sourceFunction.params.map Prod.fst) ((cellsL F P).cert.fn root).params := by
    simpa only [cellsL_cert] using hpsOk
  have hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn root).params logical :=
    cells_export_valsOk hpsOkL hparamsAny (by simpa using den.length.symm.trans arity)
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn root).params values :=
    cells_export_repsOk hpsOkL hparamsAny (by simpa using arity) allBoxed
  have hwordArgs : ∀ p v, (p, v) ∈ (sourceFunction.params.map Prod.fst).zip values →
      (cellsW F P).mem root p = true → NatCells.WordLits.IsWord v := by
    intro x v hxv hmem
    have hx := (List.of_mem_zip hxv).1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [(hparamsExp p hp).2.2] at hmem
    cases hmem
  have huniq' : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
      (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    have hu0 := huniq v hv
    cases v with
    | loc _ | lit _ | erased => exact hu0
    | ctor0 _ => intro _; exact hu0 rfl
  have hdunRoot : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
      (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    have hall := Own.Plain.zipAnd_all_false_left _
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1 hnoUniq
    rw [Own.Plain.selectUniqueVals_all_false _ _ _ hall] at hv
    cases hv
  have hrepSlots := cellSlots_of_tagged_listRel hparamW represented
  have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
  by_cases hfast : ∃ e w, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = some e ∧
      words[e.prefixLen]? = some w ∧ words[e.prefixLen + 1]? = some w
  · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
    refine { forward := ?_, timeout := ?_ }
    · intro clock regular
      obtain ⟨callee, trueInfo, entered, houtcome, returned, cost, traceFast⟩ :=
        cells_ptrEq_fastPath_result (clock := clock)
          (retU := (uniqs.getD root ([], false)).2)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
          adm progOk (adm.ptrEqOk rs root) sourceLookup huser he den
          (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h) hrepSlots compatible hvalsOk
          arity (by simpa only [List.append_nil] using heap) hwa hwb []
      have hinit : Lir.State.initial lp words memory context =
          some { mem := memory, ctx := context, stack := [callee] } := by
        simp only [Lir.State.initial]
        rw [show lp.main = root from rfl, entered]
        rfl
      rw [Fir.run_eq] at regular ⊢
      rcases houtcome with hok | ⟨hto, _⟩ | hst
      · have hret0 : CellsResultAt P pairs lp H addresses memory external context base limit
            regionBytes 0 { mem := memory, ctx := context, stack := [callee] } []
            (Fir.evalCall F clock root logical) F.ctors (uniqs.getD root ([], false)).2
            (fun _ => False) none ((cellsW F P).ret root)
            ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret)
            (!Own.Plain.mapHasEnsureUnique bodies)
            ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2 := by
          rw [hok, ← hretNone]
          exact .inl ⟨returned, cost, traceFast⟩
        exact CellsResultAt.eval_forward hinit hret0 regular
      · exact False.elim (regular hto)
      · have hst0 : CellsResultAt P pairs lp H addresses memory external context base limit
            regionBytes 0 { mem := memory, ctx := context, stack := [callee] } []
            (Fir.evalCall F clock root logical) F.ctors (uniqs.getD root ([], false)).2
            (fun _ => False) none ((cellsW F P).ret root)
            ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret)
            (!Own.Plain.mapHasEnsureUnique bodies)
            ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2 := by
          rw [hst]; trivial
        exact CellsResultAt.eval_forward hinit hst0 regular
    · intro clock timedOut
      let S := PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes
      obtain ⟨_, _, _, houtcome, _, _, _⟩ :=
        cells_ptrEq_fastPath_result (clock := S * (clock + 1))
          (retU := (uniqs.getD root ([], false)).2)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
          adm progOk (adm.ptrEqOk rs root) sourceLookup huser he den
          (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h) hrepSlots compatible hvalsOk
          arity (by simpa only [List.append_nil] using heap) hwa hwb []
      rw [Fir.run_eq] at timedOut
      rcases houtcome with hok | ⟨_, hlt⟩ | hst
      · rw [timedOut] at hok; cases hok
      · have hge : S ≤ S * (clock + 1) := Nat.le_mul_of_pos_right S (Nat.succ_pos clock)
        omega
      · rw [timedOut] at hst; cases hst
  · apply cellsResultAt_eval_sim_scaled (ctors := F.ctors)
      (retUniq := (uniqs.getD root ([], false)).2) (retWord := (cellsW F P).ret root)
      (retShape := ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret))
      (strictCtor0 := !Own.Plain.mapHasEnsureUnique bodies)
      (retDun := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
      (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
    · simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
      rfl
    · intro clock
      have hguardSlow : ∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = some e →
          words[e.prefixLen]? ≠ words[e.prefixLen + 1]? := by
        intro e he hEq
        obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
        obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
          PtrEq.buildEntry?_spec hbuild
        have hcfEq : cand.fid = root := hfid'.symm.trans hfidEq
        have hfdSame : fd' = sourceFunction :=
          Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
        subst fd'
        have hwaLen : words.length = e.prefixLen + 2 := by
          rw [hrepSlots.length_eq.symm, arity, hlenFd, hpfx']
        obtain ⟨wa, _, _, hwa, _⟩ := PtrEq.drop_eq_pair_getElem? hwaLen
        exact hfast ⟨e, wa, he, hwa, hEq.symm.trans hwa⟩
      obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, -, -, erased, entered, trace, _,
        activation⟩ := cells_entry_result (adm.ptrEqOk rs root) adm progOk sourceLookup huser den
          balance hbrw huniq' hdunRoot (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
          hrepSlots hwordArgs compatible hvalsOk hrepsOk arity hguardSlow [] context []
      have hinit : Lir.State.initial lp words memory context =
          some { mem := memory, ctx := context, stack := [callee] } := by
        simp only [Lir.State.initial]
        rw [show lp.main = root from rfl, entered]
        rfl
      have body := checked_physical_cells_of_entries adm rs root entries clock [] code H addresses
        external (uniqs.getD root ([], false)).2 (fun _ => False) .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD root .leaf)
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD root .leaf)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1)
        (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values)
        (Own.Plain.selectOwnedVals (borrows.getD root []) values) [] [] sourceFunction consumedFd
        { fn := root, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values }
        { fn := root, label := offset, pos := 0, env := targetEnv }
        memory context base bump limit regionBytes slots lists [] sourceLookup activation
        (by simpa only [List.append_nil] using heap)
      rw [erased, hretNone] at body
      refine ⟨_, hinit, ?_⟩
      rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun,
        ite_eq_left sourceArity]
      simp only [Sem.later]
      exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        Own.Plain.PrivPreserved.refl (HeapHistory.refl _ _) (LiveBack.refl H)
        (arrKindsPreserved_refl H addresses memory) (by omega) body

/-- **Typed entry simulation on `cellsPtrEqStage` preserving certified return shape**, at any user
root with `CellsTypedEntry`. -/
theorem cells_entry_eval_sim_typed_at
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String))
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (entry : CellsTypedEntry F P slow root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn root).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn root).params values)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let lp := cellsPtrEqStage F P pairs borrows slow rs root ll
    Sem.Sim
      (CellsReturnedOutputAt P pairs lp H addresses memory external context base limit regionBytes
        ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret))
      (fun k => PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes * (k + 1))
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval lp clock words memory context) := by
  dsimp only
  let lp := cellsPtrEqStage F P pairs borrows slow rs root ll
  have progOk := adm.programOk rs root entries
  have facts := adm.funFacts
  obtain ⟨hretNone, hparamsExp, huser⟩ := entry
  have hparamW : ∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths root 0, w = none := by
    intro w hw
    rw [facts.paramWidths root sourceFunction sourceLookup, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).1
  have hwordArgs : ∀ p v, (p, v) ∈ (sourceFunction.params.map Prod.fst).zip values →
      (cellsW F P).mem root p = true → NatCells.WordLits.IsWord v := by
    intro x v hxv hmem
    have hx := (List.of_mem_zip hxv).1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [(hparamsExp p hp).2] at hmem
    cases hmem
  have hrepSlots := cellSlots_of_tagged_listRel hparamW represented
  have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
  by_cases hfast : ∃ e w, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = some e ∧
      words[e.prefixLen]? = some w ∧ words[e.prefixLen + 1]? = some w
  · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
    refine { forward := ?_, timeout := ?_ }
    · intro clock regular
      obtain ⟨callee, trueInfo, entered, houtcome, returned, cost, traceFast⟩ :=
        cells_ptrEq_fastPath_result (clock := clock)
          (retU := (uniqs.getD root ([], false)).2)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
          adm progOk (adm.ptrEqOk rs root) sourceLookup huser he den
          (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h) hrepSlots compatible hvalsOk
          arity (by simpa only [List.append_nil] using heap) hwa hwb []
      have hinit : Lir.State.initial lp words memory context =
          some { mem := memory, ctx := context, stack := [callee] } := by
        simp only [Lir.State.initial]
        rw [show lp.main = root from rfl, entered]
        rfl
      rw [Fir.run_eq] at regular ⊢
      rcases houtcome with hok | ⟨hto, _⟩ | hst
      · have hret0 : CellsResultAt P pairs lp H addresses memory external context base limit
            regionBytes 0 { mem := memory, ctx := context, stack := [callee] } []
            (Fir.evalCall F clock root logical) F.ctors (uniqs.getD root ([], false)).2
            (fun _ => False) none ((cellsW F P).ret root)
            ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret)
            (!Own.Plain.mapHasEnsureUnique bodies)
            ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2 := by
          rw [hok, ← hretNone]
          exact .inl ⟨returned, cost, traceFast⟩
        exact CellsResultAt.eval_forward_at hinit hret0 regular
      · exact False.elim (regular hto)
      · have hst0 : CellsResultAt P pairs lp H addresses memory external context base limit
            regionBytes 0 { mem := memory, ctx := context, stack := [callee] } []
            (Fir.evalCall F clock root logical) F.ctors (uniqs.getD root ([], false)).2
            (fun _ => False) none ((cellsW F P).ret root)
            ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret)
            (!Own.Plain.mapHasEnsureUnique bodies)
            ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2 := by
          rw [hst]; trivial
        exact CellsResultAt.eval_forward_at hinit hst0 regular
    · intro clock timedOut
      let S := PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes
      obtain ⟨_, _, _, houtcome, _, _, _⟩ :=
        cells_ptrEq_fastPath_result (clock := S * (clock + 1))
          (retU := (uniqs.getD root ([], false)).2)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
          adm progOk (adm.ptrEqOk rs root) sourceLookup huser he den
          (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h) hrepSlots compatible hvalsOk
          arity (by simpa only [List.append_nil] using heap) hwa hwb []
      rw [Fir.run_eq] at timedOut
      rcases houtcome with hok | ⟨_, hlt⟩ | hst
      · rw [timedOut] at hok; cases hok
      · have hge : S ≤ S * (clock + 1) := Nat.le_mul_of_pos_right S (Nat.succ_pos clock)
        omega
      · rw [timedOut] at hst; cases hst
  · apply cellsResultAt_eval_sim_scaled_at (ctors := F.ctors)
      (retUniq := (uniqs.getD root ([], false)).2) (retWord := (cellsW F P).ret root)
      (retShape := ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret))
      (strictCtor0 := !Own.Plain.mapHasEnsureUnique bodies)
      (retDun := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
      (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
    · simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
      rfl
    · intro clock
      have hguardSlow : ∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = some e →
          words[e.prefixLen]? ≠ words[e.prefixLen + 1]? := by
        intro e he hEq
        obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
        obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
          PtrEq.buildEntry?_spec hbuild
        have hcfEq : cand.fid = root := hfid'.symm.trans hfidEq
        have hfdSame : fd' = sourceFunction :=
          Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
        subst fd'
        have hwaLen : words.length = e.prefixLen + 2 := by
          rw [hrepSlots.length_eq.symm, arity, hlenFd, hpfx']
        obtain ⟨wa, _, _, hwa, _⟩ := PtrEq.drop_eq_pair_getElem? hwaLen
        exact hfast ⟨e, wa, he, hwa, hEq.symm.trans hwa⟩
      obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, -, -, erased, entered, trace, _,
        activation⟩ := cells_entry_result (adm.ptrEqOk rs root) adm progOk sourceLookup huser den
          balance hbrw huniq hdun (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
          hrepSlots hwordArgs compatible hvalsOk hrepsOk arity hguardSlow [] context []
      have hinit : Lir.State.initial lp words memory context =
          some { mem := memory, ctx := context, stack := [callee] } := by
        simp only [Lir.State.initial]
        rw [show lp.main = root from rfl, entered]
        rfl
      have body := checked_physical_cells_of_entries adm rs root entries clock [] code H addresses
        external (uniqs.getD root ([], false)).2 (fun _ => False) .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD root .leaf)
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD root .leaf)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1)
        (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values)
        (Own.Plain.selectOwnedVals (borrows.getD root []) values) [] [] sourceFunction consumedFd
        { fn := root, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values }
        { fn := root, label := offset, pos := 0, env := targetEnv }
        memory context base bump limit regionBytes slots lists [] sourceLookup activation
        (by simpa only [List.append_nil] using heap)
      rw [erased, hretNone] at body
      refine ⟨_, hinit, ?_⟩
      rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun,
        ite_eq_left sourceArity]
      simp only [Sem.later]
      exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        Own.Plain.PrivPreserved.refl (HeapHistory.refl _ _) (LiveBack.refl H)
        (arrKindsPreserved_refl H addresses memory) (by omega) body

/-- **Typed entry simulation on `cellsPtrEqStage`**, at any user root with `CellsTypedEntry`
(accepting arbitrary certified `ValsOk` / `ValsRepOk` parameter shapes, such as `.packed .w8`
`ByteArray` from DR3 `StreamShell` or packed `Array UInt32` structs across export boundaries). -/
theorem cells_entry_eval_sim_typed
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String))
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (entry : CellsTypedEntry F P slow root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn root).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn root).params values)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let lp := cellsPtrEqStage F P pairs borrows slow rs root ll
    Sem.Sim
      (CellsReturnedOutput P pairs lp H addresses memory external context base limit regionBytes)
      (fun k => PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes * (k + 1))
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval lp clock words memory context) :=
  (cells_entry_eval_sim_typed_at adm rs entries entry sourceLookup den balance hbrw huniq hdun
    represented compatible hvalsOk hrepsOk arity heap).mono fun _ _ h => h.toOutput

/-- **End-to-end FIR → `ArrayInline.lowerPublic … true slow` LIR simulation preserving certified
return shape** at any user root with `CellsTypedEntry`. -/
theorem cells_public_entry_eval_sim_typed_at
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (entry : CellsTypedEntry F P slow root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn root).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn root).params values)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (CellsReturnedOutputAt P pairs raw H addresses memory external context base limit regionBytes
        ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret))
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory
        context) := by
  have hprog := (cells_lowerPublic_exact adm accepted).1
  exact (Sem.Sim.comp (Lir.eval_mono _ words memory context)
    (cells_entry_eval_sim_typed_at adm (ArrayInline.cellsUserRoots slow (rootsOf config P)) entries
      entry sourceLookup den balance hbrw huniq hdun represented compatible hvalsOk hrepsOk arity
      heap)
    (cells_ptrEq_inlined_eval_sim adm hprog root words memory context)).mono
    (by rintro _ _ ⟨_, hret, rfl⟩; exact hret)

/-- **End-to-end FIR → `ArrayInline.lowerPublic … true slow` LIR simulation** at any user root
with `CellsTypedEntry` (enabling packed `.packed .w8` `ByteArray` `StreamShell` intake and packed
`.packed .w32`/`.w64` cross-export handoff without duplicating any cell-simulation proof). -/
theorem cells_public_entry_eval_sim_typed
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (entry : CellsTypedEntry F P slow root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v (!Own.Plain.mapHasEnsureUnique bodies))
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn root).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn root).params values)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory
        context) := by
  have hprog := (cells_lowerPublic_exact adm accepted).1
  exact (Sem.Sim.comp (Lir.eval_mono _ words memory context)
    (cells_entry_eval_sim_typed adm (ArrayInline.cellsUserRoots slow (rootsOf config P)) entries
      entry sourceLookup den balance hbrw huniq hdun represented compatible hvalsOk hrepsOk arity
      heap)
    (cells_ptrEq_inlined_eval_sim adm hprog root words memory context)).mono
    (by rintro _ _ ⟨_, hret, rfl⟩; exact hret)

/-- **End-to-end FIR → `ArrayInline.lowerPublic … true slow` LIR simulation** at any root with
`CellsBoxedEntry`, parametric in `EntriesCover`. -/
theorem cells_public_entry_eval_sim_boxed
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (entry : CellsBoxedEntry F P uniqs slow root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory
        context) := by
  have hprog := (cells_lowerPublic_exact adm accepted).1
  exact (Sem.Sim.comp (Lir.eval_mono _ words memory context)
    (cells_entry_eval_sim_boxed adm (ArrayInline.cellsUserRoots slow (rootsOf config P)) entries
      entry sourceLookup den balance hbrw huniq represented compatible allBoxed arity heap)
    (cells_ptrEq_inlined_eval_sim adm hprog root words memory context)).mono
    (by rintro _ _ ⟨_, hret, rfl⟩; exact hret)

/-- **End-to-end FIR → `ArrayInline.lowerPublic … true slow` LIR simulation** at any exported user
root (`root ∈ F.exports`, `(NatCells.userSet F slow).contains root = true`). -/
theorem cells_public_entry_eval_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory
        context) :=
  cells_public_entry_eval_sim_boxed adm accepted entries
    (CellsBoxedEntry.of_export adm exported huser sourceLookup) sourceLookup den balance hbrw huniq
    represented compatible allBoxed arity heap

/-- Behavioral refinement corollary (`Sem.Behaviour.Refines`) for `ArrayInline.lowerPublic … true`.
-/
theorem cells_public_entry_eval_refines
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Behaviour.Refines
      (CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes)
      (Sem.behaviour (fun clock => Fir.run F clock root logical))
      (Sem.behaviour (fun clock => Lir.eval { lowered.runtime.program with main := root } clock
        words memory context)) :=
  Sem.Sim.refines (Fir.run_mono F root logical) (Lir.eval_mono _ words memory context)
    (cells_public_entry_eval_sim adm accepted entries exported huser sourceLookup den balance hbrw
      huniq represented compatible allBoxed arity heap)

/-- **Full end-to-end FIR → x86-64 object soundness** on the counted-cells route at an exported
function id `root`: composes `cells_public_entry_eval_sim` with `Backend.call_sim_export`. -/
theorem cells_object_call_sound
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists)
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc} {sym : String}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[root]? = some xf)
    (hconv : xf.conv = .sysvExport sym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv { l with main := root } bcfg.reps core₀ retAddr words memory
      context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes
          lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => cellsPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root logical)
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) := by
  have hfront := cells_public_entry_eval_sim adm accepted entries exported huser sourceLookup den
    balance hbrw huniq represented compatible allBoxed arity heap
  have hback := Backend.call_sim_export hs hv he hapart hf hconv words memory context core₀
    baseAddr retAddr flags inv hout
  exact Sem.Sim.comp (X86.ObjectEval.call_mono art.object sym baseAddr core₀ flags) hfront hback

/-! ### Unconditional `_of_none` corollaries (`∀ op, slow.entry op = none`) -/

theorem cells_public_entry_eval_sim_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory
        context) :=
  cells_public_entry_eval_sim adm accepted (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup den balance hbrw huniq represented compatible allBoxed arity heap

theorem cells_public_entry_eval_refines_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Behaviour.Refines
      (CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes)
      (Sem.behaviour (fun clock => Fir.run F clock root logical))
      (Sem.behaviour (fun clock => Lir.eval { lowered.runtime.program with main := root } clock
        words memory context)) :=
  cells_public_entry_eval_refines adm accepted (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup den balance hbrw huniq represented compatible allBoxed arity heap

theorem cells_object_call_sound_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values)
        v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values
      words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists)
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc} {sym : String}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[root]? = some xf)
    (hconv : xf.conv = .sysvExport sym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv { l with main := root } bcfg.reps core₀ retAddr words memory
      context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    let raw := cellsPtrEqStage F P pairs borrows slow
      (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        CellsReturnedOutput P pairs raw H addresses memory external context base limit regionBytes
          lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => cellsPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root logical)
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) :=
  cells_object_call_sound adm accepted (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup den balance hbrw huniq represented compatible allBoxed arity heap
    hs hv he hapart hf hconv inv hout

end EntrySim

/-! ## Section 4: `placeNats` facts and root-entry bridges (`placeNatArgs`, `placedExport`,
`rootWrapper`, `cx_drop`) -/

theorem placeNats_length {nc : Bool} :
    ∀ (H : Own.Heap nc) (ns : List Nat), (placeNats H ns).1.length = ns.length
  | _, [] => rfl
  | H, n :: ns => by simp only [placeNats, List.length_cons, placeNats_length _ ns]

theorem placeNats_ext :
    ∀ (ns : List Nat) (H : Own.Heap true), Own.Proof.Ext H (placeNats H ns).2
  | [], H => Own.Proof.Ext.refl H
  | n :: ns, H => by
    have h1 : Own.Proof.Ext H (Own.Plain.placeNat H n).2 := by
      by_cases hlt : n < 2 ^ 63
      · rw [placeNat_small H hlt]; exact Own.Proof.Ext.refl H
      · rw [placeNat_big H (Nat.le_of_not_lt hlt)]; exact Own.Proof.Ext.alloc .rc H _
    exact h1.trans (placeNats_ext ns _)

theorem placeNats_den :
    ∀ (ns : List Nat) (H : Own.Heap true),
      Sem.Forall2 (Own.Proof.Den (placeNats H ns).2) (placeNats H ns).1 (Fir.litArgs ns)
  | [], _ => .nil
  | n :: ns, H => by
    have hd0 : Own.Proof.Den (Own.Plain.placeNat H n).2 (Own.Plain.placeNat H n).1
        (.lit (.nat n)) := by
      by_cases hlt : n < 2 ^ 63
      · rw [placeNat_small H hlt]; exact Own.Proof.den_lit H (.nat n)
      · have hge : 2 ^ 63 ≤ n := Nat.le_of_not_lt hlt
        rw [placeNat_big H hge]
        exact Own.Proof.den_natCellN (Own.Proof.alloc_cell .rc H _)
          (Own.natCell?_natBody (by unfold Own.natCellMin; omega))
    exact .cons (hd0.ext (placeNats_ext ns _)) (placeNats_den ns _)

theorem placeNats_natValue :
    ∀ (ns : List Nat) (H : Own.Heap true) (v : Own.RVal),
      v ∈ (placeNats H ns).1 →
      ∃ n, v = .lit (.nat n) ∨ ∃ l rc m, v = .loc l ∧
        (placeNats H ns).2.cell? l = some (.live rc m (Own.natBody n))
  | [], _, _, hv => by cases hv
  | n :: ns, H, v, hv => by
    simp only [placeNats, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · by_cases hlt : n < 2 ^ 63
      · rw [placeNat_small H hlt]
        exact ⟨n, .inl rfl⟩
      · have hge : 2 ^ 63 ≤ n := Nat.le_of_not_lt hlt
        rw [placeNat_big H hge]
        have hc := Own.Proof.alloc_cell .rc H (Own.natBody n)
        have hext := placeNats_ext ns (H.alloc .rc (Own.natBody n)).2
        have hltSz : H.size < (H.alloc .rc (Own.natBody n)).2.size := by
          rw [Own.Proof.alloc_size]; omega
        refine ⟨n, .inr ⟨H.size, 1, .dyn, rfl, ?_⟩⟩
        simp only [placeNats, placeNat_big H hge]
        rw [hext.2 H.size hltSz]
        exact hc
    · exact placeNats_natValue ns _ v hv'

theorem placeNats_compatible {tables : RTables} {ns : List Nat} {H : Own.Heap true}
    {v : Own.RVal} (hv : v ∈ (placeNats H ns).1) : ArrValueCtorOk tables v := by
  rcases placeNats_natValue ns H v hv with ⟨_, rfl | ⟨_, _, _, rfl, -⟩⟩ <;> trivial

theorem placeNats_allBoxed {addresses : AddressMap} {mem : X86.Memory} {ns : List Nat}
    {H : Own.Heap true} {v : Own.RVal} (hv : v ∈ (placeNats H ns).1) :
    RawW.AllBoxed (arrRepModel (placeNats H ns).2 addresses mem) v := by
  obtain ⟨_, hnat⟩ := placeNats_natValue ns H v hv
  exact allBoxed_natValue hnat

theorem refsIn_selectBorrowed_add_selectOwned :
    ∀ (bs : List Bool) (vs : List Own.RVal) (k : Nat),
      Own.Rc.refsIn k (Own.Plain.selectBorrowedVals bs vs) +
        Own.Rc.refsIn k (Own.Plain.selectOwnedVals bs vs) = Own.Rc.refsIn k vs
  | [], _, _ => by simp [Own.Rc.refsIn]
  | _ :: _, [], _ => by simp [Own.Rc.refsIn]
  | b :: bs, v :: vs, k => by
    cases b <;>
      simp only [Own.Plain.selectBorrowedVals, Own.Plain.selectOwnedVals, Own.Rc.refsIn]
    · have ih := refsIn_selectBorrowed_add_selectOwned bs vs k; omega
    · have ih := refsIn_selectBorrowed_add_selectOwned bs vs k; omega

private theorem refsIn_pos_of_mem_loc :
    ∀ {vs : List Own.RVal} {l : Nat}, Own.RVal.loc l ∈ vs → 0 < Own.Rc.refsIn l vs
  | [], _, h => by cases h
  | v :: vs, l, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp [Own.Rc.refsIn]; omega
    · have ih := refsIn_pos_of_mem_loc h'
      cases v <;> simp [Own.Rc.refsIn] <;> omega

private theorem selectBorrowed_reachable {H : Own.Heap true} (bs : List Bool) (vs : List Own.RVal) :
    ∀ v, v ∈ Own.Plain.selectBorrowedVals bs vs →
      Own.Plain.ReachableFrom H
        (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals bs vs)) v := by
  intro v hv
  cases v with
  | loc l => exact .root (refsIn_pos_of_mem_loc hv)
  | lit _ | ctor0 _ | erased => exact .imm (fun _ h => by cases h)

private theorem cellsHeapState_split_borrows {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {vs : List Own.RVal} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word} (bs : List Bool)
    (heap : CellsHeapState P pairs H addresses mem (fun _ => 0) vs context base bump limit
      regionBytes slots lists) :
    let ext := fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals bs vs)
    Own.Rc.Balance H ext (Own.Plain.selectOwnedVals bs vs) ∧
    CellsHeapState P pairs H addresses mem ext (Own.Plain.selectOwnedVals bs vs)
      context base bump limit regionBytes slots lists := by
  dsimp only
  have hext : Own.Rc.holdRoots (fun _ => 0) vs =
      Own.Rc.holdRoots (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals bs vs))
        (Own.Plain.selectOwnedVals bs vs) := by
    funext k
    simp only [Own.Rc.holdRoots, Nat.zero_add]
    exact (refsIn_selectBorrowed_add_selectOwned bs vs k).symm
  have hready' := heap.arr.ready.congr_external hext
  have hbal : Own.Rc.Balance H (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals bs vs))
      (Own.Plain.selectOwnedVals bs vs) := by
    intro k
    have hb := hready'.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, Own.Rc.refsIn, Nat.add_zero, Own.Rc.holdRoots] at hb ⊢
    omega
  exact ⟨hbal, CellsHeapState.of_arr ⟨hready', heap.arr.ordered, heap.arr.compatible,
    heap.arr.extent⟩ heap.packed⟩

private theorem cellsHeapState_of_placeNats {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H' : Own.Heap true} {addresses' : AddressMap} {mem' : X86.Memory}
    {vs : List Own.RVal} {ns : List Nat} {context base bump' limit : Lir.Word} {regionBytes : Nat}
    {slots' : List Slot} {lists' : Nat → List Lir.Word}
    (hplace : placeNats ({} : Own.Heap true) ns = (vs, H'))
    (ready : UnifiedAllocatorReady H' addresses' mem' (fun k => 0 + Own.Rc.refsIn k vs)
      context base bump' limit slots' lists')
    (hHok : Own.Rc.HeapOk H') (hextent : limit.toNat - base.toNat ≤ regionBytes) :
    CellsHeapState P pairs H' addresses' mem' (fun _ => 0) vs context base bump' limit regionBytes
      slots' lists' := by
  have hbodies : ∀ {Q : Own.Body → Prop}, (∀ n, Own.natCellMin ≤ n → Q (Own.natBody n)) →
      ∀ l rc m b, H'.cell? l = some (.live rc m b) → Q b := fun hQ l rc m b hc => by
    have := placeNats_bodies hQ ns ({} : Own.Heap true)
      (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
    rw [hplace] at this
    exact this l rc m b hc
  have hfields : ∀ (tables : RTables) n, ∀ value ∈ (Own.natBody n).fields,
      ArrValueCtorOk tables value := by
    intro tables n value hv
    simp only [Own.natBody, List.mem_singleton] at hv
    subst hv; trivial
  have hnotArr : ∀ n, (Own.natBody n).ctor ≠ Fir.arrInfo (Own.natBody n).fields.length := by
    intro n; simp [Own.natBody, Own.natInfo, Fir.arrInfo]
  refine CellsHeapState.of_arr ⟨ready.congr_external (funext fun k => by simp [Own.Rc.holdRoots]),
    hHok, fun l rc m b hc => hbodies (fun n hn => ⟨.inr (.inr ⟨n, rfl, hn⟩), hfields _ n⟩)
      l rc m b hc, hextent⟩
    (PackedLitsAt.of_noArr fun l rc m b hc =>
      hbodies (Q := fun b => b.ctor ≠ Fir.arrInfo b.fields.length) (fun n _ => hnotArr n)
        l rc m b hc)

section Bridges
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
  {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func} {lowered : Public.Lowered}

/-- **`Rt.placeNatArgs` bridge to `cells_public_entry_eval_sim`**: starting from the empty
`CellsHeapState` (from `CellsHeapState.init`), placing arbitrary `Nat` arguments `ns` via
`Rt.placeNatArgs` establishes all preconditions of `cells_public_entry_eval_sim` at
`Fir.litArgs ns`. -/
theorem cells_placeNatArgs_public_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {root : Nat} {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P)) root ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory mem' : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ns : List Nat} {ws : List Lir.Word}
    (arity : ns.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    (hplace : Rt.placeNatArgs context memory ns = some (ws, mem')) :
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock ws mem'
        context) := by
  obtain ⟨vs, H', addresses', bump', slots', hpn, hwords, heap1⟩ := heap0.place hplace
  obtain ⟨hbal, heap2⟩ := cellsHeapState_split_borrows (borrows.getD root []) heap1
  have hden : Sem.Forall2 (Own.Proof.Den H') vs (Fir.litArgs ns) := by
    have := placeNats_den ns ({} : Own.Heap true)
    rwa [hpn] at this
  have hcompat : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v := fun v hv => by
    have hv' : v ∈ (placeNats ({} : Own.Heap true) ns).1 := by rwa [hpn]
    exact placeNats_compatible hv'
  have hbox : ∀ v ∈ vs, RawW.AllBoxed (arrRepModel H' addresses' mem') v := fun v hv => by
    have hv' : v ∈ (placeNats ({} : Own.Heap true) ns).1 := by rwa [hpn]
    have := placeNats_allBoxed (addresses := addresses') (mem := mem') hv'
    rwa [hpn] at this
  have hlenVs : vs.length = sourceFunction.params.length := by
    have := placeNats_length ({} : Own.Heap true) ns
    rw [hpn] at this
    exact this.trans arity
  have hnoUniq := Own.Plain.uniqsValid_export
    (checkScopedProgramN_ownedParts adm.scopedProgram).2.2.2.2 exported
  have huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
      (uniqs.getD root ([], false)).1 vs →
      Own.Plain.UniqVal F.ctors H'
        (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
        (Own.Plain.selectOwnedVals (borrows.getD root []) vs) v := by
    intro v hv
    rw [Own.Plain.selectUniqueVals_all_false _ _ _ hnoUniq] at hv
    cases hv
  exact (cells_public_entry_eval_sim adm accepted entries exported huser sourceLookup hden hbal
    (selectBorrowed_reachable _ _) huniq hwords hcompat hbox hlenVs heap2).mono
    (fun _ _ h => h.toObserved)

/-- **`NatCells.placedExport` stage simulation**: calling the placed export of root `i`
(`pfn := baseSize + rs.length + i`) on tagged words `ws` (placed by `Rt.placeNatArgs`) simulates
`Fir.run F clock root (Fir.litArgs ns)`. -/
theorem cells_placedExport_stage_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : rs[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs
        ((cellsBase P functions main ll).funcs.size + rs.length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory mem' : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ns : List Nat} {ws : List Lir.Word}
    (arity : ns.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    (hplace : Rt.placeNatArgs context memory ns = some (ws, mem')) :
    let pfn := (cellsBase P functions main ll).funcs.size + rs.length + i
    let lp := cellsPtrEqStage F P pairs borrows slow rs pfn ll
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (fun k => PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes * (k + 1))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (fun clock => Lir.eval lp clock ws mem' context) := by
  dsimp only
  let pfn := (cellsBase P functions main ll).funcs.size + rs.length + i
  let lp := cellsPtrEqStage F P pairs borrows slow rs pfn ll
  have progOk := adm.programOk rs pfn entries
  have facts := adm.funFacts
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hboxEntry := CellsBoxedEntry.of_export adm exported huser sourceLookup
  have hrootNone : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = none :=
    cellsExport_ptrEq_none exported
  obtain ⟨hretNone, hparamsExp, hnoUniq, -⟩ := hboxEntry
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs root sourceFunction sourceLookup
  obtain ⟨cfd, _, hcfd, -, hrangeP, hparamsEq, -⟩ := adm.consumed_source sourceLookup
  have harityEq : rootArity (consumed P pairs) root = sourceFunction.params.length := by
    simp [rootArity, hcfd, hparamsEq]
  have hpfn : lp.funcs[pfn]? =
      some (NatCells.placedExport root sourceFunction.params.length sym) := by
    rw [← harityEq]
    exact cellsPtrEqStage_placed adm.lowered.2 main pfn ll hi
  obtain ⟨vs, H', addresses', bump', slots', hpn, hwords, heap1⟩ := heap0.place hplace
  obtain ⟨hbal, heap2⟩ := cellsHeapState_split_borrows (borrows.getD root []) heap1
  have hden : Sem.Forall2 (Own.Proof.Den H') vs (Fir.litArgs ns) := by
    have := placeNats_den ns ({} : Own.Heap true)
    rwa [hpn] at this
  have hlenVs : vs.length = sourceFunction.params.length := by
    have := placeNats_length ({} : Own.Heap true) ns
    rw [hpn] at this; exact this.trans arity
  have hlenWs : ws.length = sourceFunction.params.length := hwords.length_eq.symm.trans hlenVs
  have hparamW : ∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths root 0, w = none := by
    intro w hw
    rw [facts.paramWidths root sourceFunction sourceLookup, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).1
  have hparamsAny : ∀ p ∈ sourceFunction.params.map Prod.fst,
      ((cellsL F P).cert.fn root).var p = .any := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).2.1
  have hpsOkL : Fir.Shape.ParamsOk ((cellsL F P).cert.fn root)
      (sourceFunction.params.map Prod.fst) ((cellsL F P).cert.fn root).params := by
    simpa only [cellsL_cert] using hpsOk
  have hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn root).params (Fir.litArgs ns) :=
    cells_export_valsOk hpsOkL hparamsAny (by simpa using hden.length.symm.trans hlenVs)
  have hcompat : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v := fun v hv => by
    have hv' : v ∈ (placeNats ({} : Own.Heap true) ns).1 := by rwa [hpn]
    exact placeNats_compatible hv'
  have hbox : ∀ v ∈ vs, RawW.AllBoxed (arrRepModel H' addresses' mem') v := fun v hv => by
    have hv' : v ∈ (placeNats ({} : Own.Heap true) ns).1 := by rwa [hpn]
    have := placeNats_allBoxed (addresses := addresses') (mem := mem') hv'
    rwa [hpn] at this
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem'))
      ((cellsL F P).cert.fn root).params vs :=
    cells_export_repsOk hpsOkL hparamsAny (by simpa using hlenVs) hbox
  have hwordArgs : ∀ p v, (p, v) ∈ (sourceFunction.params.map Prod.fst).zip vs →
      (cellsW F P).mem root p = true → NatCells.WordLits.IsWord v := by
    intro x v hxv hmem
    have hx := (List.of_mem_zip hxv).1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [(hparamsExp p hp).2.2] at hmem
    cases hmem
  have huniq' : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
      (uniqs.getD root ([], false)).1 vs →
      Own.Plain.UniqVal F.ctors H'
        (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
        (Own.Plain.selectOwnedVals (borrows.getD root []) vs) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    rw [Own.Plain.selectUniqueVals_all_false _ _ _ hnoUniq] at hv
    cases hv
  have hdunRoot : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
      (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) vs →
      Own.Plain.DunVal F.ctors H'
        (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
        (Own.Plain.selectOwnedVals (borrows.getD root []) vs) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    have hall := Own.Plain.zipAnd_all_false_left _
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1 hnoUniq
    rw [Own.Plain.selectUniqueVals_all_false _ _ _ hall] at hv
    cases hv
  obtain ⟨env0, henv0⟩ := bindParams_length {} (List.range sourceFunction.params.length) ws
    (by simp [hlenWs])
  let caller : Lir.Frame :=
    { fn := pfn, label := 0, pos := 1, env := env0, dsts := [sourceFunction.params.length] }
  obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, -, -, erased, entered, trace, _,
    activation⟩ := cells_entry_result (adm.ptrEqOk rs pfn) adm progOk sourceLookup huser hden hbal
      (selectBorrowed_reachable _ _) huniq' hdunRoot (Own.Plain.IsoClosed.empty _)
      (fun _ h => False.elim h) (cellSlots_of_tagged_listRel hparamW hwords) hwordArgs hcompat
      hvalsOk hrepsOk hlenVs (fun _ he => by rw [hrootNone] at he; cases he) [] context [caller]
  have hargsEval :
      Lir.evalArgs env0 ((List.range sourceFunction.params.length).map .v) = some ws := by
    have hget : ∀ j (hj : j < ws.length), env0[0 + j]? = some ws[j] := fun j hj => by
      have := bindParams_get henv0 List.nodup_range j (by simp; omega) hj
      simpa using this
    have := evalArgs_range 0 ws hget
    simpa [hlenWs] using this
  have hblk0 : (NatCells.placedExport root sourceFunction.params.length sym).blocks[0]? =
      some { body := #[.call [sourceFunction.params.length] root
                ((List.range sourceFunction.params.length).map .v)],
             term := .ret [.v sourceFunction.params.length] } := rfl
  have hcallStep := Lir.step_call (p := lp) (mem := mem') (ctx := context) (rest := [])
    (fr := { fn := pfn, label := 0, pos := 0, env := env0 }) hpfn hblk0 (by simp) rfl hargsEval
    entered
  have hprefix : Sem.Star (Lir.semStep lp)
      { mem := mem', ctx := context, stack := [{ fn := pfn, label := 0, pos := 0, env := env0 }] }
      1 (Lir.atState mem' context root offset 0 targetEnv [caller]) :=
    (Sem.Star.single (Lir.semStep_next.mpr hcallStep)).trans trace
  have hinit : Lir.State.initial lp ws mem' context =
      some { mem := mem', ctx := context,
             stack := [{ fn := pfn, label := 0, pos := 0, env := env0 }] } := by
    simp only [Lir.State.initial, Lir.enter]
    rw [show lp.main = pfn from rfl, hpfn]
    simp [NatCells.placedExport, henv0]
  have sourceArity : (Fir.litArgs ns).length = sourceFunction.params.length := by
    simp [Fir.litArgs, arity]
  refine (cellsResultAt_eval_sim_scaled_caller (P := P) (pairs := pairs) (lp := lp) (origin := H')
    (addresses := addresses') (originMem := mem')
    (external := fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
    (context := context) (base := base) (limit := limit) (regionBytes := regionBytes)
    (ρ := env0) hpfn hblk0 rfl rfl (ctors := F.ctors)
    (retUniq := (uniqs.getD root ([], false)).2) (retWord := (cellsW F P).ret root)
    (retShape := ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret))
    (strictCtor0 := !Own.Plain.mapHasEnsureUnique bodies)
    (retDun := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
    (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
    ?_ ?_).mono (fun _ _ h => h.toObserved)
  · simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
    rfl
  · intro clock
    have body := checked_physical_cells_of_entries adm rs pfn entries clock [] code H' addresses'
      (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
      (uniqs.getD root ([], false)).2 (fun _ => False) .leaf []
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD root .leaf)
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD root .leaf)
      (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD root [])
        (uniqs.getD root ([], false)).1)
      (sourceFunction.params.map Prod.fst)
      (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD root [])
        (uniqs.getD root ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) .leaf
      (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) (Fir.litArgs ns))
      (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) vs)
      (Own.Plain.selectOwnedVals (borrows.getD root []) vs) [] [] sourceFunction consumedFd
      { fn := root, blk := 0, rest := block.body,
        env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) vs }
      { fn := root, label := offset, pos := 0, env := targetEnv }
      mem' context base bump' limit regionBytes slots' (fun _ => []) [caller] sourceLookup
      activation (by simpa only [List.append_nil] using heap2)
    rw [erased, hretNone] at body
    refine ⟨_, hinit, ?_⟩
    rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun,
      ite_eq_left sourceArity]
    simp only [Sem.later]
    exact CellsResultAt.prefix hprefix (Own.Plain.ReachablePreserved.refl H' _)
      Own.Plain.PrivPreserved.refl (HeapHistory.refl _ _) (LiveBack.refl H')
      (arrKindsPreserved_refl H' addresses' mem') (by omega) body

/-- **`NatCells.placedExport` lowered simulation**: calling the placed export of root `i` in
`lowered.runtime.program` on `Rt.placeNatArgs`-placed words `ws` simulates
`Fir.run F clock root (Fir.litArgs ns)`. -/
theorem cells_placedExport_public_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (ArrayInline.cellsUserRoots slow (rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory mem' : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ns : List Nat} {ws : List Lir.Word}
    (arity : ns.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    (hplace : Rt.placeNatArgs context memory ns = some (ws, mem')) :
    let rs := ArrayInline.cellsUserRoots slow (rootsOf config P)
    let pfn := (cellsBase P functions main ll).funcs.size + rs.length + i
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (fun clock => Lir.eval { lowered.runtime.program with main := pfn } clock ws mem'
        context) := by
  have hprog := (cells_lowerPublic_exact adm accepted).1
  exact (Sem.Sim.comp (Lir.eval_mono _ ws mem' context)
    (cells_placedExport_stage_sim adm (ArrayInline.cellsUserRoots slow (rootsOf config P)) hi
      entries exported huser sourceLookup arity heap0 hplace)
    (cells_ptrEq_inlined_eval_sim adm hprog _ ws mem' context)).mono
    (by rintro _ _ ⟨_, h, rfl⟩; exact h)

/-- **`Rt.NatCells.rootWrapper` stage simulation**: calling the root wrapper of root `i`
(`wfn := baseSize + i`) on untagged 64-bit words `ws` from an empty `CellsHeapState` simulates
`Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat))`. -/
theorem cells_rootWrapper_stage_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : rs[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs
        ((cellsBase P functions main ll).funcs.size + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ws : List Lir.Word} (hlen : ws.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => [])) :
    let wfn := (cellsBase P functions main ll).funcs.size + i
    let lp := cellsPtrEqStage F P pairs borrows slow rs wfn ll
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (fun k => PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes * (k + 1))
      (fun clock => Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat)))
      (fun clock => Lir.eval lp clock ws memory context) := by
  dsimp only
  let wfn := (cellsBase P functions main ll).funcs.size + i
  let lp := cellsPtrEqStage F P pairs borrows slow rs wfn ll
  have progOk := adm.programOk rs wfn entries
  have facts := adm.funFacts
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hboxEntry := CellsBoxedEntry.of_export adm exported huser sourceLookup
  have hrootNone : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) root = none :=
    cellsExport_ptrEq_none exported
  obtain ⟨hretNone, hparamsExp, hnoUniq, -⟩ := hboxEntry
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs root sourceFunction sourceLookup
  obtain ⟨cfd, _, hcfd, -, hrangeP, hparamsEq, -⟩ := adm.consumed_source sourceLookup
  have harityEq : rootArity (consumed P pairs) root = sourceFunction.params.length := by
    simp [rootArity, hcfd, hparamsEq]
  obtain ⟨tLeaf, hleafEq, hFns⟩ := progOk.leaf
  rw [cellsTablesOf_leafAlloc, Option.some.injEq] at hleafEq
  have hwfn : lp.funcs[wfn]? =
      some (Rt.NatCells.rootWrapper tLeaf.alloc root sourceFunction.params.length sym) := by
    rw [← hleafEq, ← harityEq]
    exact cellsPtrEqStage_rootWrapper adm.lowered.2 main wfn ll hi
  have hlibF : (cellsTablesOf F P pairs slow).slow.library root = false := by
    rw [cellsTablesOf_slow]
    exact adm.libraryOk.1.sharing root huser
  obtain ⟨cfd', rootF, starts, hcfd', hrootF, hlow⟩ := progOk.user root hrangeP hlibF
  have hcfdEq : cfd = cfd' := Option.some.inj (hcfd.symm.trans hcfd')
  rcases hcfdEq with rfl
  obtain ⟨origFd, origB, horigF, horigB, hparamOrig, -, -, -⟩ :=
    checked_entry_blockN adm.scopedProgram
      (by rwa [← generate_size (checkScopedProgramN_generate adm.scopedProgram)]) sourceLookup
      (adm.consumed_source sourceLookup).choose_spec.choose_spec.2.1
  obtain ⟨orig', orig'Lookup, receipt⟩ := consumeAll_fun adm.consuming hcfd
  have hsameOrig : orig' = origFd := Option.some.inj (orig'Lookup.symm.trans horigF)
  subst hsameOrig
  obtain ⟨entryBody, -, hblk0⟩ := consumeFunction_blockAt receipt horigB
  have hlenOrig : origB.params.length = sourceFunction.params.length := by
    have h := congrArg List.length hparamOrig
    simpa only [List.length_map] using h
  have hrootParams : rootF.params.length = sourceFunction.params.length := by
    obtain ⟨_, _, ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, ⟨_, _, hp⟩ | ⟨_, _, _, _, _, hp⟩⟩ | hlg⟩ :=
      hlow.entry hblk0
    · rw [hp]; simpa only [List.length_map] using hlenOrig
    · exact hp.trans hlenOrig
    · rw [hp]; simpa only [List.length_map] using hlenOrig
    · exact hp.trans hlenOrig
    · exact hlg.2.2.2.2.2.1.trans hlenOrig
  obtain ⟨env0, henv0⟩ := bindParams_length {} (List.range sourceFunction.params.length) ws
    (by simp [hlen])
  have hinit : Lir.State.initial lp ws memory context =
      some { mem := memory, ctx := context,
             stack := [{ fn := wfn, label := 0, pos := 0, env := env0 }] } := by
    simp only [Lir.State.initial, Lir.enter, bind, Option.bind, show lp.main = wfn from rfl, hwfn,
      rootWrapper_params, henv0]
  have hready0 : UnifiedAllocatorReady ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0)
      context base base limit [] (fun _ => []) :=
    heap0.arr.ready.congr_external (funext fun k => by simp [Own.Rc.holdRoots, Own.Rc.refsIn])
  have sourceArity : (Fir.litArgs (ws.map UInt64.toNat)).length = sourceFunction.params.length := by
    simp [Fir.litArgs, hlen]
  let wF := Rt.NatCells.rootWrapper tLeaf.alloc root sourceFunction.params.length sym
  have hlastBlk : wF.blocks[3 * sourceFunction.params.length]? =
      some (wrapLast root sourceFunction.params.length) := rootWrapper_last
  rcases rootWrapper_spec hFns hwfn hrootF hrootParams hlen henv0 hready0 heap0.arr.ordered with
    ⟨vs, H', tws, rootEnv, mem', addresses', bump', slots', lists', c, ρ, hpn, hwords, -,
      hready', hHok', -, hbindRoot, hstarWrap, -⟩ | hstop
  · have heap1 := cellsHeapState_of_placeNats (P := P) (pairs := pairs) hpn hready' hHok'
      heap0.arr.extent
    obtain ⟨hbal, heap2⟩ := cellsHeapState_split_borrows (borrows.getD root []) heap1
    have hden : Sem.Forall2 (Own.Proof.Den H') vs (Fir.litArgs (ws.map UInt64.toNat)) := by
      have := placeNats_den (ws.map UInt64.toNat) ({} : Own.Heap true)
      rwa [hpn] at this
    have hlenVs : vs.length = sourceFunction.params.length := by
      have := placeNats_length ({} : Own.Heap true) (ws.map UInt64.toNat)
      rw [hpn, List.length_map] at this; exact this.trans hlen
    have hparamW : ∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths root 0, w = none := by
      intro w hw
      rw [facts.paramWidths root sourceFunction sourceLookup, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hparamsExp p hp).1
    have hparamsAny : ∀ p ∈ sourceFunction.params.map Prod.fst,
        ((cellsL F P).cert.fn root).var p = .any := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hparamsExp p hp).2.1
    have hpsOkL : Fir.Shape.ParamsOk ((cellsL F P).cert.fn root)
        (sourceFunction.params.map Prod.fst) ((cellsL F P).cert.fn root).params := by
      simpa only [cellsL_cert] using hpsOk
    have hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
        ((cellsL F P).cert.fn root).params (Fir.litArgs (ws.map UInt64.toNat)) :=
      cells_export_valsOk hpsOkL hparamsAny (by simpa using hden.length.symm.trans hlenVs)
    have hcompat : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v := fun v hv => by
      have hv' : v ∈ (placeNats ({} : Own.Heap true) (ws.map UInt64.toNat)).1 := by rwa [hpn]
      exact placeNats_compatible hv'
    have hbox : ∀ v ∈ vs, RawW.AllBoxed (arrRepModel H' addresses' mem') v := fun v hv => by
      have hv' : v ∈ (placeNats ({} : Own.Heap true) (ws.map UInt64.toNat)).1 := by rwa [hpn]
      have := placeNats_allBoxed (addresses := addresses') (mem := mem') hv'
      rwa [hpn] at this
    have hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem'))
        ((cellsL F P).cert.fn root).params vs :=
      cells_export_repsOk hpsOkL hparamsAny (by simpa using hlenVs) hbox
    have hwordArgs : ∀ p v, (p, v) ∈ (sourceFunction.params.map Prod.fst).zip vs →
        (cellsW F P).mem root p = true → NatCells.WordLits.IsWord v := by
      intro x v hxv hmem
      have hx := (List.of_mem_zip hxv).1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      rw [(hparamsExp p hp).2.2] at hmem
      cases hmem
    have huniq' : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 vs →
        Own.Plain.UniqVal F.ctors H'
          (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
          (Own.Plain.selectOwnedVals (borrows.getD root []) vs) v
          (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro v hv
      rw [Own.Plain.selectUniqueVals_all_false _ _ _ hnoUniq] at hv
      cases hv
    have hdunRoot : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) vs →
        Own.Plain.DunVal F.ctors H'
          (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
          (Own.Plain.selectOwnedVals (borrows.getD root []) vs) v
          (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro v hv
      have hall := Own.Plain.zipAnd_all_false_left _
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1 hnoUniq
      rw [Own.Plain.selectUniqueVals_all_false _ _ _ hall] at hv
      cases hv
    let caller : Lir.Frame :=
      { fn := wfn, label := 3 * sourceFunction.params.length, pos := 1, env := ρ,
        dsts := [4 * sourceFunction.params.length] }
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, -, -, erased, entered, trace, _,
      activation⟩ := cells_entry_result (adm.ptrEqOk rs wfn) adm progOk sourceLookup huser hden hbal
        (selectBorrowed_reachable _ _) huniq' hdunRoot (Own.Plain.IsoClosed.empty _)
        (fun _ h => False.elim h) (cellSlots_of_tagged_listRel hparamW hwords) hwordArgs hcompat
        hvalsOk hrepsOk hlenVs (fun _ he => by rw [hrootNone] at he; cases he) [] context [caller]
    have hcalleeEq : callee = { fn := root, label := 0, pos := 0, env := rootEnv } := by
      simp only [Lir.enter, bind, Option.bind, hrootF, hbindRoot, Option.some.injEq] at entered
      exact entered.symm
    subst hcalleeEq
    have hprefix := (hstarWrap []).trans trace
    refine (cellsResultAt_eval_sim_scaled_caller (P := P) (pairs := pairs) (lp := lp) (origin := H')
      (addresses := addresses') (originMem := mem')
      (external := fun k =>
        Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
      (context := context) (base := base) (limit := limit) (regionBytes := regionBytes)
      (ρ := ρ) hwfn hlastBlk rfl rfl (ctors := F.ctors)
      (retUniq := (uniqs.getD root ([], false)).2) (retWord := (cellsW F P).ret root)
      (retShape := ((cellsL F P).cert, ((cellsL F P).cert.fn root).ret))
      (strictCtor0 := !Own.Plain.mapHasEnsureUnique bodies)
      (retDun := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2)
      (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
      ?_ ?_).mono (fun _ _ h => h.toObserved)
    · simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
      rfl
    · intro clock
      have body := checked_physical_cells_of_entries adm rs wfn entries clock [] code H' addresses'
        (fun k => Own.Rc.refsIn k (Own.Plain.selectBorrowedVals (borrows.getD root []) vs))
        (uniqs.getD root ([], false)).2 (fun _ => False) .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD root .leaf)
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD root .leaf)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1)
        (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD root ([], false)).1) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst)
          (Fir.litArgs (ws.map UInt64.toNat)))
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) vs)
        (Own.Plain.selectOwnedVals (borrows.getD root []) vs) [] [] sourceFunction consumedFd
        { fn := root, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) vs }
        { fn := root, label := offset, pos := 0, env := targetEnv }
        mem' context base bump' limit regionBytes slots' lists' [caller] sourceLookup
        activation (by simpa only [List.append_nil] using heap2)
      rw [erased, hretNone] at body
      refine ⟨_, hinit, ?_⟩
      rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun,
        ite_eq_left sourceArity]
      simp only [Sem.later]
      exact CellsResultAt.prefix hprefix (Own.Plain.ReachablePreserved.refl H' _)
        Own.Plain.PrivPreserved.refl (HeapHistory.refl _ _) (LiveBack.refl H')
        (arrKindsPreserved_refl H' addresses' mem') (by omega) body
  · obtain ⟨_, hreach⟩ := hstop []
    have hfail := failsHeap_of_reachesHeap (hreach 0)
    refine (cellsResultAt_eval_sim_scaled (P := P) (pairs := pairs) (lp := lp)
      (origin := ({} : Own.Heap true)) (addresses := fun _ => none) (originMem := memory)
      (external := fun _ => 0) (context := context) (base := base) (limit := limit)
      (regionBytes := regionBytes) (ctors := F.ctors)
      (retUniq := false) (retWord := false) (retShape := ((cellsL F P).cert, .any))
      (strictCtor0 := false) (retDun := false)
      (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes) ?_ ?_).mono (fun _ _ h => h.toObserved)
    · simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
      rfl
    · intro clock
      exact ⟨_, hinit, CellsResultAt.of_failsHeap hfail⟩

/-- **`Rt.NatCells.rootWrapper` lowered simulation**: calling the root wrapper of root `i` in
`lowered.runtime.program` on untagged 64-bit words `ws` from an empty `CellsHeapState` simulates
`Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat))`. -/
theorem cells_rootWrapper_public_sim
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P))
        ((cellsBase P functions main ll).funcs.size + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ws : List Lir.Word} (hlen : ws.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => [])) :
    let wfn := (cellsBase P functions main ll).funcs.size + i
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat)))
      (fun clock => Lir.eval { lowered.runtime.program with main := wfn } clock ws memory
        context) := by
  have hprog := (cells_lowerPublic_exact adm accepted).1
  exact (Sem.Sim.comp (Lir.eval_mono _ ws memory context)
    (cells_rootWrapper_stage_sim adm (ArrayInline.cellsUserRoots slow (rootsOf config P)) hi
      entries exported huser sourceLookup hlen heap0)
    (cells_ptrEq_inlined_eval_sim adm hprog _ ws memory context)).mono
    (by rintro _ _ ⟨_, h, rfl⟩; exact h)

/-- **Full end-to-end FIR → x86-64 object soundness through `rootWrapper`**: composes
`cells_rootWrapper_public_sim` with `Backend.call_sim_export` on the `.sysvExport sym` wrapper. -/
theorem cells_rootWrapper_object_call_sound
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P))
        ((cellsBase P functions main ll).funcs.size + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ws : List Lir.Word} (hlen : ws.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[(cellsBase P functions main ll).funcs.size + i]? = some xf)
    (hconv : xf.conv = .sysvExport sym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv
      { l with main := (cellsBase P functions main ll).funcs.size + i }
      bcfg.reps core₀ retAddr ws memory context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        CellsObservedOutput P pairs context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => cellsPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat)))
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) := by
  have hfront := cells_rootWrapper_public_sim adm accepted hi entries exported huser sourceLookup
    hlen heap0
  have hback := Backend.call_sim_export hs hv he hapart hf hconv ws memory context core₀
    baseAddr retAddr flags inv hout
  exact Sem.Sim.comp (X86.ObjectEval.call_mono art.object sym baseAddr core₀ flags) hfront hback

/-- **Full end-to-end FIR → x86-64 object soundness through `placedExport`** (for arbitrary-size
`Nat` arguments placed via `Rt.placeNatArgs`). -/
theorem cells_placedExport_object_call_sound
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (ArrayInline.cellsUserRoots slow (rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (ArrayInline.cellsUserRoots slow (rootsOf config P)).length + i) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory mem' : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ns : List Nat} {ws : List Lir.Word}
    (arity : ns.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    (hplace : Rt.placeNatArgs context memory ns = some (ws, mem'))
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc} {psym : String}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[(cellsBase P functions main ll).funcs.size +
      (ArrayInline.cellsUserRoots slow (rootsOf config P)).length + i]? = some xf)
    (hconv : xf.conv = .sysvExport psym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv
      { l with main := (cellsBase P functions main ll).funcs.size +
        (ArrayInline.cellsUserRoots slow (rootsOf config P)).length + i }
      bcfg.reps core₀ retAddr ws mem' context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        CellsObservedOutput P pairs context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => cellsPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (X86.ObjectEval.call art.object psym baseAddr core₀ flags) := by
  have hfront := cells_placedExport_public_sim adm accepted hi entries exported huser sourceLookup
    arity heap0 hplace
  have hback := Backend.call_sim_export hs hv he hapart hf hconv ws mem' context core₀
    baseAddr retAddr flags inv hout
  exact Sem.Sim.comp (X86.ObjectEval.call_mono art.object psym baseAddr core₀ flags) hfront hback

/-- Calling `cx_drop` (`lowered.drop`) on a live root in `CellsHeapState` releases the root via
`Own.Rc.dropAll`, restores `CellsHeapState`, and preserves `Gen.ProtectedFrame`. -/
theorem cells_public_drop_protected
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {value : Own.RVal} {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hvw : valueWord addresses value = some word)
    (heap : CellsHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      CellsHeapState P pairs H' addresses mem' external []
        context base bump limit regionBytes slots' lists' ∧
      Gen.ProtectedFrame memory mem' context base bump ∧
      ∀ clock, charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop }
          clock [word] memory context = .ok ([1], mem') := by
  obtain ⟨hprog, -, -, -, hdropIdx⟩ := cells_lowerPublic_exact adm accepted
  let rs := ArrayInline.cellsUserRoots slow (rootsOf config P)
  let l := layoutOf P
  let T : List Lir.Func := cellsRootFuncs l (consumed P pairs) rs ++ [Public.dropWrapper l.decProc]
  let instFuncs := cellsInstFuncs F P borrows slow functions
  let baseProg := ArrayNative.rawProgram l instFuncs lowered.drop ll
  let X := ArrayInline.finishProgram l baseProg
  let rawDrop := cellsRawProgram l (consumed P pairs) rs instFuncs lowered.drop ll
  let inlDrop := ArrayInline.inlineProgram l rawDrop
  let instDrop := ArrayInline.finishProgram l rawDrop
  let target : Lir.Program := { lowered.runtime.program with main := lowered.drop }
  have hlen : instFuncs.length = l.sourceCount := by
    rw [show instFuncs.length = functions.length from cellsInstFuncs_length F P borrows slow functions]
    exact adm.lowered.2
  have hbaseSize : baseProg.funcs.size = (cellsBase P functions main ll).funcs.size := by
    have h1 : baseProg.funcs.size = (cellsBase P instFuncs main ll).funcs.size := by
      simp only [baseProg, cellsBase, Lir.Program.splitCriticalEdges_eq, Array.size_map,
        ArrayInline.finishProgram_funcs_size, ArrayNative.rawProgram, List.size_toArray,
        List.length_append, l]
    exact h1.trans (cellsBase_inst_size F P borrows slow functions main ll)
  have hbaseSize2 : baseProg.funcs.size = instFuncs.length + (ArrayNative.wrappers l).length +
      (ArrayNative.procedures l).length + 3 + (ArrayNative.arrayProcs l ll).length +
      (ArrayNative.arrReuseProcs l).length := by
    simp only [baseProg, ArrayNative.rawProgram, List.size_toArray, List.length_append,
      List.length_cons, List.length_nil]
  have hsrc : l.sourceCount ≤ baseProg.funcs.size := by omega
  have hdecLt : l.decProc < baseProg.funcs.size := by
    rw [hbaseSize2, arrWrappers_length, arrProcedures_length, hlen]
    simp only [Layout.decProc, Layout.incProc]; omega
  have hdropGe : l.sourceCount ≤ lowered.drop := by
    rw [hdropIdx, ← hbaseSize]; omega
  have hdecGe : l.sourceCount ≤ l.decProc := by
    simp only [l, Layout.decProc, Layout.incProc]; omega
  have hdropRaw : inlDrop.funcs[lowered.drop]? = some (Public.dropWrapper l.decProc) := by
    rw [ArrayInline.inlineProgram_get_ge l rawDrop hdropGe, hdropIdx, ← hbaseSize]
    exact cellsLowered_drop (B := baseProg) rfl
  have hprocRaw : inlDrop.funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
    rw [ArrayInline.inlineProgram_get_ge l rawDrop hdecGe]
    exact (cellsRawProgram_arrRuntimeFuncs hlen lowered.drop ll).decProc
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun k => external k + refsIn k [value]) context base bump limit slots lists :=
    heap.arr.ready.congr_external (funext fun k => by simp [holdRoots])
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', hprot, hkinds, hret0⟩ :=
    decArr_release_unified_tags hprocRaw hreadySplit hvw
  have hbal : Balance H external [value] := by
    intro k
    have hb := hreadySplit.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at hb ⊢
    omega
  have hHok' : Own.Rc.HeapOk H' := by
    obtain ⟨H₂, hd₂, _, hok₂⟩ := dropAll_heapOk H [value] hbal heap.arr.ordered
    rw [hdrop] at hd₂; cases hd₂; exact hok₂
  have hpacked' : PackedLitsAt H' addresses mem' := by
    intro ℓ w rc m b hc harr ⟨addr, haddr, hload⟩
    obtain ⟨r0, hc0⟩ := dropAll_live_of_live hdrop hc
    have htag := hkinds ℓ rc m b addr hc haddr
    exact heap.packed ℓ w r0 m b hc0 harr ⟨addr, haddr, htag.symm.trans hload⟩
  have heap' : CellsHeapState P pairs H' addresses mem' external []
      context base bump limit regionBytes slots' lists' :=
    CellsHeapState.of_arr
      ⟨hready'.congr_external (funext fun k => by simp [holdRoots, refsIn]), hHok',
        heap.arr.compatible.dropAll H [value] hdrop, heap.arr.extent⟩ hpacked'
  let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
  let fDrop0 : Lir.Frame := { fn := lowered.drop, label := 0, pos := 0, env := wEnv }
  let fDrop1 : Lir.Frame := { fn := lowered.drop, label := 0, pos := 1, env := wEnv }
  let fDec : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := decArrEnv word }
  have henterWrap : Lir.enter inlDrop lowered.drop [word] = some fDrop0 := by
    simp [Lir.enter, hdropRaw, Public.dropWrapper, decrementWrapper, Lir.bindParams, wEnv, fDrop0]
  have hinitState : Lir.State.initial inlDrop [word] memory context =
      some { mem := memory, ctx := context, stack := [fDrop0] } := by
    simp only [Lir.State.initial]
    rw [show inlDrop.main = lowered.drop from rfl, henterWrap]; rfl
  have henterProc : Lir.enter inlDrop l.decProc [word] = some fDec := by
    simp [Lir.enter, hprocRaw, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv, fDec]
  have hw0 : wEnv[0]? = some word := by simp [wEnv]
  have hblk : (Public.dropWrapper l.decProc).blocks[0]? =
      some { body := #[.call [] l.decProc [.v 0]], term := .ret [.imm 1] } := rfl
  have hcall : Lir.step inlDrop { mem := memory, ctx := context, stack := [fDrop0] } =
      .next { mem := memory, ctx := context, stack := [fDec, fDrop1] } true :=
    Lir.step_call hdropRaw hblk (by simp [fDrop0]) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval, fDrop0, hw0]) henterProc
  have hprocStar := hret0 fDrop1 [] rfl
  have hdone : Lir.step inlDrop { mem := mem', ctx := context, stack := [fDrop1] } =
      .done [1] mem' :=
    Lir.step_ret_done hdropRaw hblk rfl rfl (by simp [Lir.evalArgs, Lir.Arg.eval])
  have hstar : Sem.Star (Lir.semStep inlDrop)
      { mem := memory, ctx := context, stack := [fDrop0] } (1 + charges)
      { mem := mem', ctx := context, stack := [fDrop1] } :=
    (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hprocStar
  have hreaches : Sem.Reaches (Lir.semStep inlDrop)
      { mem := memory, ctx := context, stack := [fDrop0] } (1 + charges) (.ok ([1], mem')) :=
    Sem.Reaches.of_final hstar (Lir.semStep_done.mpr hdone ▸ .done) (Nat.le_refl _)
  have hinlEval : Lir.eval inlDrop (1 + charges) [word] memory context = .ok ([1], mem') :=
    (Lir.runs_eval hinitState).eq hreaches
  obtain ⟨clock', hinstEval⟩ : ∃ clock', Lir.eval instDrop clock' [word] memory context =
      .ok ([1], mem') := by
    obtain ⟨clock', h⟩ := FastDecArr.install_forward_eq (p := inlDrop) hprocRaw
      (by rw [hinlEval]; intro h; cases h) (by rw [hinlEval]; intro h; cases h)
    exact ⟨clock', h.trans hinlEval⟩
  have hXsize : X.funcs.size = baseProg.funcs.size := by simp [X]
  have hinstGet : ∀ g, instDrop.funcs[g]? =
      if g < X.funcs.size then X.funcs[g]? else T[g - X.funcs.size]? := fun g => by
    rw [hXsize]
    simpa [instDrop, rawDrop, cellsRawProgram, baseProg, T] using
      finishProgram_append_get l baseProg T.toArray hsrc hdecLt g
  have hbaseX : (cellsBase P instFuncs main ll).funcs =
      X.funcs.map Lir.Func.splitCriticalEdges := by
    simp only [cellsBase, Lir.Program.splitCriticalEdges_eq]; rfl
  have htargetGet : ∀ g, target.funcs[g]? =
      if g < X.funcs.size then (X.funcs[g]?).map Lir.Func.splitCriticalEdges
      else T[g - X.funcs.size]? := fun g => by
    change lowered.runtime.program.funcs[g]? = _
    rw [hprog, hbaseX]
    split
    · next hg => rw [Array.getElem?_append_left (by simpa using hg), Array.getElem?_map]
    · next hg => rw [Array.getElem?_append_right (by simp; omega)]; simp [T, l, rs]
  have hfinal : Lir.ProgSim instDrop target (Public.Spec.labels X) := {
    main := rfl
    funcs := by
      intro g G hG
      rw [hinstGet] at hG
      split at hG
      · next hg =>
        refine ⟨G.splitCriticalEdges, ?_, ?_⟩
        · rw [htargetGet, ite_eq_left hg, hG]; rfl
        · simpa [Public.Spec.labels, hG] using Lir.split_sim G
      · next hg =>
        refine ⟨G, ?_, ?_⟩
        · rw [htargetGet, ite_eq_right hg]; exact hG
        · have hnone : X.funcs[g]? = none := Array.getElem?_eq_none (by omega)
          simpa [Public.Spec.labels, hnone] using Lir.funcSim_refl G }
  refine ⟨H', mem', slots', lists', clock', hdrop, heap', hprot, fun clock hclk => ?_⟩
  have hinstClock : Lir.eval instDrop clock [word] memory context = .ok ([1], mem') :=
    (Lir.eval_mono instDrop [word] memory context hclk
      (by dsimp only; rw [hinstEval]; intro h; cases h)).trans hinstEval
  exact (program_eval_transfer hfinal clock [word] memory context
    (by rw [hinstClock]; intro h; cases h)).trans hinstClock

/-- `cells_public_drop_protected` without the frame-protection conjunct. -/
theorem cells_public_drop_sound
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {value : Own.RVal} {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hvw : valueWord addresses value = some word)
    (heap : CellsHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      CellsHeapState P pairs H' addresses mem' external []
        context base bump limit regionBytes slots' lists' ∧
      ∀ clock, charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop }
          clock [word] memory context = .ok ([1], mem') := by
  obtain ⟨H', mem', slots', lists', charges, hdrop, heap', -, heval⟩ :=
    cells_public_drop_protected adm accepted hvw heap
  exact ⟨H', mem', slots', lists', charges, hdrop, heap', heval⟩

/-! ### Unconditional `_of_none` bridge corollaries (`∀ op, slow.entry op = none`) -/

theorem cells_placeNatArgs_public_sim_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {root : Nat} {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory mem' : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ns : List Nat} {ws : List Lir.Word}
    (arity : ns.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    (hplace : Rt.placeNatArgs context memory ns = some (ws, mem')) :
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock ws mem'
        context) :=
  cells_placeNatArgs_public_sim adm accepted (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup arity heap0 hplace

theorem cells_rootWrapper_public_sim_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ws : List Lir.Word} (hlen : ws.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => [])) :
    let wfn := (cellsBase P functions main ll).funcs.size + i
    Sem.Sim (CellsObservedOutput P pairs context base limit regionBytes)
      (cellsPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat)))
      (fun clock => Lir.eval { lowered.runtime.program with main := wfn } clock ws memory
        context) :=
  cells_rootWrapper_public_sim adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hlen heap0

theorem cells_rootWrapper_object_call_sound_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ws : List Lir.Word} (hlen : ws.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[(cellsBase P functions main ll).funcs.size + i]? = some xf)
    (hconv : xf.conv = .sysvExport sym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv
      { l with main := (cellsBase P functions main ll).funcs.size + i }
      bcfg.reps core₀ retAddr ws memory context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        CellsObservedOutput P pairs context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => cellsPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root (Fir.litArgs (ws.map UInt64.toNat)))
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) :=
  cells_rootWrapper_object_call_sound adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hlen heap0 hs hv he hapart hf hconv inv hout

theorem cells_placedExport_object_call_sound_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (ArrayInline.cellsUserRoots slow (rootsOf config P))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    {memory mem' : X86.Memory} {context base limit : Lir.Word} {regionBytes : Nat}
    {ns : List Nat} {ws : List Lir.Word}
    (arity : ns.length = sourceFunction.params.length)
    (heap0 : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) memory (fun _ => 0) []
      context base base limit regionBytes [] (fun _ => []))
    (hplace : Rt.placeNatArgs context memory ns = some (ws, mem'))
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc} {psym : String}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[(cellsBase P functions main ll).funcs.size +
      (ArrayInline.cellsUserRoots slow (rootsOf config P)).length + i]? = some xf)
    (hconv : xf.conv = .sysvExport psym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv
      { l with main := (cellsBase P functions main ll).funcs.size +
        (ArrayInline.cellsUserRoots slow (rootsOf config P)).length + i }
      bcfg.reps core₀ retAddr ws mem' context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        CellsObservedOutput P pairs context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => cellsPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root (Fir.litArgs ns))
      (X86.ObjectEval.call art.object psym baseAddr core₀ flags) :=
  cells_placedExport_object_call_sound adm accepted hi (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup arity heap0 hplace hs hv he hapart hf hconv inv hout

end Bridges

end IxCC.Cfg.Rc.Proof.Array.Cells
