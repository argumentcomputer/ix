import IxCC.Cfg.Rc.Proof.Array.CellsStage
import IxCC.Cfg.Rc.Proof.Array.ReuseInline
import IxCC.Cfg.Rc.Proof.FastDecArr

/-! # The lowered cells program simulates its stage (`cells_inlined_eval_sim`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Rt.Lower (reachable pruneWith reachClosed)

/-! ## From the stage to the lowered program -/

/-- `ArrayInline.finishProgram` leaves functions appended after the runtime procedures alone. -/
theorem finishProgram_append_get (l : Layout) (p : Lir.Program) (tail : Array Lir.Func)
    (hsrc : l.sourceCount ≤ p.funcs.size) (hdec : l.decProc < p.funcs.size) (i : Nat) :
    (ArrayInline.finishProgram l { p with funcs := p.funcs ++ tail }).funcs[i]? =
      if i < p.funcs.size then (ArrayInline.finishProgram l p).funcs[i]?
      else tail[i - p.funcs.size]? := by
  simp only [ArrayInline.finishProgram, FastDecArr.install, ArrayInline.inlineProgram_eq_mapIdx,
    Array.getElem?_mapIdx]
  by_cases hi : i < p.funcs.size
  · rw [ite_eq_left hi, Array.getElem?_append_left hi]
  · rw [ite_eq_right hi, Array.getElem?_append_right (Nat.le_of_not_lt hi)]
    cases tail[i - p.funcs.size]? with
    | none => rfl
    | some G =>
      have h1 : ¬ i < l.sourceCount := by omega
      have h2 : i ≠ l.decProc := by omega
      simp [h1, h2]

theorem funcs_sum_le_split :
    ∀ (fs : List Lir.Func),
      (fs.map Lir.Func.size).sum ≤ (fs.map fun F => F.splitCriticalEdges.size).sum
  | [] => Nat.le_refl _
  | F :: fs => by
    simp only [List.map_cons, List.sum_cons]
    have h := Inline.func_size_le_split F
    have ih := funcs_sum_le_split fs
    omega

private theorem refines_refl_cells {α : Type} (r : Sem.Result α) : Sem.Result.Refines Eq r r := by
  cases r with
  | ok _ => exact .ok rfl
  | trap => exact .trap
  | timeout => exact .timeout
  | resource _ => exact .resource _
  | stuck => exact .stuck

/-- The prune labels of the stage's source functions. -/
def cellsPruneLabels (R : Rt.NatCells.CellTables) (C : Cfg.Program) (n f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < n then
    match C.fun? f with
    | none => Eq
    | some fd => match Rt.NatCells.functionRaw' (funTables R f) f fd with
      | .error _ => Eq
      | .ok (_, raw) => Rt.Proof.Kept (funBlocks R f raw) (reachable (funBlocks R f raw))
  else Eq

/-- The split labels of the stage's pruned source functions. -/
def cellsSplitLabels (R : Rt.NatCells.CellTables) (C : Cfg.Program) (n f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < n then Lir.splitRel (cellsPrunedSource R C f) else Eq

section
variable {R : Rt.NatCells.CellTables} {P : Program} {pairs : List (Nat × Cfg.Fun)}
  {rs : List (Fir.FunId × String)} {functions : List Lir.Func} {ll : ListLayout}

theorem cellsSource_raw_pruned
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) :
    Lir.ProgSim (cellsSourceStage P pairs rs (cellsRawSource R (consumed P pairs)) main ll)
      (cellsSourceStage P pairs rs (cellsPrunedSource R (consumed P pairs)) main ll)
      (cellsPruneLabels R (consumed P pairs) P.base.size) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [cellsSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := functionCells_spec hfunction
      refine ⟨cellsPrunedSource R (consumed P pairs) f, ?_, ?_⟩
      · rw [cellsSourceStage_get, ite_eq_left hf]
      · have blocks : (cellsRawSource R (consumed P pairs) f).blocks = (funBlocks R f raw).toArray := by
          simp [cellsRawSource, hfd, hraw]
        have equal : cellsPrunedSource R (consumed P pairs) f =
            { cellsRawSource R (consumed P pairs) f with
              blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray } := by
          simp [cellsRawSource, cellsPrunedSource, hfd, hraw]
        rw [equal, show cellsPruneLabels R (consumed P pairs) P.base.size f =
          Rt.Proof.Kept (funBlocks R f raw) (reachable (funBlocks R f raw)) by
            simp [cellsPruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero _)
          (funBlocks_ne_nil (functionCells'_ne_nil hraw))
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [cellsSourceStage_get, ite_eq_right hf]; exact lookup
      · simpa [cellsPruneLabels, hf] using Lir.funcSim_refl source

theorem cellsSource_pruned_split
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) :
    Lir.ProgSim (cellsSourceStage P pairs rs (cellsPrunedSource R (consumed P pairs)) main ll)
      (cellsRawProgram (layoutOf P) (consumed P pairs) rs functions main ll)
      (cellsSplitLabels R (consumed P pairs) P.base.size) where
  main := rfl
  funcs := by
    have length : functions.length = P.base.size := by simpa using (functionsCells_spec hfn).1
    intro f source lookup
    rw [cellsSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, _, equal⟩ := functionCells_spec hfunction
      refine ⟨target, ?_, ?_⟩
      · rw [cellsRawProgram_get, length, ite_eq_left hf]; exact index
      · have result : target = (cellsPrunedSource R (consumed P pairs) f).splitCriticalEdges := by
          simpa [cellsPrunedSource, hfd, hraw] using equal
        rw [result]
        simpa [cellsSplitLabels, hf] using Lir.split_sim (cellsPrunedSource R (consumed P pairs) f)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [cellsRawProgram_get, length, ite_eq_right hf]; exact lookup
      · simpa [cellsSplitLabels, hf] using Lir.funcSim_refl source

/-- Same-clock non-stuck preservation from the stage to `cellsRawProgram` over the lowered source
functions (pruning, then the source functions' edge split). -/
theorem cells_raw_eval_transfer
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) (clock : Nat)
    (regular : Lir.eval (cellsStage R P pairs rs root ll) clock words memory context ≠ .stuck) :
    Lir.eval (cellsRawProgram (layoutOf P) (consumed P pairs) rs functions root ll)
        clock words memory context =
      Lir.eval (cellsStage R P pairs rs root ll) clock words memory context := by
  have h1 := program_eval_transfer (cellsSource_raw_pruned (rs := rs) (ll := ll) hfn root)
    clock words memory context regular
  have h2 := program_eval_transfer (cellsSource_pruned_split (rs := rs) (ll := ll) hfn root)
    clock words memory context (by rw [h1]; exact regular)
  exact h2.trans h1

/-- **The lowered cells program simulates its stage**, both entered at `root`: pruning and edge
splitting of the source functions, `ArrayInline.inlineProgram_sim_clock`,
`FastDecArr.install_sim_clock`, and the final edge split, which leaves the appended root
functions and `cx_drop` as they are. -/
theorem cells_inlined_eval_sim {prog : Lir.Program} {main : Nat}
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (hprog : prog.funcs = (cellsBase P functions main ll).funcs ++
      (cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
        [Public.dropWrapper (layoutOf P).decProc]).toArray)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (ArrayInline.arrLoweredClock prog)
      (fun clock => Lir.eval (cellsStage R P pairs rs root ll) clock words memory context)
      (fun clock => Lir.eval { prog with main := root } clock words memory context) := by
  have hlen : functions.length = (layoutOf P).sourceCount := by
    simpa [layoutOf] using (functionsCells_spec hfn).1
  let l := layoutOf P
  have hlen' : functions.length = l.sourceCount := hlen
  let T : List Lir.Func := cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
    [Public.dropWrapper (layoutOf P).decProc]
  let base := ArrayNative.rawProgram l functions root ll
  let X := ArrayInline.finishProgram l base
  let raw := cellsRawProgram l (consumed P pairs) rs functions root ll
  let inl := ArrayInline.inlineProgram l raw
  let inst := ArrayInline.finishProgram l raw
  let target : Lir.Program := { prog with main := root }
  have hrt : ArrayInline.ArrRuntimeFuncs l raw := cellsRawProgram_arrRuntimeFuncs hlen root ll
  have hrtReuse : ArrayInline.ArrReuseRuntimeFuncs l raw :=
    cellsRawProgram_arrReuseRuntimeFuncs hlen root ll
  have hdecGe : l.sourceCount ≤ l.decProc := by
    simp only [l, Layout.decProc, Layout.incProc]; omega
  have hdecInl : inl.funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
    rw [ArrayInline.inlineProgram_get_ge l raw hdecGe]
    exact hrt.decProc
  have hbaseSize : base.funcs.size = functions.length + (ArrayNative.wrappers l).length +
      (ArrayNative.procedures l).length + 3 + (ArrayNative.arrayProcs l ll).length +
      (ArrayNative.arrReuseProcs l).length := by
    simp only [base, ArrayNative.rawProgram, List.size_toArray, List.length_append,
      List.length_cons, List.length_nil]
  have hsrc : l.sourceCount ≤ base.funcs.size := by omega
  have hdecLt : l.decProc < base.funcs.size := by
    rw [hbaseSize, arrWrappers_length, arrProcedures_length, hlen']
    simp only [Layout.decProc, Layout.incProc]
    omega
  have hXsize : X.funcs.size = base.funcs.size := by simp [X]
  have hinstGet : ∀ g, inst.funcs[g]? =
      if g < X.funcs.size then X.funcs[g]? else T[g - X.funcs.size]? := by
    intro g
    rw [hXsize]
    have h := finishProgram_append_get l base T.toArray hsrc hdecLt g
    simpa [inst, raw, cellsRawProgram, base, T] using h
  have hbaseX : (cellsBase P functions main ll).funcs = X.funcs.map Lir.Func.splitCriticalEdges := by
    simp only [cellsBase, Lir.Program.splitCriticalEdges_eq]
    rfl
  have htargetGet : ∀ g, target.funcs[g]? =
      if g < X.funcs.size then (X.funcs[g]?).map Lir.Func.splitCriticalEdges
      else T[g - X.funcs.size]? := by
    intro g
    change prog.funcs[g]? = _
    rw [hprog, hbaseX]
    split
    · next hg =>
      rw [Array.getElem?_append_left (by simpa using hg), Array.getElem?_map]
    · next hg =>
      rw [Array.getElem?_append_right (by simp; omega)]
      simp [T]
  -- The final split: the source functions and runtime procedures are split, the rest kept.
  have hfinal : Lir.ProgSim inst target (Public.Spec.labels X) := {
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
  have hinstFuncs : inst.funcs.toList = X.funcs.toList ++ T := by
    apply List.ext_getElem?
    intro g
    rw [Array.getElem?_toList, hinstGet]
    split
    · next hg => rw [List.getElem?_append_left (l₁ := X.funcs.toList) (by rw [Array.length_toList]; exact hg),
        Array.getElem?_toList]
    · next hg => rw [List.getElem?_append_right (l₁ := X.funcs.toList) (by rw [Array.length_toList]; omega),
        Array.length_toList]
  have hprogFuncs : prog.funcs.toList = X.funcs.toList.map Lir.Func.splitCriticalEdges ++ T := by
    rw [hprog, hbaseX]
    simp [T]
  have hsize : inst.size ≤ prog.size := by
    rw [Inline.program_size_eq_sum, Inline.program_size_eq_sum, hinstFuncs, hprogFuncs]
    simp only [List.map_append, List.sum_append, List.map_map]
    have h := funcs_sum_le_split X.funcs.toList
    have heq : (X.funcs.toList.map (Lir.Func.size ∘ Lir.Func.splitCriticalEdges)) =
        X.funcs.toList.map fun F => F.splitCriticalEdges.size := rfl
    rw [heq]
    omega
  have hleInst : ∀ n, Lir.fuelFor inst n ≤ Lir.fuelFor prog n := fun n => by
    unfold Lir.fuelFor
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hsize 1)
  have hle : ∀ n, Lir.fuelFor inl n ≤ Lir.fuelFor prog n := fun n =>
    Nat.le_trans (FastDecArr.fuelFor_le_install hdecInl n) (hleInst n)
  have hmono : ∀ {a b}, a ≤ b → Lir.fuelFor prog a ≤ Lir.fuelFor prog b :=
    fun hab => by unfold Lir.fuelFor; exact Nat.mul_le_mul_right _ (by omega)
  have hfuel : ∀ k, ArrayInline.arrInlineClock inl k ≤ ArrayInline.arrInlineClock prog k := by
    intro k
    unfold ArrayInline.arrInlineClock
    dsimp only
    have h0 := hle k
    have hk1 : k + 4 * Lir.fuelFor inl k ≤ k + 4 * Lir.fuelFor prog k := by omega
    have h1 := Nat.le_trans (hle (k + 4 * Lir.fuelFor inl k)) (hmono hk1)
    omega
  have hsimInl := ArrayInline.inlineProgram_sim_clock hrt hrtReuse words memory context hfuel
  have hsimInst : Sem.Sim Eq (fun k => k + 3 * Lir.fuelFor prog k)
      (fun clock => Lir.eval inl clock words memory context)
      (fun clock => Lir.eval inst clock words memory context) :=
    FastDecArr.install_sim_clock hdecInl words memory context (fun k => by
      have := hleInst k
      change k + 3 * Lir.fuelFor inst k ≤ k + 3 * Lir.fuelFor prog k
      omega)
  have hsim1 : Sem.Sim Eq id
      (fun clock => Lir.eval (cellsStage R P pairs rs root ll) clock words memory context)
      (fun clock => Lir.eval raw clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval (cellsStage R P pairs rs root ll) k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · exact ⟨k, by
          rw [cells_raw_eval_transfer hfn root words memory context k hst]
          exact refines_refl_cells _⟩
    timeout := fun k hto => by
      have hst : Lir.eval (cellsStage R P pairs rs root ll) k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((cells_raw_eval_transfer hfn root words memory context k hst).trans hto) }
  have hsim2 : Sem.Sim Eq id
      (fun clock => Lir.eval inst clock words memory context)
      (fun clock => Lir.eval target clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval inst k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · exact ⟨k, by
          rw [program_eval_transfer hfinal k words memory context hst]
          exact refines_refl_cells _⟩
    timeout := fun k hto => by
      have hst : Lir.eval inst k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((program_eval_transfer hfinal k words memory context hst).trans hto) }
  have hcomp12 := Sem.Sim.comp (Lir.eval_mono inl words memory context) hsim1 hsimInl
  have hcomp123 := Sem.Sim.comp (Lir.eval_mono inst words memory context) hcomp12 hsimInst
  have hcomp := Sem.Sim.comp (Lir.eval_mono target words memory context) hcomp123 hsim2
  exact hcomp.mono (by rintro _ _ ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl)

end

/-! ## `PtrEq`-instrumented stage simulation -/

section PtrEqStageSim

/-- Label relation for pruning a `PtrEq`-instrumented cells function (polymorphic in `plan`). -/
def cellsPtrEqPruneLabelsPlan (R : Rt.NatCells.CellTables) (C : Cfg.Program)
    (plan : List PtrEq.PtrEqEntry) (n f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < n then
    PtrEq.instrumentAtRel plan f (cellsRawSource R C f) (cellsPruneLabels R C n f)
  else Eq

/-- Label relation for splitting a pruned `PtrEq`-instrumented cells function (polymorphic in `plan`). -/
def cellsPtrEqSplitLabelsPlan (R : Rt.NatCells.CellTables) (C : Cfg.Program)
    (plan : List PtrEq.PtrEqEntry) (n f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < n then
    PtrEq.instrumentAtRel plan f (cellsPrunedSource R C f) (Lir.splitRel (cellsPrunedSource R C f))
  else Eq

private theorem cellsSource_ptrEq_pruned_plan {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    {ll : ListLayout} (plan : List PtrEq.PtrEqEntry) (baseFn : Nat → Nat)
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry plan f = some e → e.hasSelfTail = true →
      PtrEq.isLoopEntry (cellsRawSource R (consumed P pairs) f) = true)
    (main : Nat) :
    Lir.ProgSim
      (cellsSourceStage P pairs rs (fun f =>
        PtrEq.instrumentAtBase (layoutOf P) plan (baseFn f) f
          (cellsRawSource R (consumed P pairs) f)) main ll)
      (cellsSourceStage P pairs rs (fun f =>
        PtrEq.instrumentAtBase (layoutOf P) plan (baseFn f) f
          (cellsPrunedSource R (consumed P pairs) f)) main ll)
      (cellsPtrEqPruneLabelsPlan R (consumed P pairs) plan P.base.size) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [cellsSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := functionCells_spec hfunction
      refine ⟨PtrEq.instrumentAtBase (layoutOf P) plan (baseFn f) f
          (cellsPrunedSource R (consumed P pairs) f),
        by rw [cellsSourceStage_get, ite_eq_left hf], ?_⟩
      have blocks : (cellsRawSource R (consumed P pairs) f).blocks = (funBlocks R f raw).toArray := by
        simp [cellsRawSource, hfd, hraw]
      have equal : cellsPrunedSource R (consumed P pairs) f =
          { cellsRawSource R (consumed P pairs) f with
            blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray } := by
        simp [cellsRawSource, cellsPrunedSource, hfd, hraw]
      have hsim : Lir.FuncSim (cellsRawSource R (consumed P pairs) f)
          (cellsPrunedSource R (consumed P pairs) f)
          (Rt.Proof.Kept (funBlocks R f raw) (reachable (funBlocks R f raw))) := by
        rw [equal]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero _)
          (funBlocks_ne_nil (functionCells'_ne_nil hraw))
      have hne1 : (cellsRawSource R (consumed P pairs) f).blocks.isEmpty = false := by
        rw [blocks]
        have hne := funBlocks_ne_nil (R := R) (f := f) (functionCells'_ne_nil hraw)
        cases hfb : funBlocks R f raw with
        | nil => exact absurd hfb hne
        | cons _ _ => rfl
      have hne2 : (cellsPrunedSource R (consumed P pairs) f).blocks.isEmpty = false := by
        cases h0 : (cellsRawSource R (consumed P pairs) f).blocks[0]? with
        | none =>
          have hsz0 : (cellsRawSource R (consumed P pairs) f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hne1
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsim.block hsim.entry h0
          have hlt0 : 0 < (cellsPrunedSource R (consumed P pairs) f).blocks.size :=
            (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      have hlab : cellsPtrEqPruneLabelsPlan R (consumed P pairs) plan P.base.size f =
          PtrEq.instrumentAtRel plan f (cellsRawSource R (consumed P pairs) f)
            (Rt.Proof.Kept (funBlocks R f raw) (reachable (funBlocks R f raw))) := by
        simp [cellsPtrEqPruneLabelsPlan, cellsPruneLabels, hf, hfd, hraw]
      rw [hlab]
      refine PtrEq.instrumentAtBase_funcSim (layoutOf P) plan (baseFn f) f hsim hne1 hne2 ?_
      intro e he hst
      have hle1 := hloop f e hf he hst
      obtain ⟨hle2, hK11, h01⟩ :=
        PtrEq.prune_isLoopEntry_and_kept blocks closed (Rt.Proof.reachable_zero _) hle1
      exact ⟨hle1, equal ▸ hle2, hK11, h01⟩
    · next hf =>
      refine ⟨source, by rw [cellsSourceStage_get, ite_eq_right hf]; exact lookup, ?_⟩
      rw [cellsPtrEqPruneLabelsPlan, ite_eq_right hf]
      exact Lir.funcSim_refl source

private theorem cellsSource_ptrEq_split_plan {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    {ll : ListLayout} (plan : List PtrEq.PtrEqEntry)
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry plan f = some e → e.hasSelfTail = true →
      PtrEq.isLoopEntry (cellsRawSource R (consumed P pairs) f) = true)
    (main : Nat) :
    Lir.ProgSim
      (cellsSourceStage P pairs rs (fun f =>
        PtrEq.instrumentAtBase (layoutOf P) plan
          (Inline.freshBase ((cellsPrunedSource R (consumed P pairs) f).splitCriticalEdges)) f
          (cellsPrunedSource R (consumed P pairs) f)) main ll)
      (cellsRawProgram (layoutOf P) (consumed P pairs) rs
        (PtrEq.instrumentFuncs (layoutOf P) plan functions) main ll)
      (cellsPtrEqSplitLabelsPlan R (consumed P pairs) plan P.base.size) where
  main := rfl
  funcs := by
    have length : functions.length = P.base.size := by simpa using (functionsCells_spec hfn).1
    have hinstLen : (PtrEq.instrumentFuncs (layoutOf P) plan functions).length = P.base.size := by
      rw [PtrEq.instrumentFuncs_length, length]
    intro f source lookup
    rw [cellsSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, equal⟩ := functionCells_spec hfunction
      have result : target = (cellsPrunedSource R (consumed P pairs) f).splitCriticalEdges := by
        simpa [cellsPrunedSource, hfd, hraw] using equal
      have hsimRaw : Lir.FuncSim (cellsRawSource R (consumed P pairs) f)
          (cellsPrunedSource R (consumed P pairs) f)
          (Rt.Proof.Kept (funBlocks R f raw) (reachable (funBlocks R f raw))) := by
        have blocks : (cellsRawSource R (consumed P pairs) f).blocks = (funBlocks R f raw).toArray := by
          simp [cellsRawSource, hfd, hraw]
        have eqP : cellsPrunedSource R (consumed P pairs) f =
            { cellsRawSource R (consumed P pairs) f with
              blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray } := by
          simp [cellsRawSource, cellsPrunedSource, hfd, hraw]
        rw [eqP]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero _)
          (funBlocks_ne_nil (R := R) (f := f) (functionCells'_ne_nil hraw))
      have hsimSplit : Lir.FuncSim (cellsPrunedSource R (consumed P pairs) f) target
          (Lir.splitRel (cellsPrunedSource R (consumed P pairs) f)) := by
        rw [result]; exact Lir.split_sim (cellsPrunedSource R (consumed P pairs) f)
      have hneRaw : (cellsRawSource R (consumed P pairs) f).blocks.isEmpty = false := by
        have blocks : (cellsRawSource R (consumed P pairs) f).blocks = (funBlocks R f raw).toArray := by
          simp [cellsRawSource, hfd, hraw]
        rw [blocks]
        have hne := funBlocks_ne_nil (R := R) (f := f) (functionCells'_ne_nil hraw)
        cases hfb : funBlocks R f raw with
        | nil => exact absurd hfb hne
        | cons _ _ => rfl
      have hne1 : (cellsPrunedSource R (consumed P pairs) f).blocks.isEmpty = false := by
        cases h0 : (cellsRawSource R (consumed P pairs) f).blocks[0]? with
        | none =>
          have hsz0 : (cellsRawSource R (consumed P pairs) f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hneRaw
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimRaw.block hsimRaw.entry h0
          have hlt0 : 0 < (cellsPrunedSource R (consumed P pairs) f).blocks.size :=
            (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      have hne2 : target.blocks.isEmpty = false := by
        cases h0 : (cellsPrunedSource R (consumed P pairs) f).blocks[0]? with
        | none =>
          have hsz0 : (cellsPrunedSource R (consumed P pairs) f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hne1
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimSplit.block hsimSplit.entry h0
          have hlt0 : 0 < target.blocks.size := (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      refine ⟨PtrEq.instrumentAt (layoutOf P) plan f target, ?_, ?_⟩
      · rw [cellsRawProgram_get, hinstLen, ite_eq_left hf, PtrEq.instrumentFuncs_getElem?, index]
        rfl
      · have hinstEq : PtrEq.instrumentAt (layoutOf P) plan f target =
            PtrEq.instrumentAtBase (layoutOf P) plan
              (Inline.freshBase ((cellsPrunedSource R (consumed P pairs) f).splitCriticalEdges)) f target := by
          simp only [PtrEq.instrumentAt, PtrEq.instrumentFunc, PtrEq.instrumentAtBase, ← result]
        rw [hinstEq, cellsPtrEqSplitLabelsPlan, ite_eq_left hf]
        refine PtrEq.instrumentAtBase_funcSim (layoutOf P) plan
          (Inline.freshBase ((cellsPrunedSource R (consumed P pairs) f).splitCriticalEdges)) f
          hsimSplit hne1 hne2 ?_
        intro e he hst
        have hleRaw := hloop f e hf he hst
        have blocks : (cellsRawSource R (consumed P pairs) f).blocks = (funBlocks R f raw).toArray := by
          simp [cellsRawSource, hfd, hraw]
        have eqP : cellsPrunedSource R (consumed P pairs) f =
            { cellsRawSource R (consumed P pairs) f with
              blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray } := by
          simp [cellsRawSource, cellsPrunedSource, hfd, hraw]
        have hlePruned : PtrEq.isLoopEntry (cellsPrunedSource R (consumed P pairs) f) = true :=
          eqP ▸ (PtrEq.prune_isLoopEntry_and_kept blocks closed (Rt.Proof.reachable_zero _) hleRaw).1
        obtain ⟨hleSplit, hS11, hS01⟩ := PtrEq.split_isLoopEntry_and_rel hlePruned
        exact ⟨hlePruned, result ▸ hleSplit, hS11, hS01⟩
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [cellsRawProgram_get, hinstLen, ite_eq_right hf]; exact lookup
      · rw [cellsPtrEqSplitLabelsPlan, ite_eq_right hf]
        exact Lir.funcSim_refl source

/-- Helper: every self-tail `PtrEq` entry in an admitted cells compile has `isLoopEntry = true`
on its raw source function. -/
theorem cellsAdmission_ptrEq_isLoopEntry {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {e : PtrEq.PtrEqEntry} (hf : f < P.base.size)
    (he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e)
    (hst : e.hasSelfTail = true) :
    PtrEq.isLoopEntry (cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f) = true := by
  obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', _, _, _, _, _, _, fdF, _, _, _, _, _, _, hfdFLkp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhasSelf⟩ :=
    PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hfdF' : F.fun? f = some fdF := hcfEq ▸ hfdFLkp
  obtain ⟨consumedFd, _, hcons, _, _⟩ := (functionsCells_spec adm.lowered.1).2 (i := f) (f := f) (by simp [hf])
  have hcodeSelf : PtrEq.codeHasSelfTail f fdF.body = true := by
    rw [← hcfEq, ← hhasSelf]; exact hst
  exact (cellsAdmission_codeHasSelfTail_isLoopEntry adm hf hfdF' hcons hcodeSelf).2

/-- Same-clock non-stuck preservation from `cellsPtrEqStage` to `cellsRawProgram` over the
`PtrEq`-instrumented lowered source functions. -/
theorem cells_ptrEq_raw_eval_transfer {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {main : Nat} {functions : List Lir.Func} {ll : ListLayout}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) (clock : Nat)
    (regular : Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll) clock words memory context ≠ .stuck) :
    Lir.eval (cellsRawProgram (layoutOf P) (consumed P pairs) rs
        (cellsInstFuncs F P borrows slow functions) root ll) clock words memory context =
      Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll) clock words memory context := by
  have hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e →
      e.hasSelfTail = true →
      PtrEq.isLoopEntry (cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f) = true :=
    fun _ _ hf he hst => cellsAdmission_ptrEq_isLoopEntry adm hf he hst
  have h1 := program_eval_transfer
    (cellsSource_ptrEq_pruned_plan (rs := rs) (ll := ll) (cellsPtrEqPlan F P borrows slow)
      (cellsPtrEqBase F P pairs slow) adm.lowered.1 hloop root)
    clock words memory context regular
  have h2 := program_eval_transfer
    (cellsSource_ptrEq_split_plan (rs := rs) (ll := ll) (cellsPtrEqPlan F P borrows slow)
      adm.lowered.1 hloop root)
    clock words memory context (by dsimp only [cellsPtrEqBase] at h1; rw [h1]; exact regular)
  dsimp only [cellsPtrEqBase] at h1
  exact h2.trans h1

/-- **The lowered `PtrEq`-instrumented cells program simulates `cellsPtrEqStage`**, entered at any `root`. -/
theorem cells_ptrEq_inlined_eval_sim {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {functions : List Lir.Func} {ll : ListLayout}
    {prog : Lir.Program} {main : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (hprog : prog.funcs = (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll).funcs ++
      (cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
        [Public.dropWrapper (layoutOf P).decProc]).toArray)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (ArrayInline.arrLoweredClock prog)
      (fun clock => Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll) clock words memory context)
      (fun clock => Lir.eval { prog with main := root } clock words memory context) := by
  have hlen : (cellsInstFuncs F P borrows slow functions).length = (layoutOf P).sourceCount := by
    rw [cellsInstFuncs_length]
    simpa [layoutOf] using (functionsCells_spec adm.lowered.1).1
  have hsim1 : Sem.Sim Eq id
      (fun clock => Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll) clock words memory context)
      (fun clock => Lir.eval (cellsRawProgram (layoutOf P) (consumed P pairs) rs
        (cellsInstFuncs F P borrows slow functions) root ll) clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll) k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · exact ⟨k, by
          rw [cells_ptrEq_raw_eval_transfer adm root words memory context k hst]
          exact refines_refl_cells _⟩
    timeout := fun k hto => by
      have hst : Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll) k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((cells_ptrEq_raw_eval_transfer adm root words memory context k hst).trans hto) }
  generalize cellsInstFuncs F P borrows slow functions = instFuncs at hlen hprog hsim1
  let l := layoutOf P
  have hlen' : instFuncs.length = l.sourceCount := hlen
  let T : List Lir.Func := cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
    [Public.dropWrapper (layoutOf P).decProc]
  let base := ArrayNative.rawProgram l instFuncs root ll
  let X := ArrayInline.finishProgram l base
  let raw := cellsRawProgram l (consumed P pairs) rs instFuncs root ll
  let inl := ArrayInline.inlineProgram l raw
  let inst := ArrayInline.finishProgram l raw
  let target : Lir.Program := { prog with main := root }
  have hrt : ArrayInline.ArrRuntimeFuncs l raw := cellsRawProgram_arrRuntimeFuncs hlen root ll
  have hrtReuse : ArrayInline.ArrReuseRuntimeFuncs l raw :=
    cellsRawProgram_arrReuseRuntimeFuncs hlen root ll
  have hdecGe : l.sourceCount ≤ l.decProc := by
    simp only [l, Layout.decProc, Layout.incProc]; omega
  have hdecInl : inl.funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
    rw [ArrayInline.inlineProgram_get_ge l raw hdecGe]
    exact hrt.decProc
  have hbaseSize : base.funcs.size = instFuncs.length + (ArrayNative.wrappers l).length +
      (ArrayNative.procedures l).length + 3 + (ArrayNative.arrayProcs l ll).length +
      (ArrayNative.arrReuseProcs l).length := by
    simp only [base, ArrayNative.rawProgram, List.size_toArray, List.length_append,
      List.length_cons, List.length_nil]
  have hsrc : l.sourceCount ≤ base.funcs.size := by omega
  have hdecLt : l.decProc < base.funcs.size := by
    rw [hbaseSize, arrWrappers_length, arrProcedures_length, hlen']
    simp only [Layout.decProc, Layout.incProc]
    omega
  have hXsize : X.funcs.size = base.funcs.size := by simp [X]
  have hinstGet : ∀ g, inst.funcs[g]? =
      if g < X.funcs.size then X.funcs[g]? else T[g - X.funcs.size]? := by
    intro g
    rw [hXsize]
    have h := finishProgram_append_get l base T.toArray hsrc hdecLt g
    simpa [inst, raw, cellsRawProgram, base, T] using h
  have hbaseX : (cellsBase P instFuncs main ll).funcs = X.funcs.map Lir.Func.splitCriticalEdges := by
    simp only [cellsBase, Lir.Program.splitCriticalEdges_eq]
    rfl
  have htargetGet : ∀ g, target.funcs[g]? =
      if g < X.funcs.size then (X.funcs[g]?).map Lir.Func.splitCriticalEdges
      else T[g - X.funcs.size]? := by
    intro g
    change prog.funcs[g]? = _
    rw [hprog, hbaseX]
    split
    · next hg =>
      rw [Array.getElem?_append_left (by simpa using hg), Array.getElem?_map]
    · next hg =>
      rw [Array.getElem?_append_right (by simp; omega)]
      simp [T]
  have hfinal : Lir.ProgSim inst target (Public.Spec.labels X) := {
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
  have hinstFuncs : inst.funcs.toList = X.funcs.toList ++ T := by
    apply List.ext_getElem?
    intro g
    rw [Array.getElem?_toList, hinstGet]
    split
    · next hg => rw [List.getElem?_append_left (l₁ := X.funcs.toList) (by rw [Array.length_toList]; exact hg),
        Array.getElem?_toList]
    · next hg => rw [List.getElem?_append_right (l₁ := X.funcs.toList) (by rw [Array.length_toList]; omega),
        Array.length_toList]
  have hprogFuncs : prog.funcs.toList = X.funcs.toList.map Lir.Func.splitCriticalEdges ++ T := by
    rw [hprog, hbaseX]
    simp [T]
  have hsize : inst.size ≤ prog.size := by
    rw [Inline.program_size_eq_sum, Inline.program_size_eq_sum, hinstFuncs, hprogFuncs]
    simp only [List.map_append, List.sum_append, List.map_map]
    have h := funcs_sum_le_split X.funcs.toList
    have heq : (X.funcs.toList.map (Lir.Func.size ∘ Lir.Func.splitCriticalEdges)) =
        X.funcs.toList.map fun F => F.splitCriticalEdges.size := rfl
    rw [heq]
    omega
  have hleInst : ∀ n, Lir.fuelFor inst n ≤ Lir.fuelFor prog n := fun n => by
    unfold Lir.fuelFor
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hsize 1)
  have hle : ∀ n, Lir.fuelFor inl n ≤ Lir.fuelFor prog n := fun n =>
    Nat.le_trans (FastDecArr.fuelFor_le_install hdecInl n) (hleInst n)
  have hmono : ∀ {a b}, a ≤ b → Lir.fuelFor prog a ≤ Lir.fuelFor prog b :=
    fun hab => by unfold Lir.fuelFor; exact Nat.mul_le_mul_right _ (by omega)
  have hfuel : ∀ k, ArrayInline.arrInlineClock inl k ≤ ArrayInline.arrInlineClock prog k := by
    intro k
    unfold ArrayInline.arrInlineClock
    dsimp only
    have h0 := hle k
    have hk1 : k + 4 * Lir.fuelFor inl k ≤ k + 4 * Lir.fuelFor prog k := by omega
    have h1 := Nat.le_trans (hle (k + 4 * Lir.fuelFor inl k)) (hmono hk1)
    omega
  have hsimInl := ArrayInline.inlineProgram_sim_clock hrt hrtReuse words memory context hfuel
  have hsimInst : Sem.Sim Eq (fun k => k + 3 * Lir.fuelFor prog k)
      (fun clock => Lir.eval inl clock words memory context)
      (fun clock => Lir.eval inst clock words memory context) :=
    FastDecArr.install_sim_clock hdecInl words memory context (fun k => by
      have := hleInst k
      change k + 3 * Lir.fuelFor inst k ≤ k + 3 * Lir.fuelFor prog k
      omega)
  have hsim2 : Sem.Sim Eq id
      (fun clock => Lir.eval inst clock words memory context)
      (fun clock => Lir.eval target clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval inst k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · exact ⟨k, by
          rw [program_eval_transfer hfinal k words memory context hst]
          exact refines_refl_cells _⟩
    timeout := fun k hto => by
      have hst : Lir.eval inst k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((program_eval_transfer hfinal k words memory context hst).trans hto) }
  have hcomp12 := Sem.Sim.comp (Lir.eval_mono inl words memory context) hsim1 hsimInl
  have hcomp123 := Sem.Sim.comp (Lir.eval_mono inst words memory context) hcomp12 hsimInst
  have hcomp := Sem.Sim.comp (Lir.eval_mono target words memory context) hcomp123 hsim2
  exact hcomp.mono (by rintro _ _ ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl)

end PtrEqStageSim

/-- **An accepted cells compile simulates its `PtrEq`-instrumented stage** under the compile's tables
`cellsTablesOf F P pairs slow`, entered at any function `root`. -/
theorem cells_accepted_eval_sim {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Public.Lowered}
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered) :
    ∃ main pairs functions rs,
      CellsAdmission F bodies P borrows uniqs ll slow main pairs functions ∧
      rs.Sublist (rootsOf config P) ∧
      lowered.runtime.program.funcs =
        (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll).funcs ++
          (cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
            [Public.dropWrapper (layoutOf P).decProc]).toArray ∧
      lowered.runtime.roots = NatCells.wrappedRoots (cellsBase P functions main ll).funcs.size rs ∧
      ∀ (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word),
        Sem.Sim Eq (ArrayInline.arrLoweredClock lowered.runtime.program)
          (fun clock => Lir.eval (cellsPtrEqStage F P pairs borrows slow rs root ll)
            clock words memory context)
          (fun clock => Lir.eval { lowered.runtime.program with main := root }
            clock words memory context) := by
  obtain ⟨main, pairs, functions, rs, adm, sub, hprog, -, hroots, -, -⟩ :=
    cells_lowerPublic_stage accepted
  exact ⟨main, pairs, functions, rs, adm, sub, hprog, hroots,
    fun root words memory context =>
      cells_ptrEq_inlined_eval_sim adm hprog root words memory context⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
